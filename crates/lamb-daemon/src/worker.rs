//! One process owns each live import environment. Replacing the process via
//! EOF also retires Lean's module initializers and mapped compacted regions.
use crate::protocol::{encode, flag, line, parse, string, strings, Json, Object};
use crate::{Config, Result};
use std::collections::BTreeSet;
use std::env;
use std::fs::{self, Metadata};
use std::io::{BufReader, Write};
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::time::SystemTime;

#[derive(PartialEq, Eq)]
struct Stamp {
    dev: u64,
    ino: u64,
    length: u64,
    modified: (i64, i64),
    changed: (i64, i64),
}

impl From<Metadata> for Stamp {
    fn from(meta: Metadata) -> Self {
        Self {
            dev: meta.dev(),
            ino: meta.ino(),
            length: meta.len(),
            modified: (meta.mtime(), meta.mtime_nsec()),
            changed: (meta.ctime(), meta.ctime_nsec()),
        }
    }
}

#[derive(Default)]
struct Imports {
    files: Vec<(PathBuf, Stamp)>,
    // A new directory or root .olean earlier on LEAN_PATH can hide an import.
    roots: Vec<(PathBuf, bool)>,
}

impl Imports {
    // Lean.SearchPath.findWithExt picks the first directory named after
    // the package or the first path with an added ".olean" extension.
    fn package_present(path: &Path) -> bool {
        path.is_dir() || path.with_added_extension("olean").exists()
    }

    fn record(deps: Vec<String>, root: &Path, paths: &[PathBuf]) -> Result<Self> {
        let mut files = Vec::new();
        let mut roots = BTreeSet::new();
        for dep in deps {
            let path = root.join(dep);
            // Search entries can be nested (e.g. a package root and its build dir).
            if let Some((idx, search)) = paths
                .iter()
                .enumerate()
                .filter(|(_, search)| path.starts_with(search))
                .max_by_key(|(_, search)| search.components().count())
            {
                if let Ok(relative) = path.strip_prefix(search) {
                    let mut parts = relative.components();
                    if let Some(name) = parts.next() {
                        let name = name.as_os_str().to_str().ok_or("non-UTF-8 package")?;
                        // Quoted package names can contain dots. Only strip
                        // artifact suffixes from a top-level module file.
                        let stem = if parts.next().is_some() {
                            name
                        } else {
                            [".olean.private", ".olean.server", ".olean", ".ir"]
                                .iter()
                                .find_map(|s| name.strip_suffix(s))
                                .unwrap_or(name)
                        };
                        for prev in &paths[..idx] {
                            roots.insert(prev.join(stem));
                        }
                    }
                }
            }
            // Lean's final search path is the pinned toolchain library. A
            // toolchain upgrade, like a LEAN_PATH change, requires a new server.
            if !paths.last().is_some_and(|lib| path.starts_with(lib)) {
                files.push((path.clone(), fs::metadata(&path)?.into()));
            }
        }
        let roots = roots
            .into_iter()
            .map(|path| {
                let present = Self::package_present(&path);
                (path, present)
            })
            .collect();
        Ok(Self { files, roots })
    }

    fn unchanged(&self) -> bool {
        self.files
            .iter()
            .all(|(file, stamp)| fs::metadata(file).is_ok_and(|meta| *stamp == Stamp::from(meta)))
            && self
                .roots
                .iter()
                .all(|(path, was)| Self::package_present(path) == *was)
    }
}

fn number(obj: &Object, key: &str) -> Result<u64> {
    if let Some(Json::Int(n)) = obj.get(key) {
        if let Some(value) = n.as_u64() {
            return Ok(value);
        }
    }
    Err(format!("missing or invalid counter '{key}'").into())
}

fn validate_report(report: &Object, module: &str, version: &str, exit: Option<i32>) -> Result<()> {
    let Some(Json::Object(check)) = report.get("check") else {
        return Err(format!("kernel could not check {}: {}", module, encode(report)).into());
    };
    let accepted = flag(check, "accepted")?;
    let digest = string(report, "ir_sha256")?;
    let exported = number(report, "decls_exported")?;
    let checked = number(check, "decls_checked")?;
    flag(check, "has_sorry_ax")?;
    if string(report, "schema")? != "lamb_kernel_olean_v1"
        || string(report, "module")? != module
        || string(report, "lean_version")? != version
        || string(report, "mode")? != "slice"
        || number(report, "lkir_bytes")? == 0
        || number(report, "modules_loaded")? == 0
        || string(check, "schema")? != "lkc_kernel_check_v1"
        || string(check, "kernel")? != "lamb-kernel"
        || string(check, "ir_sha256")? != digest
        || digest.len() != 64
        || !digest.bytes().all(|c| c.is_ascii_hexdigit())
        || !matches!(check.get("used_axioms"), Some(Json::Array(xs)) if xs.iter().all(|x| matches!(x, Json::Str(_))))
        || !matches!(
            (accepted, check.get("error_kind")),
            (true, Some(Json::Null)) | (false, Some(Json::Str(_)))
        )
        || exit != Some(if accepted { 0 } else { 1 })
        || checked > exported
        || (accepted && checked != exported)
    {
        return Err(format!("inconsistent kernel report for {module}").into());
    }
    Ok(())
}

pub struct Worker {
    child: Child,
    lean_pid: u32,
    input: Option<ChildStdin>,
    output: Option<BufReader<ChildStdout>>,
    paths: Vec<PathBuf>,
    imports: Imports,
}

impl Worker {
    pub fn start(config: &Config, script: &Path) -> Result<Self> {
        // The service may stay up indefinitely. Bound each interpreter's
        // lifetime and replace expired workers on the next request.
        let mut cmd = Command::new("timeout");
        cmd.arg("24h");
        if config.lake {
            cmd.args(["lake", "env"]);
        }
        cmd.arg("lean");
        if let Some(paths) = &config.lean_path {
            cmd.env("LEAN_PATH", paths);
        }
        let mut child = cmd
            .current_dir(&config.root)
            .env(
                "ELAN_TOOLCHAIN",
                format!("leanprover/lean4:v{}", config.lean_version),
            )
            .args(["-j2", "--run"])
            .arg(script)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        let mut worker = Self {
            lean_pid: 0,
            input: child.stdin.take(),
            output: Some(BufReader::new(child.stdout.take().expect("piped stdout"))),
            child,
            paths: Vec::new(),
            imports: Imports::default(),
        };
        let mut greeting = worker.receive()?;
        let actual = string(&greeting, "lean_version")?;
        if actual != config.lean_version {
            return Err(format!("expected Lean {}, got {actual}", config.lean_version).into());
        }
        worker.lean_pid = string(&greeting, "worker_pid")?.parse()?;
        worker.paths = strings(&mut greeting, "search_path")?
            .into_iter()
            .map(|s| config.root.join(s))
            .collect();
        Ok(worker)
    }

    pub fn pid(&self) -> u32 {
        self.lean_pid
    }

    pub fn running(&mut self) -> bool {
        matches!(self.child.try_wait(), Ok(None))
    }

    pub fn fresh(&self) -> bool {
        self.imports.unchanged()
    }

    fn receive(&mut self) -> Result<Object> {
        // Lake and the interpreter may emit startup warnings. Only a framed
        // worker message is a reply. User output is isolated inside Lean.
        let mut log = String::new();
        let output = self.output.as_mut().expect("live worker");
        while let Some(raw) = line(output)? {
            if let Some(json) = raw.strip_prefix("LAMB/1 ") {
                let reply = parse(json)?;
                if let Some(Json::Str(err)) = reply.get("error") {
                    return Err(format!("Lean worker: {err}").into());
                }
                return Ok(reply);
            }
            if log.len() < 4096 {
                log.push_str(&raw);
            }
        }
        Err(format!("Lean worker exited without a reply: {}", log.trim()).into())
    }

    pub fn check(&mut self, request: &Object, root: &Path) -> Result<Option<Object>> {
        let started = SystemTime::now().duration_since(SystemTime::UNIX_EPOCH)?;
        let input = self.input.as_mut().expect("live worker");
        writeln!(input, "{}", encode(request))?;
        input.flush()?;
        let mut reply = self.receive()?;
        if reply.get("restart") == Some(&Json::Bool(true)) {
            return Ok(None);
        }
        if flag(&reply, "cacheable")? {
            let deps = strings(&mut reply, "dependencies")?;
            if !flag(&reply, "imports_reused")? {
                self.imports = Imports::record(deps, root, &self.paths)?;
                // Reject a racing build even on the first check, where we
                // learn the dependency list only after importing the file.
                let stamp = (started.as_secs() as i64, i64::from(started.subsec_nanos()));
                if self
                    .imports
                    .files
                    .iter()
                    .any(|(_, file)| file.changed > stamp)
                {
                    return Err("an import changed while loading; retry the check".into());
                }
            }
        }
        Ok(Some(reply))
    }

    pub fn cross_check(&self, config: &Config, module: &str, out_dir: &Path) -> Result<Object> {
        let search_path = env::join_paths(
            std::iter::once(out_dir).chain(self.paths.iter().map(PathBuf::as_path)),
        )?;
        let out = Command::new("timeout")
            .arg("600")
            .arg(&config.kernel_bin)
            .current_dir(&config.root)
            .args([
                "olean",
                "--module",
                module,
                "--mode",
                "slice",
                "--check",
                "--search-path",
            ])
            .arg(search_path)
            .output()
            .map_err(|e| format!("launch {}: {e}", config.kernel_bin.display()))?;
        let report = parse(std::str::from_utf8(&out.stdout)?).map_err(|e| {
            format!(
                "invalid kernel output ({e}): {}",
                String::from_utf8_lossy(&out.stderr)
            )
        })?;
        validate_report(&report, module, &config.lean_version, out.status.code())?;
        Ok(report)
    }
}

impl Drop for Worker {
    fn drop(&mut self) {
        drop(self.input.take());
        // A malformed or oversized response can leave the writer blocked.
        drop(self.output.take());
        let _ = self.child.wait();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cross_check_requires_a_complete_matching_report() {
        let abbreviated =
            parse(r#"{"module":"Probe","lean_version":"4.34.0","check":{"accepted":true}}"#)
                .unwrap();
        assert!(validate_report(&abbreviated, "Probe", "4.34.0", Some(0)).is_err());
        let raw = r#"{
            "schema":"lamb_kernel_olean_v1","module":"Probe","mode":"slice",
            "lean_version":"4.34.0","ir_sha256":"HASH","decls_exported":1,
            "lkir_bytes":123,"modules_loaded":1,
            "check":{"accepted":true,"error_kind":null,"schema":"lkc_kernel_check_v1",
                     "kernel":"lamb-kernel","decls_checked":1,"has_sorry_ax":false,
                     "used_axioms":[],"ir_sha256":"HASH"}
        }"#
        .replace("HASH", &"a".repeat(64));
        let validate = |text: &str, code| {
            validate_report(&parse(text).unwrap(), "Probe", "4.34.0", Some(code))
        };
        validate(&raw, 0).unwrap();
        assert!(validate(&raw, 1).is_err());
        assert!(validate(&raw.replacen(&"a".repeat(64), &"b".repeat(64), 1), 0).is_err());
        assert!(validate(&raw.replace("has_sorry_ax", "unknown"), 0).is_err());
        assert!(validate(&raw.replace("decls_exported\":1", "decls_exported\":2"), 0).is_err());
    }

    #[test]
    fn detect_replaced_or_shadowed_imports() {
        let dir = env::temp_dir().join(format!("ld-deps-{}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        let path = dir.join("project/Dep.olean");
        fs::create_dir(path.parent().unwrap()).unwrap();
        let search = [
            dir.join("earlier"),
            dir.join("project"),
            dir.join("toolchain"),
        ];
        fs::write(&path, "first").unwrap();
        let capture =
            || Imports::record(vec!["project/Dep.olean".to_string()], &dir, &search).unwrap();
        let initial = capture();
        assert!(initial.unchanged());
        fs::write(dir.join("new.olean"), "other").unwrap();
        fs::rename(dir.join("new.olean"), &path).unwrap();
        assert!(!initial.unchanged());
        let updated = capture();
        fs::create_dir_all(dir.join("earlier/Dep")).unwrap();
        assert!(!updated.unchanged());
        let last = capture();
        fs::remove_file(&path).unwrap();
        assert!(!last.unchanged());
        fs::remove_dir_all(dir).unwrap();
    }
}
