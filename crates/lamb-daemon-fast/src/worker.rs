//! One process owns each live import environment. Replacing the process via
//! EOF also retires Lean's module initializers and mapped compacted regions.
use crate::protocol::{encode, flag, parse, string, strings, Json, Object};
use crate::{report, wire, Config, Result};
use lamb_kernel_core::{CheckConfig, DEFAULT_ARENA_WORDS};
use lamb_olean_adapter::IrDoc;
use lamb_olean_fast::{seed_module_fast, FastResident};
use std::collections::BTreeSet;
use std::env;
use std::fs::{self, Metadata};
use std::io::{BufRead, BufReader, Read, Write};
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
struct Artifacts {
    present: Vec<(PathBuf, Stamp)>,
    absent: Vec<PathBuf>,
}

impl Artifacts {
    fn record(&mut self, path: PathBuf, required: bool) -> Result<()> {
        match fs::metadata(&path) {
            Ok(meta) if meta.is_file() => self.present.push((path, meta.into())),
            Err(e) if !required && e.kind() == std::io::ErrorKind::NotFound => {
                self.absent.push(path)
            }
            Err(e) => return Err(e.into()),
            _ => return Err(format!("expected a regular import: {}", path.display()).into()),
        }
        Ok(())
    }

    fn unchanged(&self) -> bool {
        self.present
            .iter()
            .all(|(path, stamp)| fs::metadata(path).is_ok_and(|meta| *stamp == Stamp::from(meta)))
            && self.absent.iter().all(|path| {
                fs::metadata(path).is_err_and(|e| e.kind() == std::io::ErrorKind::NotFound)
            })
    }

    // Imports from the toolchain number in the thousands. Any filesystem
    // event on an imported artifact or its library directories invalidates
    // the environment. Watch exhaustion falls back to ordinary stat checks.
    #[cfg(target_os = "linux")]
    fn watch(&self, root: &Path) -> Option<std::os::fd::OwnedFd> {
        use rustix::fs::inotify::{add_watch, init, CreateFlags as C, WatchFlags as W};
        if self.present.is_empty() {
            return None;
        }
        let fd = init(C::NONBLOCK | C::CLOEXEC).ok()?;
        let writes = W::MODIFY | W::CLOSE_WRITE | W::ATTRIB | W::DELETE_SELF | W::MOVE_SELF;
        let changes = writes | W::CREATE | W::DELETE | W::MOVED_FROM | W::MOVED_TO;
        let mut dirs = BTreeSet::new();
        // An indirect symlink target can change outside the watched tree.
        // Stat such installations on every request instead.
        if self.absent.iter().any(|p| p.is_symlink()) {
            return None;
        }
        for (path, _) in &self.present {
            if path.is_symlink() {
                return None;
            }
            add_watch(&fd, path, writes).ok()?;
            for parent in path.ancestors().skip(1) {
                if !parent.starts_with(root) || !dirs.insert(parent) {
                    break;
                }
                if parent.is_symlink() {
                    return None;
                }
                add_watch(&fd, parent, changes).ok()?;
            }
        }
        // Detect replacements that raced watch registration.
        self.unchanged().then_some(fd)
    }
}

// Lean reports the names of the mapped regions after elaboration. Keep the
// resolution context from before the request too. An older, prebuilt tree
// can replace a symlink without changing a single target file timestamp.
#[derive(PartialEq, Eq)]
struct SearchSnapshot {
    paths: Vec<Option<(PathBuf, Stamp)>>,
    links: Vec<(PathBuf, Stamp)>,
}

impl SearchSnapshot {
    fn capture(roots: &[PathBuf]) -> std::io::Result<Self> {
        use std::io::ErrorKind::{NotADirectory, NotFound};
        let mut paths = Vec::with_capacity(roots.len());
        let mut links = Vec::new();
        for root in roots {
            for path in root.ancestors() {
                match fs::symlink_metadata(path) {
                    Ok(m) if m.is_symlink() => links.push((path.to_owned(), m.into())),
                    Ok(_) => (),
                    Err(e) if matches!(e.kind(), NotFound | NotADirectory) => (),
                    Err(e) => return Err(e),
                }
            }
            paths.push(match fs::canonicalize(root) {
                Ok(real) => Some((real, fs::metadata(root)?.into())),
                Err(e) if matches!(e.kind(), NotFound | NotADirectory) => None,
                Err(e) => return Err(e),
            });
        }
        Ok(Self { paths, links })
    }

    fn stable(&self, roots: &[PathBuf], imports: &Imports, start: (i64,i64)) -> Result<bool> {
        if self != &Self::capture(roots)? {
            return Ok(false);
        }
        // Include intermediate package directories and links. The leaf
        // alone cannot show a switch between two preexisting packages.
        let mut seen = BTreeSet::new();
        for (file, _) in imports.local.present.iter().chain(&imports.library.present) {
            if file.is_symlink() && Stamp::from(fs::symlink_metadata(file)?).changed > start {
                return Ok(false);
            }
            for dir in file.ancestors().skip(1) {
                if !roots.iter().any(|r| dir.starts_with(r)) || !seen.insert(dir) {
                    break;
                }
                let meta = fs::symlink_metadata(dir)?;
                if meta.is_symlink() && Stamp::from(fs::metadata(dir)?).changed > start {
                    return Ok(false);
                }
                if Stamp::from(meta).changed > start {
                    return Ok(false);
                }
            }
        }
        Ok(self == &Self::capture(roots)?)
    }
}

#[cfg(target_os = "linux")]
fn watch_empty(fd: &std::os::fd::OwnedFd) -> bool {
    // Event, removed watch, overflow, and read errors all retire the
    // worker. Only an explicitly empty queue permits further use.
    let mut buf = [0u8; 512];
    matches!(
        rustix::io::read(fd, &mut buf),
        Err(rustix::io::Errno::WOULDBLOCK)
    )
}

#[cfg(target_os = "linux")]
fn watch_drain_empty(fd: &std::os::fd::OwnedFd) -> bool {
    let mut buf = [0u8; 512];
    loop {
        match rustix::io::read(fd, &mut buf) {
            Err(rustix::io::Errno::WOULDBLOCK) => return true,
            Ok(n) if n > 0 => continue,
            _ => return false,
        }
    }
}

#[cfg(target_os = "linux")]
fn dirs_intact(dirs: &[(PathBuf, u64, u64)]) -> bool {
    dirs.iter().all(|(p, dev, ino)| {
        fs::symlink_metadata(p)
            .is_ok_and(|m| !m.is_symlink() && m.is_dir() && m.dev() == *dev && m.ino() == *ino)
    })
}

#[derive(Default)]
struct Imports {
    local: Artifacts,
    #[cfg(target_os = "linux")]
    local_watch: Option<std::os::fd::OwnedFd>,
    #[cfg(target_os = "linux")]
    local_dirs: Vec<(PathBuf, u64, u64)>,
    library: Artifacts,
    library_root: Option<(PathBuf, Stamp)>,
    #[cfg(target_os = "linux")]
    library_watch: Option<std::os::fd::OwnedFd>,
    // A new directory or root .olean earlier on LEAN_PATH can hide an import.
    roots: Vec<(PathBuf, Option<Stamp>)>,
    #[cfg(target_os = "linux")]
    roots_watch: Option<std::os::fd::OwnedFd>,
    #[cfg(target_os = "linux")]
    roots_dirs: Vec<(PathBuf, u64, u64)>,
}

impl Imports {
    fn package(path: &Path) -> std::io::Result<Option<Stamp>> {
        use std::io::ErrorKind::{NotADirectory, NotFound};
        match fs::metadata(path) {
            Ok(meta) if meta.is_dir() => return Ok(Some(meta.into())),
            Ok(_) => (),
            Err(e) if matches!(e.kind(), NotFound | NotADirectory) => (),
            Err(e) => return Err(e),
        }
        match fs::metadata(path.with_added_extension("olean")) {
            Ok(meta) => Ok(Some(meta.into())),
            Err(e) if matches!(e.kind(), NotFound | NotADirectory) => Ok(None),
            Err(e) => Err(e),
        }
    }

    #[cfg(target_os = "linux")]
    fn watch_local(
        &self,
        local_roots: &[PathBuf],
    ) -> Option<(std::os::fd::OwnedFd, Vec<(PathBuf, u64, u64)>)> {
        use rustix::fs::inotify::{add_watch, init, CreateFlags as C, WatchFlags as W};
        if self.local.present.is_empty() && self.local.absent.is_empty() {
            return None;
        }
        let writes = W::MODIFY | W::CLOSE_WRITE | W::ATTRIB | W::DELETE_SELF | W::MOVE_SELF;
        // Omit MODIFY/CLOSE_WRITE on directories so in-place edits of a
        // co-located .lean source file never trigger spurious invalidation.
        let dir_events = W::CREATE
            | W::DELETE
            | W::MOVED_FROM
            | W::MOVED_TO
            | W::DELETE_SELF
            | W::MOVE_SELF
            | W::ATTRIB;
        let fd = init(C::NONBLOCK | C::CLOEXEC).ok()?;
        let mut dirs = BTreeSet::new();
        let mut watched_dirs = Vec::new();
        for (path, _) in &self.local.present {
            if path.is_symlink() {
                return None;
            }
            add_watch(&fd, path, writes).ok()?;
            for parent in path.ancestors().skip(1) {
                if !local_roots.iter().any(|r| parent.starts_with(r)) || !dirs.insert(parent) {
                    break;
                }
                let meta = fs::symlink_metadata(parent).ok()?;
                if meta.is_symlink() || !meta.is_dir() {
                    return None;
                }
                add_watch(&fd, parent, dir_events).ok()?;
                watched_dirs.push((parent.to_owned(), meta.dev(), meta.ino()));
            }
        }
        for path in &self.local.absent {
            if path.is_symlink() {
                return None;
            }
            let parent = path.parent()?;
            if dirs.insert(parent) {
                let meta = fs::symlink_metadata(parent).ok()?;
                if meta.is_symlink() || !meta.is_dir() {
                    return None;
                }
                add_watch(&fd, parent, dir_events).ok()?;
                watched_dirs.push((parent.to_owned(), meta.dev(), meta.ino()));
            }
        }
        (self.local.unchanged() && dirs_intact(&watched_dirs)).then_some((fd, watched_dirs))
    }

    #[cfg(target_os = "linux")]
    fn watch_roots(&self) -> Option<(std::os::fd::OwnedFd, Vec<(PathBuf, u64, u64)>)> {
        use rustix::fs::inotify::{add_watch, init, CreateFlags as C, WatchFlags as W};
        if self.roots.is_empty() {
            return None;
        }
        let writes = W::MODIFY | W::CLOSE_WRITE | W::ATTRIB | W::DELETE_SELF | W::MOVE_SELF;
        let dir_events = W::CREATE
            | W::DELETE
            | W::MOVED_FROM
            | W::MOVED_TO
            | W::DELETE_SELF
            | W::MOVE_SELF
            | W::ATTRIB;
        let fd = init(C::NONBLOCK | C::CLOEXEC).ok()?;
        let mut dirs = BTreeSet::new();
        let mut watched_dirs = Vec::new();
        for (path, was) in &self.roots {
            if path.is_symlink() || path.with_added_extension("olean").is_symlink() {
                return None;
            }
            let parent = path.parent()?;
            if dirs.insert(parent) {
                let meta = fs::symlink_metadata(parent).ok()?;
                if meta.is_symlink() || !meta.is_dir() {
                    return None;
                }
                add_watch(&fd, parent, dir_events).ok()?;
                watched_dirs.push((parent.to_owned(), meta.dev(), meta.ino()));
            }
            if was.is_some() {
                if path.is_dir() {
                    let meta = fs::symlink_metadata(path).ok()?;
                    add_watch(&fd, path, dir_events).ok()?;
                    watched_dirs.push((path.to_owned(), meta.dev(), meta.ino()));
                } else {
                    let olean = path.with_added_extension("olean");
                    if olean.exists() {
                        add_watch(&fd, &olean, writes).ok()?;
                    }
                }
            }
        }
        (self.roots_stat_unchanged() && dirs_intact(&watched_dirs)).then_some((fd, watched_dirs))
    }

    fn roots_stat_unchanged(&self) -> bool {
        self.roots
            .iter()
            .all(|(path, was)| Self::package(path).is_ok_and(|current| current == *was))
    }

    fn record(deps: Vec<String>, root: &Path, paths: &[PathBuf]) -> Result<Self> {
        let mut result = Self::default();
        let mut roots = BTreeSet::new();
        let required: BTreeSet<_> = deps.into_iter().map(|p| root.join(p)).collect();
        let mut artifacts = required.clone();
        for path in &required {
            // A new split companion can change what an existing .olean
            // imports even when its own inode and timestamps are unchanged.
            if path.extension().is_some_and(|ext| ext == "olean") {
                artifacts.insert(path.with_added_extension("private"));
                artifacts.insert(path.with_added_extension("server"));
                artifacts.insert(path.with_extension("ir"));
                artifacts.insert(path.with_extension("ir.sig"));
            }
            // A region path alone does not identify which search entry
            // Lean chose. Track earlier shadows for every possible root.
            for (idx, search) in paths.iter().enumerate() {
                if let Ok(relative) = path.strip_prefix(search) {
                    let mut parts = relative.components();
                    if let Some(name) = parts.next() {
                        let name = name.as_os_str().to_str().ok_or("non-UTF-8 package")?;
                        let stem = if parts.next().is_some() {
                            name
                        } else {
                            [".olean.private", ".olean.server", ".olean", ".ir.sig", ".ir"]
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
        }
        for path in artifacts {
            let group = if paths.last().is_some_and(|lib| path.starts_with(lib)) {
                &mut result.library
            } else {
                &mut result.local
            };
            let needed = required.contains(&path);
            group.record(path, needed)?;
        }
        if let Some(root) = paths.last().filter(|_| !result.library.present.is_empty()) {
            result.library_root = Some((root.clone(), fs::metadata(root)?.into()));
            #[cfg(target_os = "linux")]
            {
                result.library_watch = result.library.watch(root);
            }
        }
        for path in roots {
            let stamp = Self::package(&path)?;
            result.roots.push((path, stamp));
        }
        #[cfg(target_os = "linux")]
        {
            let local_roots = if paths.len() > 1 {
                &paths[..paths.len() - 1]
            } else {
                &[]
            };
            if let Some((fd, dirs)) = result.watch_local(local_roots) {
                result.local_watch = Some(fd);
                result.local_dirs = dirs;
            }
            if let Some((fd, dirs)) = result.watch_roots() {
                result.roots_watch = Some(fd);
                result.roots_dirs = dirs;
            }
        }
        Ok(result)
    }

    fn local_unchanged(&self) -> bool {
        #[cfg(target_os = "linux")]
        if let Some(fd) = &self.local_watch {
            if watch_empty(fd) {
                return true;
            }
            return watch_drain_empty(fd)
                && self.local.unchanged()
                && dirs_intact(&self.local_dirs);
        }
        self.local.unchanged()
    }

    fn library_unchanged(&self) -> bool {
        if self.library_root.as_ref().is_some_and(|(root, stamp)| {
            !fs::metadata(root).is_ok_and(|meta| Stamp::from(meta) == *stamp)
        }) {
            return false;
        }
        #[cfg(target_os = "linux")]
        if let Some(fd) = &self.library_watch {
            return watch_empty(fd);
        }
        self.library.unchanged()
    }

    fn roots_unchanged(&self) -> bool {
        #[cfg(target_os = "linux")]
        if let Some(fd) = &self.roots_watch {
            if watch_empty(fd) {
                return true;
            }
            return watch_drain_empty(fd)
                && self.roots_stat_unchanged()
                && dirs_intact(&self.roots_dirs);
        }
        self.roots_stat_unchanged()
    }

    fn changed_after(&self, time: (i64, i64)) -> bool {
        self.local
            .present
            .iter()
            .chain(&self.library.present)
            .any(|(_, s)| s.changed > time)
            || self
                .roots
                .iter()
                .any(|(_, root)| root.as_ref().is_some_and(|s| s.changed > time))
    }

    fn unchanged(&self) -> bool {
        self.local_unchanged() && self.library_unchanged() && self.roots_unchanged()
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
    line_buf: String,
    paths: Vec<PathBuf>,
    imports: Imports,
    resident: Option<FastResident>,
    native: bool,
    lean_git: String,
    extended_prelude: bool,
    baseline: Option<String>,
}

/// Send just one line of a replay candidate. The unchanged suffix is
/// compared byte-for-byte, even when two UTF-8 sequences first differ in
/// the middle of a code point. Line boundaries are always valid UTF-8.
fn line_patch<'a>(old: &str, new: &'a str) -> Option<(usize, usize, &'a str)> {
    if old == new {
        return Some((0, 0, ""));
    }
    if new.starts_with("#lang") || new.contains('\r') {
        return None;
    }
    let first = old
        .bytes()
        .zip(new.bytes())
        .position(|(a, b)| a != b)
        .unwrap_or_else(|| old.len().min(new.len()));
    let start = old.as_bytes()[..first]
        .iter()
        .rposition(|&b| b == b'\n')
        .map_or(0, |i| i + 1);
    let line_end = |s: &str| s[start..].find('\n').map_or(s.len(), |n| start + n);
    let stop = line_end(old);
    let next = line_end(new);
    (old[stop..] == new[next..]).then_some((start, stop, &new[start..next]))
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
        let directory = env::var_os("LAMB_DAEMON_WORKER_DIR");
        let name = format!("lamb-worker-v2-{}", config.lean_version);
        let executable = match directory {
            Some(dir) => PathBuf::from(dir).canonicalize()?.join(&name),
            None => env::current_exe()?.with_file_name(&name),
        };
        let native = executable.is_file();
        if native {
            cmd.arg(executable);
        } else if env::var_os("LAMB_DAEMON_WORKER_DIR").is_some() {
            return Err(format!("missing {} in LAMB_DAEMON_WORKER_DIR", name).into());
        } else {
            // Detached single-file installs still work without a checkout.
            cmd.args(["lean", "-j2", "--run"]).arg(script);
        }
        if let Some(paths) = &config.lean_path {
            cmd.env("LEAN_PATH", paths);
        }
        let mut child = cmd
            .current_dir(&config.root)
            .env(
                "ELAN_TOOLCHAIN",
                format!("leanprover/lean4:v{}", config.lean_version),
            )
            .env_remove("LEAN_SYSROOT")
            .env("LEAN_NUM_THREADS", "2")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        let mut worker = Self {
            lean_pid: 0,
            input: child.stdin.take(),
            output: Some(BufReader::new(child.stdout.take().expect("piped stdout"))),
            line_buf: String::with_capacity(4096),
            child,
            paths: Vec::new(),
            imports: Imports::default(),
            resident: None,
            native,
            lean_git: String::new(),
            extended_prelude: false,
            baseline: None,
        };
        let mut greeting = worker.receive()?;
        let actual = string(&greeting, "lean_version")?;
        if actual != config.lean_version {
            return Err(format!("expected Lean {}, got {actual}", config.lean_version).into());
        }
        if string(&greeting, "worker_source").ok() != Some(crate::server::worker_source()) {
            return Err("worker source mismatch, rebuild with scripts/build_worker.sh".into());
        }
        worker.lean_pid = string(&greeting, "worker_pid")?.parse()?;
        worker.lean_git = string(&greeting, "lean_githash")?.to_owned();
        if config.compat_435 && worker.lean_git != lamb_olean_fast::LEAN_435_GIT {
            return Err("--lean-4.35-compat requires the official 4.35.0 worker".into());
        }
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
        loop {
            self.line_buf.clear();
            let n = output
                .by_ref()
                .take(crate::protocol::MAX_LINE + 1)
                .read_line(&mut self.line_buf)? as u64;
            if n > crate::protocol::MAX_LINE {
                return Err("JSON line exceeds 64 MiB".into());
            }
            if n == 0 {
                break;
            }
            if let Some(json) = self.line_buf.strip_prefix("LAMB/2 ") {
                let reply = parse(json)?;
                if let Some(Json::Str(err)) = reply.get("error") {
                    return Err(format!("Lean worker: {err}").into());
                }
                return Ok(reply);
            }
            if log.len() < 4096 {
                log.push_str(&self.line_buf);
            }
        }
        Err(format!("Lean worker exited without a reply: {}", log.trim()).into())
    }

    pub fn check(&mut self, request: &Object, root: &Path) -> Result<Option<Object>> {
        let started = SystemTime::now().duration_since(SystemTime::UNIX_EPOCH)?;
        let search = SearchSnapshot::capture(&self.paths)?;
        let input = self.input.as_mut().expect("live worker");
        let mut line = encode(request);
        line.push('\n');
        input.write_all(line.as_bytes())?;
        input.flush()?;
        let mut reply = self.receive()?;
        if reply.get("restart") == Some(&Json::Bool(true)) {
            return Ok(None);
        }
        let source = string(request, "source")?;
        self.baseline =
            (flag(&reply, "accepted")? && !source.starts_with("#lang") && !source.contains('\r'))
                .then(|| source.to_owned());
        if flag(&reply, "cacheable")? {
            let deps = strings(&mut reply, "dependencies")?;
            if !flag(&reply, "imports_reused")? {
                self.imports = Imports::record(deps, root, &self.paths)?;
                // Reject a racing build even on the first check, where we
                // learn the dependency list only after importing the file.
                let stamp = (started.as_secs() as i64, i64::from(started.subsec_nanos()));
                if self.imports.changed_after(stamp) || !search.stable(&self.paths, &self.imports, stamp)? {
                    return Err("an import changed while loading; retry the check".into());
                }
            }
        }
        Ok(Some(reply))
    }

    pub fn native(&self) -> bool {
        self.native
    }

    pub fn can_replay(&self, cross: bool) -> bool {
        self.baseline.is_some() && (!cross || self.resident.is_some())
    }

    pub fn reset_resident(&mut self) {
        self.resident = None;
        self.extended_prelude = false;
    }

    /// A pending graph is speculative. Only the final response from the
    /// worker can confirm the Lean kernel result. A failed check on either
    /// side sends the original source through the whole frontend again.
    pub fn term_edit_fast(
        &mut self,
        file: &str,
        source: &str,
        module: &[String],
        kernel: bool,
        name: &str,
        version: &str,
    ) -> Result<Option<(Object, Json)>> {
        use std::fmt::Write as _;
        let Some(old) = self.baseline.as_deref() else {
            return Ok(None);
        };
        let Some((start, stop, line)) = line_patch(old, source) else {
            return Ok(None);
        };
        let mut msg = String::with_capacity(file.len() + line.len() + 128);
        msg.push_str("{\"file\":");
        crate::kernel_json::write_json_string(&mut msg, file);
        msg.push_str(",\"kernel\":");
        msg.push_str(if kernel { "true" } else { "false" });
        msg.push_str(",\"moduleName\":[");
        for (i, seg) in module.iter().enumerate() {
            if i > 0 {
                msg.push(',');
            }
            crate::kernel_json::write_json_string(&mut msg, seg);
        }
        let _ = write!(
            &mut msg,
            "],\"olean\":null,\"patch\":[{start},{stop},{}],\"source\":",
            old.len()
        );
        crate::kernel_json::write_json_string(&mut msg, line);
        msg.push_str(",\"termReplay\":true}");
        let input = self.input.as_mut().expect("live worker");
        msg.push('\n');
        input.write_all(msg.as_bytes())?;
        input.flush()?;
        let mut reply = self.receive()?;
        let mut checked = None;
        if let Some(wire) = reply.remove("pending") {
            if !kernel {
                return Err("unexpected graph on a plain edit".into());
            }
            checked = self.delta(&wire, name, version);
            reply = self.receive()?;
        }
        if reply.get("declined") == Some(&Json::Bool(true)) {
            return Ok(None);
        }
        if !flag(&reply, "cacheable")?
            || !flag(&reply, "imports_reused")?
            || !strings(&mut reply, "dependencies")?.is_empty()
        {
            return Err("worker changed import state during term replay".into());
        }
        let Some(Json::Array(names)) = reply.get("delta") else {
            return Ok(None);
        };
        if flag(&reply, "accepted")? {
            let Some(Json::Str(changed)) = names.first() else {
                return Ok(None);
            };
            if kernel {
                let Some(report) = checked else {
                    return Ok(None);
                };
                let Some(Json::Array(affected)) = report.get("rechecked") else {
                    return Ok(None);
                };
                if string(&report, "changed")? != changed || affected != names {
                    return Ok(None);
                }
                return Ok(Some((reply, Json::Object(report))));
            }
        } else if checked.is_some() || !names.is_empty() {
            return Ok(None);
        }
        Ok(Some((reply, Json::Null)))
    }

    fn delta(&mut self, wire: &Json, name: &str, version: &str) -> Option<Object> {
        let base = self.resident.as_mut()?;
        let (site_name, patch) = wire::patch_fast(wire)?;
        let checked = base.replay_patch(site_name, patch)?;
        let report = report::delta(
            name,
            version,
            base.base_ir_sha256(),
            base.used_axioms(),
            checked,
        );
        Some(self.label_prelude(report))
    }

    fn label_prelude(&self, mut report: Object) -> Object {
        if self.extended_prelude {
            report.insert("prelude".into(), "official-lean-4.35.0".into());
            report.insert("lean_githash".into(), self.lean_git.clone().into());
            report.insert("v1_prelude_error".into(), "invalid_induct".into());
        }
        report
    }

    pub fn cross_check(
        &mut self,
        config: &Config,
        module: &str,
        out_dir: &Path,
        templates: Vec<(String, IrDoc)>,
    ) -> Result<Object> {
        let Some(binary) = config.kernel_bin.as_ref() else {
            let paths = std::iter::once(out_dir)
                .chain(self.paths.iter().map(PathBuf::as_path))
                .collect::<Vec<_>>();
            let sites = templates
                .iter()
                .map(|(name, _)| name.clone())
                .collect::<Vec<_>>();
            let (result, mut resident) = if config.compat_435 {
                let (report, resident, extended) = lamb_olean_fast::seed_official_435_fast(
                    module,
                    &paths,
                    DEFAULT_ARENA_WORDS,
                    CheckConfig::default(),
                    &sites,
                    &self.lean_git,
                )?;
                self.extended_prelude = extended;
                (report, resident)
            } else {
                seed_module_fast(
                    module,
                    &paths,
                    DEFAULT_ARENA_WORDS,
                    CheckConfig::default(),
                    &sites,
                )?
            };
            if let Some(base) = resident.as_mut() {
                base.register_templates(templates);
            }
            let exit = if result.outcome.accepted { 0 } else { 1 };
            let report = report::whole(module, result);
            validate_report(&report, module, &config.lean_version, Some(exit))?;
            self.resident = resident;
            return Ok(self.label_prelude(report));
        };
        let search_path = env::join_paths(
            std::iter::once(out_dir).chain(self.paths.iter().map(PathBuf::as_path)),
        )?;
        let out = Command::new("timeout")
            .arg("600")
            .arg(binary)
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
            .map_err(|e| format!("launch {}: {e}", binary.display()))?;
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
    fn line_edits_preserve_utf8_and_exact_suffix() {
        for (old, new) in [
            ("a\nα\nb\n", "a\nβ\nb\n"),
            ("a\nz", "a\nabc"),
            ("x\n", "x\n"),
            ("a\nb", "a\n"),
            ("", "🦉"),
        ] {
            let (a, b, line) = line_patch(old, new).unwrap();
            assert_eq!(format!("{}{}{}", &old[..a], line, &old[b..]), new);
        }
        for new in ["x\ny\nc", "a\r\nb\nc", "a\nb\n\nc", "#lang lean4\nb\nc"] {
            assert!(line_patch("a\nb\nc", new).is_none());
        }
    }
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
    fn split_files_and_pinned_library_replacements() {
        let root = env::temp_dir().join(format!("ld-split-{}", std::process::id()));
        let lib = root.join("lib");
        fs::create_dir_all(lib.join("Init")).unwrap();
        fs::write(root.join("Local.olean"), "local").unwrap();
        fs::write(lib.join("Init/Dep.olean"), "system").unwrap();
        let paths = [root.clone(), lib.clone()];
        let capture = || {
            Imports::record(
                vec!["Local.olean".into(), "lib/Init/Dep.olean".into()],
                &root,
                &paths,
            )
            .unwrap()
        };
        for sibling in [
            "Local.olean.private",
            "Local.olean.server",
            "Local.ir",
            "Local.ir.sig",
            "lib/Init/Dep.olean.private",
            "lib/Init/Dep.ir.sig",
        ] {
            let cached = capture();
            assert!(cached.unchanged());
            fs::write(root.join(sibling), "split").unwrap();
            assert!(!cached.unchanged());
            let cached = capture();
            assert!(cached.unchanged());
            fs::remove_file(root.join(sibling)).unwrap();
            assert!(!cached.unchanged());
        }
        let cached = capture();
        fs::write(root.join("new.olean"), "new").unwrap();
        assert!(cached.unchanged());
        fs::rename(root.join("new.olean"), lib.join("Init/Dep.olean")).unwrap();
        assert!(!cached.unchanged());
        fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn nested_search_paths_keep_all_possible_package_shadows() {
        let dir = env::temp_dir().join(format!("ld-nested-{}", std::process::id()));
        let search = [dir.join("first"), dir.join("later"), dir.join("later/P")];
        fs::create_dir_all(&search[2]).unwrap();
        fs::write(search[2].join("M.olean"), "import").unwrap();
        let capture = || Imports::record(vec!["later/P/M.olean".into()], &dir, &search).unwrap();
        let cached = capture();
        assert!(cached.unchanged());
        fs::create_dir_all(search[0].join("P")).unwrap();
        assert!(!cached.unchanged());
        let nested = capture();
        fs::write(search[0].join("M.olean"), "shadow").unwrap();
        assert!(!nested.unchanged());
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn initial_import_rejects_switched_search_trees() {
        use std::os::unix::fs::symlink;
        let dir = env::temp_dir().join(format!("ld-trees-{}", std::process::id()));
        for tree in ["old","new"] {
            fs::create_dir_all(dir.join(tree).join("P")).unwrap();
            fs::write(dir.join(tree).join("P/M.olean"), tree).unwrap();
        }
        let root = dir.join("active");
        symlink("old", &root).unwrap();
        let search = [root.clone()];
        let before = SearchSnapshot::capture(&search).unwrap();
        let record = || Imports::record(vec!["active/P/M.olean".into()], &dir, &search).unwrap();
        let time = SystemTime::now().duration_since(SystemTime::UNIX_EPOCH).unwrap();
        let start = (time.as_secs() as i64,i64::from(time.subsec_nanos()));
        assert!(before.stable(&search, &record(), start).unwrap());
        symlink("new",dir.join("next")).unwrap();
        fs::rename(dir.join("next"),&root).unwrap();
        let current = record();
        assert!(!current.changed_after(start));
        assert!(!before.stable(&search, &current, start).unwrap());
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn indirect_module_links_require_path_revalidation() {
        use std::os::unix::fs::symlink;
        let root = env::temp_dir().join(format!("ld-links-{}", std::process::id()));
        let lib = root.join("lib");
        fs::create_dir_all(&lib).unwrap();
        fs::write(root.join("original"), "one").unwrap();
        fs::write(root.join("replacement"), "two").unwrap();
        symlink("original", root.join("link")).unwrap();
        symlink("../link", lib.join("Mod.olean")).unwrap();
        let imports = Imports::record(vec!["lib/Mod.olean".into()], &root, &[lib]).unwrap();
        #[cfg(target_os = "linux")]
        assert!(imports.library_watch.is_none());
        assert!(imports.unchanged());
        fs::remove_file(root.join("link")).unwrap();
        symlink("replacement", root.join("link")).unwrap();
        assert!(!imports.unchanged());
        fs::remove_dir_all(root).unwrap();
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
        let replaced = capture();
        fs::rename(dir.join("earlier/Dep"), dir.join("moved")).unwrap();
        fs::create_dir(dir.join("earlier/Dep")).unwrap();
        assert!(!replaced.unchanged());
        let last = capture();
        fs::remove_file(&path).unwrap();
        assert!(!last.unchanged());
        fs::remove_dir_all(dir).unwrap();
    }
}
