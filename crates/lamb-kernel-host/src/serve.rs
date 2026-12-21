//! Resident kernel JSONL server (`lamb-kernel-v2 serve`).
//!
//! Holds immutable pre-loaded `.olean` slices (`lamb_olean_fast::OleanCache`),
//! a reusable `DedupCache`, and optional `--decl-cache-dir` across requests
//! over a private (`0o600`) Unix socket or `--stdio`.

use crate::{
    args::{Args, Compat, Format, HashMode},
    decl_cache::DeclCacheStore,
    jobs::{self, Worker},
    report::{self, line, KERNEL},
};
use lamb_kernel_core::CheckConfig;
use lamb_kernel_fast::DedupCache;
use lamb_olean_adapter::ExportMode;
use lamb_olean_fast::OleanCache;
use serde_json::{json, Value};
use std::fs::{self, DirBuilder, Permissions};
use std::io::{self, BufRead, BufReader, Read, Write};
#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt, MetadataExt, PermissionsExt};
#[cfg(unix)]
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

const MAX_LINE: u64 = 64 * 1024 * 1024;
const SERVE_SCHEMA: &str = "lamb_kernel_serve_v1";

struct PrivateDir(PathBuf);

impl PrivateDir {
    fn create(base: &Path) -> Result<Self, String> {
        static SERIAL: AtomicU64 = AtomicU64::new(0);
        for _ in 0..128 {
            let seq = SERIAL.fetch_add(1, Ordering::Relaxed);
            let path = base.join(format!(".lk-srv-{:x}-{seq:x}", std::process::id()));
            #[cfg(unix)]
            let res = DirBuilder::new().mode(0o700).create(&path);
            #[cfg(not(unix))]
            let res = DirBuilder::new().create(&path);
            match res {
                Ok(()) => return Ok(Self(path)),
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(format!("create staging dir: {e}")),
            }
        }
        Err("could not create private socket staging directory".into())
    }
}

impl Drop for PrivateDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[cfg(unix)]
struct BoundSocket {
    path: PathBuf,
    inode: (u64, u64),
}

#[cfg(unix)]
impl BoundSocket {
    fn bind(path: &Path) -> Result<(Self, UnixListener), String> {
        let parent = path.parent().ok_or("invalid socket path")?;
        let staging = PrivateDir::create(parent)?;
        let tmp = staging.0.join("s");
        let listener = UnixListener::bind(&tmp).map_err(|e| format!("bind {}: {e}", path.display()))?;
        fs::set_permissions(&tmp, Permissions::from_mode(0o600))
            .map_err(|e| format!("chmod socket: {e}"))?;
        let meta = fs::metadata(&tmp).map_err(|e| format!("stat socket: {e}"))?;
        fs::hard_link(&tmp, path).map_err(|e| format!("publish socket {}: {e}", path.display()))?;
        Ok((
            Self {
                path: path.to_path_buf(),
                inode: (meta.dev(), meta.ino()),
            },
            listener,
        ))
    }
}

#[cfg(unix)]
impl Drop for BoundSocket {
    fn drop(&mut self) {
        if fs::symlink_metadata(&self.path).is_ok_and(|m| self.inode == (m.dev(), m.ino())) {
            let _ = fs::remove_file(&self.path);
        }
    }
}

pub struct ServerState {
    default_compat: Compat,
    default_hash_mode: HashMode,
    default_jobs: usize,
    default_budget: u32,
    default_config: CheckConfig,
    default_sysroot: Option<String>,
    default_search: Vec<String>,
    olean_cache: OleanCache,
    dedup_cache: DedupCache,
    decl_cache: Option<DeclCacheStore>,
    worker: Worker,
    preloaded: Vec<String>,
    requests: u64,
}

impl ServerState {
    pub fn new(args: &Args<'_>) -> Result<Self, String> {
        let decl_cache = match args.decl_cache_dir {
            Some(dir) => {
                let mut s = DeclCacheStore::open(dir)?;
                s.enable_resident_delta();
                Some(s)
            }
            None => None,
        };
        let mut state = Self {
            default_compat: args.compat,
            default_hash_mode: args.hash_mode,
            default_jobs: args.jobs,
            default_budget: args.budget,
            default_config: args.config,
            default_sysroot: args.sysroot.map(str::to_owned),
            default_search: args.search.iter().map(|&s| s.to_owned()).collect(),
            olean_cache: OleanCache::new(),
            dedup_cache: DedupCache::new(),
            decl_cache,
            worker: Worker::new(args.jobs),
            preloaded: Vec::new(),
            requests: 0,
        };
        for &module in &args.preload_modules {
            let search_refs = build_search_paths(&state.default_search, state.default_sysroot.as_deref());
            let path_refs: Vec<&Path> = search_refs.iter().map(PathBuf::as_path).collect();
            let mode = if args.mode == "full" {
                ExportMode::Full
            } else {
                ExportMode::Slice
            };
            let (rep, _) = state
                .olean_cache
                .check_module_parallel(module, &path_refs, mode, args.budget, args.config, args.jobs)
                .map_err(|e| format!("preload '{module}': {e}"))?;
            if !rep.outcome.accepted {
                return Err(format!(
                    "preload module '{module}' was rejected ({:?})",
                    rep.outcome.error_kind
                ));
            }
            state.preloaded.push(module.to_owned());
        }
        Ok(state)
    }

    pub fn handle_line(&mut self, raw: &str) -> (Value, bool) {
        let id_and_req: Result<serde_json::Map<String, Value>, String> =
            serde_json::from_str::<Value>(raw)
                .map_err(|e| format!("invalid JSON: {e}"))
                .and_then(|v| match v {
                    Value::Object(m) => Ok(m),
                    _ => Err("request must be a JSON object".into()),
                });
        let req = match id_and_req {
            Ok(m) => m,
            Err(e) => {
                return (
                    json!({"ok":false,"error_kind":"cli_error","error_detail":e,"kernel":KERNEL,"schema":SERVE_SCHEMA}),
                    false,
                );
            }
        };
        let id = req.get("id").cloned();
        let (mut resp, stop) = self.dispatch(&req);
        if let Some(id_val) = id {
            if let Value::Object(ref mut map) = resp {
                map.insert("id".into(), id_val);
            }
        }
        (resp, stop)
    }

    fn dispatch(&mut self, req: &serde_json::Map<String, Value>) -> (Value, bool) {
        self.requests += 1;
        let op = match req.get("op").and_then(Value::as_str) {
            Some(s) => s,
            None => {
                return (
                    json!({"ok":false,"error_kind":"cli_error","error_detail":"missing string field 'op'","kernel":KERNEL,"schema":SERVE_SCHEMA}),
                    false,
                );
            }
        };
        match op {
            "ping" => (
                json!({"ok":true,"op":"ping","kernel":KERNEL,"schema":SERVE_SCHEMA}),
                false,
            ),
            "status" => (
                json!({
                    "ok": true,
                    "op": "status",
                    "kernel": KERNEL,
                    "schema": SERVE_SCHEMA,
                    "requests": self.requests,
                    "preloaded_modules": self.preloaded,
                    "cached_modules": self.olean_cache.len(),
                    "olean_hits": self.olean_cache.hits(),
                    "olean_misses": self.olean_cache.misses(),
                    "compat": self.default_compat.as_str(),
                    "jobs": self.default_jobs,
                    "decl_cache_enabled": self.decl_cache.is_some(),
                }),
                false,
            ),
            "stop" => (
                json!({"ok":true,"op":"stop","kernel":KERNEL,"schema":SERVE_SCHEMA}),
                true,
            ),
            "check" => (self.handle_check(req), false),
            "olean" => (self.handle_olean(req), false),
            other => (
                json!({"ok":false,"error_kind":"cli_error","error_detail":format!("unknown op '{other}'"),"kernel":KERNEL,"schema":SERVE_SCHEMA}),
                false,
            ),
        }
    }

    fn handle_check(&mut self, req: &serde_json::Map<String, Value>) -> Value {
        let start = Instant::now();
        let Some(path) = req.get("path").and_then(Value::as_str) else {
            return json!({"ok":false,"op":"check","error_kind":"cli_error","error_detail":"missing string field 'path'","kernel":KERNEL,"schema":SERVE_SCHEMA});
        };
        let format = match req.get("format").and_then(Value::as_str).unwrap_or("auto") {
            "auto" => Format::Auto,
            "bin" => Format::Bin,
            "json" => Format::Json,
            other => {
                return json!({"ok":false,"op":"check","error_kind":"cli_error","error_detail":format!("invalid format '{other}'"),"kernel":KERNEL,"schema":SERVE_SCHEMA});
            }
        };
        let compat = match req.get("compat").and_then(Value::as_str) {
            None => self.default_compat,
            Some("v1") => Compat::V1,
            Some("lean4") => Compat::Lean4,
            Some(other) => {
                return json!({"ok":false,"op":"check","error_kind":"cli_error","error_detail":format!("invalid compat '{other}'"),"kernel":KERNEL,"schema":SERVE_SCHEMA});
            }
        };
        let no_hash = req.get("no_hash").and_then(Value::as_bool).unwrap_or(false);
        let hash_mode = match req.get("hash").and_then(Value::as_str) {
            None => self.default_hash_mode,
            Some("tree") => HashMode::Tree,
            Some("linear") => HashMode::Linear,
            Some(other) => {
                return json!({"ok":false,"op":"check","error_kind":"cli_error","error_detail":format!("invalid hash '{other}', expected tree|linear"),"kernel":KERNEL,"schema":SERVE_SCHEMA});
            }
        };
        let budget = req
            .get("arena_words")
            .and_then(Value::as_u64)
            .and_then(|v| u32::try_from(v).ok())
            .filter(|&v| v > 0)
            .unwrap_or(self.default_budget);
        let memo_pow2 = req
            .get("memo_pow2")
            .and_then(Value::as_u64)
            .and_then(|v| u32::try_from(v).ok())
            .unwrap_or(self.default_config.memo_pow2);
        let jobs_n = req
            .get("jobs")
            .and_then(Value::as_u64)
            .and_then(|v| usize::try_from(v).ok())
            .filter(|&v| v >= 1 && v <= 16)
            .unwrap_or(self.default_jobs);
        let use_dedup = req.get("dedup").and_then(Value::as_bool).unwrap_or(false);

        let req_args = Args {
            paths: vec![path],
            format,
            budget,
            config: CheckConfig { memo_pow2 },
            jobs: jobs::available(jobs_n, budget),
            compat,
            no_hash,
            hash_mode,
            dedup: use_dedup,
            ..Args::default()
        };
        if let Some(ref mut dcache) = self.decl_cache {
            match dcache.check_file(path, format, &req_args, &mut self.worker) {
                Ok((oc, axioms, sha, first_err, stats)) => {
                    let mut out = report::fields(&oc, sha.as_deref());
                    out["used_axioms"] = json!(axioms);
                    out["first_error_decl"] = json!(first_err);
                    if compat.is_lean4() {
                        out["compat"] = json!("lean4");
                    }
                    out["ok"] = json!(true);
                    out["op"] = json!("check");
                    out["hash_mode"] = json!(stats.hash_mode.unwrap_or("tree"));
                    if let Some(ref tsha) = stats.tree_sha256 {
                        out["tree_sha256"] = json!(tsha);
                    }
                    out["decl_cache_total_decls"] = json!(stats.total_decls);
                    out["decl_cache_hits"] = json!(stats.hits);
                    out["decl_cache_hit_decls"] = json!(stats.hits);
                    out["decl_cache_misses"] = json!(stats.misses);
                    out["decl_cache_rechecked_decls"] = json!(stats.rechecked_decls);
                    out["decl_cache_cone_decls"] = json!(stats.cone_decls);
                    out["decl_cache_slice_decls_checked"] = json!(stats.slice_decls_checked);
                    out["decl_cache_manifest_hit"] = json!(stats.manifest_hit);
                    out["decl_cache_delta_reused_decls"] = json!(stats.delta_reused_decls);
                    out["decl_cache_full_fallback"] = json!(stats.full_fallback);
                    if req.get("profile").and_then(Value::as_bool).unwrap_or(false) {
                        out["decl_cache_phases_ns"] = stats.phases.to_json();
                    }
                    out["elapsed_ns"] = json!(start.elapsed().as_nanos() as u64);
                    return out;
                }
                Err(e) => {
                    return json!({"ok":false,"op":"check","error_kind":"malformed_ir","error_detail":e,"kernel":KERNEL,"schema":SERVE_SCHEMA});
                }
            }
        }
        let bin = match jobs::read(path, format) {
            Ok(b) => b,
            Err(e) => {
                return json!({"ok":false,"op":"check","error_kind":"malformed_ir","error_detail":e,"kernel":KERNEL,"schema":SERVE_SCHEMA});
            }
        };
        let view = match jobs::validate(&bin) {
            Ok(v) => v,
            Err(e) => {
                return json!({"ok":false,"op":"check","error_kind":"malformed_ir","error_detail":e,"kernel":KERNEL,"schema":SERVE_SCHEMA});
            }
        };
        let sha = (!no_hash).then(|| jobs::digest(&bin));
        let _ = &self.dedup_cache;
        let oc = self.worker.check(&view, &req_args);
        let mut out = report::check(&view, &oc, &self.worker.ids, sha.as_deref());
        if compat.is_lean4() {
            out["compat"] = json!("lean4");
        }
        out["ok"] = json!(true);
        out["op"] = json!("check");
        out["elapsed_ns"] = json!(start.elapsed().as_nanos() as u64);
        out
    }

    fn handle_olean(&mut self, req: &serde_json::Map<String, Value>) -> Value {
        let start = Instant::now();
        let Some(module) = req.get("module").and_then(Value::as_str) else {
            return json!({"ok":false,"op":"olean","error_kind":"cli_error","error_detail":"missing string field 'module'","kernel":KERNEL,"schema":SERVE_SCHEMA});
        };
        let mode = match req.get("mode").and_then(Value::as_str).unwrap_or("slice") {
            "slice" => ExportMode::Slice,
            "full" => ExportMode::Full,
            other => {
                return json!({"ok":false,"op":"olean","error_kind":"cli_error","error_detail":format!("invalid mode '{other}'"),"kernel":KERNEL,"schema":SERVE_SCHEMA});
            }
        };
        let compat = match req.get("compat").and_then(Value::as_str) {
            None => self.default_compat,
            Some("v1") => Compat::V1,
            Some("lean4") => Compat::Lean4,
            Some(other) => {
                return json!({"ok":false,"op":"olean","error_kind":"cli_error","error_detail":format!("invalid compat '{other}'"),"kernel":KERNEL,"schema":SERVE_SCHEMA});
            }
        };
        let sysroot = req
            .get("sysroot")
            .and_then(Value::as_str)
            .or(self.default_sysroot.as_deref());
        let search_owned: Vec<String> = match req.get("search_path") {
            Some(Value::Array(arr)) => arr
                .iter()
                .filter_map(Value::as_str)
                .map(str::to_owned)
                .collect(),
            Some(Value::String(s)) => s
                .split(':')
                .filter(|x| !x.is_empty())
                .map(str::to_owned)
                .collect(),
            _ => self.default_search.clone(),
        };
        let budget = req
            .get("arena_words")
            .and_then(Value::as_u64)
            .and_then(|v| u32::try_from(v).ok())
            .filter(|&v| v > 0)
            .unwrap_or(self.default_budget);
        let memo_pow2 = req
            .get("memo_pow2")
            .and_then(Value::as_u64)
            .and_then(|v| u32::try_from(v).ok())
            .unwrap_or(self.default_config.memo_pow2);
        let jobs_n = req
            .get("jobs")
            .and_then(Value::as_u64)
            .and_then(|v| usize::try_from(v).ok())
            .filter(|&v| v >= 1 && v <= 16)
            .unwrap_or(self.default_jobs);

        let search_paths = build_search_paths(&search_owned, sysroot);
        let refs: Vec<&Path> = search_paths.iter().map(PathBuf::as_path).collect();
        let (direct, cache_hit) = match self.olean_cache.check_module_parallel(
            module,
            &refs,
            mode,
            budget,
            CheckConfig { memo_pow2 },
            jobs::available(jobs_n, budget),
        ) {
            Ok(pair) => pair,
            Err(e) => {
                return json!({"ok":false,"op":"olean","error_kind":"olean_error","error_detail":e.to_string(),"kernel":KERNEL,"schema":SERVE_SCHEMA});
            }
        };
        let sha = &direct.ir_sha256;
        let oc = direct.outcome;
        let mut checked = report::fields(&oc, Some(sha));
        checked["used_axioms"] = json!(direct.used_axioms);
        checked["first_error_decl"] = json!(direct.first_error_decl);
        let mut out = json!({
            "ok": true,
            "op": "olean",
            "cache_hit": cache_hit,
            "decls_exported": direct.decls_exported,
            "elapsed_ns": start.elapsed().as_nanos() as u64,
            "ir_sha256": sha,
            "kernel_check_ns": direct.kernel_check_ns as u64,
            "lean_version": direct.lean_version,
            "lkir_bytes": direct.lkir_bytes,
            "mmap_export_ns": direct.mmap_export_ns as u64,
            "mode": if matches!(mode, ExportMode::Slice) { "slice" } else { "full" },
            "module": module,
            "modules_loaded": direct.modules_loaded,
            "schema": "lamb_kernel_olean_v1",
            "check": checked,
        });
        if compat.is_lean4() {
            out["compat"] = json!("lean4");
        }
        out
    }

    pub fn ready_json(&self) -> Value {
        json!({
            "ok": true,
            "op": "ready",
            "kernel": KERNEL,
            "schema": SERVE_SCHEMA,
            "preloaded_modules": self.preloaded,
            "cached_modules": self.olean_cache.len(),
            "compat": self.default_compat.as_str(),
            "jobs": self.default_jobs,
            "decl_cache_enabled": self.decl_cache.is_some(),
        })
    }
}

fn build_search_paths(search: &[String], sysroot: Option<&str>) -> Vec<PathBuf> {
    let mut out: Vec<PathBuf> = search.iter().map(PathBuf::from).collect();
    if let Some(root) = sysroot {
        let lib = Path::new(root).join("lib/lean");
        out.push(if lib.is_dir() {
            lib
        } else {
            PathBuf::from(root)
        });
    }
    out
}

pub fn run_stdio(args: &Args<'_>) -> Result<u8, String> {
    let mut state = ServerState::new(args)?;
    let stdout = io::stdout();
    let mut out = stdout.lock();
    out.write_all(line(&state.ready_json()).as_bytes())
        .map_err(|e| format!("stdout write: {e}"))?;
    out.flush().map_err(|e| format!("stdout flush: {e}"))?;
    let stdin = io::stdin();
    let mut reader = BufReader::new(stdin.lock());
    let mut buf = String::new();
    loop {
        buf.clear();
        let n = reader
            .by_ref()
            .take(MAX_LINE + 1)
            .read_line(&mut buf)
            .map_err(|e| format!("stdin read: {e}"))? as u64;
        if n == 0 {
            return Ok(0);
        }
        if n > MAX_LINE {
            let err = json!({"ok":false,"error_kind":"cli_error","error_detail":"JSON line exceeds 64 MiB","kernel":KERNEL,"schema":SERVE_SCHEMA});
            let _ = out.write_all(line(&err).as_bytes());
            let _ = out.flush();
            return Ok(2);
        }
        let trimmed = buf.trim();
        if trimmed.is_empty() {
            continue;
        }
        let (resp, stop) = state.handle_line(trimmed);
        out.write_all(line(&resp).as_bytes())
            .map_err(|e| format!("stdout write: {e}"))?;
        out.flush().map_err(|e| format!("stdout flush: {e}"))?;
        if stop {
            return Ok(0);
        }
    }
}

#[cfg(unix)]
pub fn run_socket(socket_path: &Path, args: &Args<'_>) -> Result<u8, String> {
    let (binding, listener) = BoundSocket::bind(socket_path)?;
    let mut state = ServerState::new(args)?;
    let stdout = io::stdout();
    let mut out = stdout.lock();
    out.write_all(line(&state.ready_json()).as_bytes())
        .map_err(|e| format!("stdout write: {e}"))?;
    out.flush().map_err(|e| format!("stdout flush: {e}"))?;
    drop(out);

    let mut line_buf = String::new();
    for conn in listener.incoming() {
        let stream: UnixStream = match conn {
            Ok(s) => s,
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e) => return Err(format!("accept error: {e}")),
        };
        let Ok(mut writer) = stream.try_clone() else {
            continue;
        };
        let mut reader = BufReader::new(stream);
        loop {
            line_buf.clear();
            let n = match reader.by_ref().take(MAX_LINE + 1).read_line(&mut line_buf) {
                Ok(n) => n as u64,
                Err(_) => break,
            };
            if n == 0 {
                break;
            }
            if n > MAX_LINE {
                let err = json!({"ok":false,"error_kind":"cli_error","error_detail":"JSON line exceeds 64 MiB","kernel":KERNEL,"schema":SERVE_SCHEMA});
                let _ = writer.write_all(line(&err).as_bytes());
                let _ = writer.flush();
                break;
            }
            let trimmed = line_buf.trim();
            if trimmed.is_empty() {
                continue;
            }
            let (resp, stop) = state.handle_line(trimmed);
            if stop {
                drop(binding);
                let _ = writer.write_all(line(&resp).as_bytes());
                let _ = writer.flush();
                return Ok(0);
            }
            if writer.write_all(line(&resp).as_bytes()).is_err() || writer.flush().is_err() {
                break;
            }
        }
    }
    Ok(0)
}
