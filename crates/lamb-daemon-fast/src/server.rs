use crate::protocol::{encode, failure, flag, object, parse, string, Json, Object, MAX_LINE};
use crate::worker::Worker;
use crate::{Config, Result};
use std::collections::VecDeque;
use std::env;
use std::fs::{self, DirBuilder, File, Permissions};
use std::io::{self, Read, Write};
use std::os::unix::fs::{DirBuilderExt, MetadataExt, PermissionsExt};
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::{Component, Path, PathBuf};
use std::sync::{
    atomic::{AtomicU64, Ordering},
    mpsc, Arc,
};
use std::thread;
use std::time::{Duration, Instant};

pub const FRAME_MAGIC: u8 = 0x01;
pub const OP_WARM: u8 = 1;
pub const OP_CHECK_EDIT: u8 = 2;
pub const OP_STATUS: u8 = 3;
pub const OP_STOP: u8 = 4;
pub const FLAG_HAS_ID: u8 = 1 << 0;
pub const FLAG_HAS_MODULE: u8 = 1 << 1;
pub const FLAG_HAS_SOURCE: u8 = 1 << 2;
pub const FLAG_KERNEL: u8 = 1 << 3;

#[derive(Debug, PartialEq, Eq)]
pub enum BinaryOp {
    Warm,
    CheckEdit,
    Status,
    Stop,
}

impl BinaryOp {
    fn as_str(&self) -> &'static str {
        match self {
            Self::Warm => "warm",
            Self::CheckEdit => "check-edit",
            Self::Status => "status",
            Self::Stop => "stop",
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
pub struct BinaryReq {
    pub op: BinaryOp,
    pub id: Option<u64>,
    pub file: String,
    pub module: Option<String>,
    pub source: Option<String>,
    pub kernel: bool,
}

pub fn encode_binary_req(req: &BinaryReq, out: &mut Vec<u8>) -> Result<()> {
    out.clear();
    let op_byte = match req.op {
        BinaryOp::Warm => OP_WARM,
        BinaryOp::CheckEdit => OP_CHECK_EDIT,
        BinaryOp::Status => OP_STATUS,
        BinaryOp::Stop => OP_STOP,
    };
    let mut flags = 0u8;
    if req.id.is_some() {
        flags |= FLAG_HAS_ID;
    }
    if req.module.is_some() {
        flags |= FLAG_HAS_MODULE;
    }
    if req.source.is_some() {
        flags |= FLAG_HAS_SOURCE;
    }
    if req.kernel {
        flags |= FLAG_KERNEL;
    }
    let payload_len = 2usize
        .checked_add(if req.id.is_some() { 8 } else { 0 })
        .and_then(|n| n.checked_add(4))
        .and_then(|n| n.checked_add(req.file.len()))
        .and_then(|n| {
            req.module
                .as_ref()
                .map_or(Some(n), |m| n.checked_add(4).and_then(|x| x.checked_add(m.len())))
        })
        .and_then(|n| {
            req.source
                .as_ref()
                .map_or(Some(n), |s| n.checked_add(4).and_then(|x| x.checked_add(s.len())))
        })
        .ok_or("binary frame overflow")?;
    if payload_len as u64 > MAX_LINE {
        return Err("binary request exceeds 64 MiB".into());
    }
    out.reserve(5 + payload_len);
    out.push(FRAME_MAGIC);
    out.extend_from_slice(&(payload_len as u32).to_le_bytes());
    out.push(op_byte);
    out.push(flags);
    if let Some(id) = req.id {
        out.extend_from_slice(&id.to_le_bytes());
    }
    out.extend_from_slice(&(req.file.len() as u32).to_le_bytes());
    out.extend_from_slice(req.file.as_bytes());
    if let Some(ref m) = req.module {
        out.extend_from_slice(&(m.len() as u32).to_le_bytes());
        out.extend_from_slice(m.as_bytes());
    }
    if let Some(ref s) = req.source {
        out.extend_from_slice(&(s.len() as u32).to_le_bytes());
        out.extend_from_slice(s.as_bytes());
    }
    Ok(())
}

pub fn decode_binary_req(payload: &[u8]) -> Result<BinaryReq> {
    if payload.len() < 6 {
        return Err("truncated binary request".into());
    }
    let op = match payload[0] {
        OP_WARM => BinaryOp::Warm,
        OP_CHECK_EDIT => BinaryOp::CheckEdit,
        OP_STATUS => BinaryOp::Status,
        OP_STOP => BinaryOp::Stop,
        other => return Err(format!("unknown binary op {other}").into()),
    };
    let flags = payload[1];
    if flags & !(FLAG_HAS_ID | FLAG_HAS_MODULE | FLAG_HAS_SOURCE | FLAG_KERNEL) != 0 {
        return Err(format!("unknown binary flags 0x{flags:02x}").into());
    }
    let mut off = 2usize;
    let take = |off: &mut usize, n: usize| -> Result<&[u8]> {
        let end = off.checked_add(n).ok_or("binary frame overflow")?;
        let slice = payload.get(*off..end).ok_or("truncated binary request")?;
        *off = end;
        Ok(slice)
    };
    let take_str = |off: &mut usize| -> Result<String> {
        let len_b = take(off, 4)?;
        let len = u32::from_le_bytes(len_b.try_into().unwrap()) as usize;
        let bytes = take(off, len)?;
        Ok(std::str::from_utf8(bytes)?.to_owned())
    };
    let id = if flags & FLAG_HAS_ID != 0 {
        let b = take(&mut off, 8)?;
        Some(u64::from_le_bytes(b.try_into().unwrap()))
    } else {
        None
    };
    let file = take_str(&mut off)?;
    let module = if flags & FLAG_HAS_MODULE != 0 {
        Some(take_str(&mut off)?)
    } else {
        None
    };
    let source = if flags & FLAG_HAS_SOURCE != 0 {
        Some(take_str(&mut off)?)
    } else {
        None
    };
    if off != payload.len() {
        return Err("trailing bytes in binary request".into());
    }
    let edit = matches!(op, BinaryOp::Warm | BinaryOp::CheckEdit);
    if !edit && (!file.is_empty() || module.is_some() || source.is_some() || (flags & FLAG_KERNEL != 0)) {
        return Err("unexpected edit field on non-edit binary op".into());
    }
    if edit && file.is_empty() {
        return Err("missing file in binary edit request".into());
    }
    Ok(BinaryReq {
        op,
        id,
        file,
        module,
        source,
        kernel: flags & FLAG_KERNEL != 0,
    })
}

const WORKER: &str = include_str!("Worker.lean");

pub(crate) fn worker_source() -> &'static str {
    static SHA: std::sync::OnceLock<String> = std::sync::OnceLock::new();
    SHA.get_or_init(|| lamb_olean_adapter::sha256_hex_string(WORKER.as_bytes()))
}

struct PrivateDir(PathBuf);

impl PrivateDir {
    fn create(base: &Path) -> Result<Self> {
        static SERIAL: AtomicU64 = AtomicU64::new(0);
        for _ in 0..128 {
            let seq = SERIAL.fetch_add(1, Ordering::Relaxed);
            let path = base.join(format!(".lk-{:x}-{seq:x}", std::process::id()));
            match DirBuilder::new().mode(0o700).create(&path) {
                Ok(()) => return Ok(Self(path)),
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(e) => return Err(e.into()),
            }
        }
        Err("could not create private temporary directory".into())
    }
}

impl Drop for PrivateDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

struct Socket {
    path: PathBuf,
    inode: (u64, u64),
}

impl Socket {
    fn bind(path: &Path) -> Result<(Self, UnixListener)> {
        // Publish only after chmod, never replacing a live socket or other file.
        let staging = PrivateDir::create(path.parent().ok_or("invalid socket path")?)?;
        let tmp = staging.0.join("s");
        let listener = UnixListener::bind(&tmp)?;
        fs::set_permissions(&tmp, Permissions::from_mode(0o600))?;
        let meta = fs::metadata(&tmp)?;
        fs::hard_link(&tmp, path).map_err(|e| format!("bind {}: {e}", path.display()))?;
        Ok((
            Self {
                path: path.into(),
                inode: (meta.dev(), meta.ino()),
            },
            listener,
        ))
    }
}

impl Drop for Socket {
    fn drop(&mut self) {
        if fs::symlink_metadata(&self.path).is_ok_and(|m| self.inode == (m.dev(), m.ino())) {
            let _ = fs::remove_file(&self.path);
        }
    }
}

fn read_file(path: &Path) -> Result<String> {
    let file = File::open(path)?;
    let meta = file.metadata()?;
    if !meta.is_file() {
        return Err(format!("expected a regular file: {}", path.display()).into());
    }
    if meta.len() > MAX_LINE {
        return Err("source exceeds 64 MiB".into());
    }
    let mut source = String::with_capacity(meta.len() as usize);
    file.take(MAX_LINE + 1).read_to_string(&mut source)?;
    if source.len() as u64 > MAX_LINE {
        return Err("source exceeds 64 MiB".into());
    }
    Ok(source)
}

fn document_path(file: &Path, virtual_source: bool) -> io::Result<PathBuf> {
    // An unsaved file can live under an existing symlink or a path with
    // "..". Resolve the longest existing parent before inferring its module.
    for parent in file.ancestors() {
        match parent.canonicalize() {
            Ok(base) if parent == file => return Ok(base),
            Ok(base) => return Ok(base.join(file.strip_prefix(parent).expect("ancestor"))),
            Err(e) if virtual_source && e.kind() == io::ErrorKind::NotFound => continue,
            Err(e) => return Err(e),
        }
    }
    Err(io::ErrorKind::NotFound.into())
}

fn module_name(file: &Path, root: &Path, explicit: Option<&str>) -> Result<Vec<String>> {
    let segments = if let Some(name) = explicit {
        name.split('.').map(str::to_owned).collect::<Vec<_>>()
    } else {
        let relative = file
            .strip_prefix(root)
            .unwrap_or_else(|_| Path::new(file.file_name().unwrap_or_default()));
        relative
            .with_extension("")
            .components()
            .map(|c| match c {
                Component::Normal(n) => n.to_str().map(str::to_owned).ok_or("non-UTF-8 module"),
                _ => Err("invalid module path"),
            })
            .collect::<std::result::Result<Vec<_>, _>>()?
    };
    if segments.is_empty()
        || segments
            .iter()
            .any(|s| s.is_empty() || s == "." || s == ".." || s.contains(['/', '\\', '\0']))
    {
        return Err("invalid module name".into());
    }
    Ok(segments)
}

#[derive(PartialEq, Eq)]
struct Key {
    file: PathBuf,
    module: Vec<String>,
}

struct Server {
    config: Config,
    cache: VecDeque<(Key, Worker)>,
    idle: Option<Worker>,
    dir: PrivateDir,
    starts: u64,
    checks: u64,
    hits: u64,
}

impl Server {
    fn new(config: Config) -> Result<Self> {
        let dir = PrivateDir::create(&env::temp_dir().canonicalize()?)?;
        let script = dir.0.join("Worker.lean");
        // Match the two source compatibility adaptations in build_worker.sh.
        let source = match config.lean_version.as_str() {
            "4.32.2" => WORKER
                .replace("let depth :=", "let _depth :=")
                .replace("addDeclCore hb depth decl none", "addDeclCore hb decl none"),
            "4.35.0" => WORKER.replace(
                "import Lean.Server.InfoUtils",
                "import Lean.Elab.InfoTree.Util",
            ),
            _ => WORKER.to_owned(),
        };
        fs::write(
            &script,
            source.replace("__LAMB_WORKER_SOURCE_SHA256__", worker_source()),
        )?;
        let idle = Some(Worker::start(&config, &script)?);
        Ok(Self {
            config,
            cache: VecDeque::new(),
            idle,
            dir,
            starts: 1,
            checks: 0,
            hits: 0,
        })
    }

    fn prune(&mut self) {
        self.cache.retain_mut(|(_, w)| w.running() && w.fresh());
    }

    fn start(&mut self) -> Result<Worker> {
        if let Some(mut w) = self.idle.take() {
            if w.running() {
                return Ok(w);
            }
        }
        if self.cache.len() >= self.config.max_files {
            // Prefer replacing an expired or invalidated worker to evicting a
            // live environment that an editor can still reuse.
            self.prune();
            if self.cache.len() >= self.config.max_files {
                self.cache.pop_front();
            }
        }
        let w = Worker::start(&self.config, &self.dir.0.join("Worker.lean"))?;
        self.starts += 1;
        Ok(w)
    }

    fn status(&self) -> Object {
        let files = self
            .cache
            .iter()
            .map(|(k, w)| {
                Json::Object(object([
                    ("file", k.file.to_string_lossy().as_ref().into()),
                    ("module", k.module.join(".").into()),
                    ("worker_pid", u64::from(w.pid()).into()),
                ]))
            })
            .collect();
        object([
            ("lean_435_compat", self.config.compat_435.into()),
            ("root", self.config.root.to_string_lossy().as_ref().into()),
            ("server_pid", u64::from(std::process::id()).into()),
            ("worker_starts", self.starts.into()),
            ("checks", self.checks.into()),
            ("cache_hits", self.hits.into()),
            ("files", Json::Array(files)),
        ])
    }

    fn edit(&mut self, mut req: Object) -> Result<Object> {
        let is_check_edit = string(&req, "op")? == "check-edit";
        let file = string(&req, "file")?.to_owned();
        let source = match req.remove("source") {
            None => None,
            Some(Json::Str(s)) => Some(s),
            _ => return Err("source must be a string".into()),
        };
        let explicit = req
            .contains_key("module")
            .then(|| string(&req, "module").map(str::to_owned))
            .transpose()?;
        let cross = req.contains_key("kernel") && flag(&req, "kernel")?;
        self.edit_parsed(&file, source, explicit.as_deref(), cross, is_check_edit)
    }

    fn edit_parsed(
        &mut self,
        raw_file: &str,
        source_opt: Option<String>,
        explicit: Option<&str>,
        cross: bool,
        is_check_edit: bool,
    ) -> Result<Object> {
        let file = self.config.root.join(raw_file);
        let file = document_path(&file, source_opt.is_some())
            .map_err(|e| format!("{}: {e}", file.display()))?;
        if file.extension().is_none_or(|e| e != "lean") {
            return Err("expected a .lean file".into());
        }
        let source = match source_opt {
            None => read_file(&file)?,
            Some(s) => s,
        };
        let key = Key {
            module: module_name(&file, &self.config.root, explicit)?,
            file,
        };
        let name = key.module.join(".");
        if cross && key.module.iter().any(|s| s.contains('.')) {
            return Err("kernel mode requires an unambiguous dotted module name".into());
        }
        let file_str = key.file.to_str().ok_or("non-UTF-8 file")?;
        let use_builtin_kernel = cross && self.config.kernel_bin.is_none();
        let previous = self
            .cache
            .iter()
            .position(|(k, _)| k == &key)
            .and_then(|idx| self.cache.remove(idx))
            .and_then(|(_, mut w)| w.running().then_some(w))
            .filter(Worker::fresh);
        let try_replay = is_check_edit
            && (!cross || self.config.kernel_bin.is_none())
            && previous.as_ref().is_some_and(|w| w.can_replay(cross));
        let mut worker = match previous {
            Some(w) => w,
            None => self.start()?,
        };

        // Try one in-memory edit against the immutable snapshot. Declining
        // must leave the worker's baseline and its kernel image paired.
        let mut fast = None;
        if try_replay {
            fast = worker.term_edit_fast(
                file_str,
                &source,
                &key.module,
                use_builtin_kernel,
                &name,
                &self.config.lean_version,
            )?;
        }

        // A parser-state change, uncertain elaboration, malformed DAG or
        // failed replay all take the ordinary full-check path. Only this
        // branch creates a temporary module.
        let (mut reply, kernel) = if let Some(pair) = fast {
            pair
        } else {
            worker.reset_resident();
            let mut request = object([
                ("file", file_str.into()),
                ("source", source.into()),
                (
                    "moduleName",
                    Json::Array(key.module.iter().cloned().map(Json::Str).collect()),
                ),
                ("olean", Json::Null),
                ("patch", Json::Null),
                ("kernel", use_builtin_kernel.into()),
                ("termReplay", false.into()),
            ]);
            let scratch = cross.then(|| PrivateDir::create(&self.dir.0)).transpose()?;
            if let Some(dir) = &scratch {
                let path = dir.0.join(key.module.join("/")).with_extension("olean");
                fs::create_dir_all(path.parent().ok_or("invalid export path")?)?;
                request.insert(
                    "olean".into(),
                    path.to_str().ok_or("non-UTF-8 export path")?.into(),
                );
            }
            let mut reply = match worker.check(&request, &self.config.root)? {
                Some(reply) => reply,
                None => {
                    drop(worker);
                    worker = self.start()?;
                    worker
                        .check(&request, &self.config.root)?
                        .ok_or("fresh worker requested restart")?
                }
            };
            let templates = crate::wire::templates(reply.remove("templates"));
            let mut kernel = Json::Null;
            if flag(&reply, "accepted")? {
                if let Some(dir) = scratch {
                    kernel =
                        Json::Object(worker.cross_check(&self.config, &name, &dir.0, templates)?);
                }
            }
            (reply, kernel)
        };
        let lean_ok = flag(&reply, "accepted")?;
        if let Json::Object(report) = &kernel {
            let Some(Json::Object(check)) = report.get("check") else {
                return Err("missing kernel result".into());
            };
            reply.insert("accepted".into(), flag(check, "accepted")?.into());
        }
        reply.insert("native_worker".into(), worker.native().into());
        if !worker.fresh() {
            return Err("an imported artifact changed during elaboration; retry the check".into());
        }
        self.checks += 1;
        self.hits += u64::from(flag(&reply, "imports_reused")?);
        reply.insert("worker_pid".into(), u64::from(worker.pid()).into());
        reply.insert("module".into(), name.into());
        reply.insert("lean_accepted".into(), lean_ok.into());
        reply.insert("kernel".into(), kernel);
        if flag(&reply, "cacheable")? {
            self.cache.push_back((key, worker));
        }
        reply.remove("cacheable");
        Ok(reply)
    }

    fn response(&self, op: &str, mut reply: Object) -> Object {
        reply.insert("ok".into(), true.into());
        reply.insert("op".into(), op.into());
        reply.insert("schema".into(), "lamb_daemon_v1".into());
        reply.insert(
            "lean_version".into(),
            self.config.lean_version.as_str().into(),
        );
        reply
    }

    fn handle(&mut self, req: Object) -> Result<(Object, bool)> {
        let start = Instant::now();
        let op = string(&req, "op")?.to_owned();
        let edit = matches!(op.as_str(), "warm" | "check-edit");
        for field in req.keys() {
            if field != "op"
                && !(edit && matches!(field.as_str(), "file" | "module" | "source" | "kernel"))
            {
                return Err(format!("unknown field '{field}'").into());
            }
        }
        let reply = match op.as_str() {
            "warm" | "check-edit" => self.edit(req)?,
            "status" => {
                self.prune();
                self.status()
            }
            "stop" => {
                self.cache.clear();
                self.idle.take();
                Object::new()
            }
            _ => return Err(format!("unknown operation '{op}'").into()),
        };
        let mut reply = self.response(&op, reply);
        reply.insert(
            "elapsed_us".into(),
            (start.elapsed().as_micros() as u64).into(),
        );
        Ok((reply, op == "stop"))
    }

    fn handle_binary(&mut self, req: BinaryReq) -> Result<(Object, bool)> {
        let start = Instant::now();
        let op = req.op.as_str();
        let reply = match req.op {
            BinaryOp::Warm => {
                self.edit_parsed(&req.file, req.source, req.module.as_deref(), req.kernel, false)?
            }
            BinaryOp::CheckEdit => {
                self.edit_parsed(&req.file, req.source, req.module.as_deref(), req.kernel, true)?
            }
            BinaryOp::Status => {
                self.prune();
                self.status()
            }
            BinaryOp::Stop => {
                self.cache.clear();
                self.idle.take();
                Object::new()
            }
        };
        let mut reply = self.response(op, reply);
        reply.insert(
            "elapsed_us".into(),
            (start.elapsed().as_micros() as u64).into(),
        );
        Ok((reply, matches!(req.op, BinaryOp::Stop)))
    }
}

// Blocking I/O, no busy waiting. A client may keep a JSONL or binary
// connection open without holding the document cache or preventing other
// clients from stopping.
enum Incoming {
    Json(Result<String>),
    Binary(Result<BinaryReq>),
}

type Message = (Incoming, Arc<UnixStream>);

fn reply_status_code(reply: &Object) -> u8 {
    match reply.get("ok") {
        Some(Json::Bool(true)) => {
            if matches!(reply.get("accepted"), Some(Json::Bool(false))) {
                1
            } else {
                0
            }
        }
        _ => 2,
    }
}

fn encode_value_into(out: &mut String, value: &Json) {
    use crate::kernel_json::{write_json_string, JsonInt};
    use std::fmt::Write as _;
    match value {
        Json::Null => out.push_str("null"),
        Json::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        Json::Int(JsonInt::I64(i)) => {
            let _ = write!(out, "{i}");
        }
        Json::Int(JsonInt::U64(i)) => {
            let _ = write!(out, "{i}");
        }
        Json::Str(s) => write_json_string(out, s),
        Json::Array(a) => {
            out.push('[');
            for (i, value) in a.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                encode_value_into(out, value);
            }
            out.push(']');
        }
        Json::Object(o) => encode_object_into(out, o),
    }
}

fn encode_object_into(out: &mut String, obj: &Object) {
    out.push('{');
    for (i, (key, value)) in obj.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        crate::kernel_json::write_json_string(out, key);
        out.push(':');
        encode_value_into(out, value);
    }
    out.push('}');
}

fn send_reply(
    conn: &UnixStream,
    reply: &Object,
    binary: bool,
    buf: &mut String,
    frame: &mut Vec<u8>,
) {
    buf.clear();
    encode_object_into(buf, reply);
    buf.push('\n');
    let mut writer = conn;
    if binary {
        let code = reply_status_code(reply);
        let len = match u32::try_from(1usize.saturating_add(buf.len())) {
            Ok(n) => n,
            Err(_) => return,
        };
        frame.clear();
        frame.reserve(5 + buf.len());
        frame.push(FRAME_MAGIC);
        frame.extend_from_slice(&len.to_le_bytes());
        frame.push(code);
        frame.extend_from_slice(buf.as_bytes());
        let _ = writer.write_all(frame);
    } else {
        let _ = writer.write_all(buf.as_bytes());
    }
}

enum FastRead {
    Done,
    Single(Result<String>),
    Fallback(Vec<u8>),
}

// Try to receive a single-request message directly in the acceptor thread
// (skipping the reader-thread handoff wakeup and try_clone syscall when the
// client has already sent the full JSON line and half-closed write).
// Binary frames (leading 0x01) and persistent connections fall through cleanly.
// Any bytes already consumed are returned in `Fallback` so nothing is lost.
fn try_read_single(socket: &UnixStream) -> FastRead {
    if socket.set_nonblocking(true).is_err() {
        return FastRead::Fallback(Vec::new());
    }
    let mut stack = [0u8; 4096];
    let n = match (&*socket).read(&mut stack) {
        Ok(0) => return FastRead::Done,
        Ok(n) => n,
        Err(_) => {
            let _ = socket.set_nonblocking(false);
            return FastRead::Fallback(Vec::new());
        }
    };
    if stack[0] != FRAME_MAGIC {
        if let Some(nl) = stack[..n].iter().position(|&b| b == b'\n') {
            if nl + 1 == n {
                let mut probe = [0u8; 1];
                match (&*socket).read(&mut probe) {
                    Ok(0) => {
                        let _ = socket.set_nonblocking(false);
                        let _ = socket.set_write_timeout(Some(Duration::from_secs(30)));
                        return FastRead::Single(
                            std::str::from_utf8(&stack[..=nl])
                                .map(str::to_owned)
                                .map_err(Into::into),
                        );
                    }
                    Ok(1) => {
                        let _ = socket.set_nonblocking(false);
                        let mut prefill = Vec::with_capacity(n + 1);
                        prefill.extend_from_slice(&stack[..n]);
                        prefill.push(probe[0]);
                        return FastRead::Fallback(prefill);
                    }
                    _ => {}
                }
            }
        }
    }
    let _ = socket.set_nonblocking(false);
    FastRead::Fallback(stack[..n].to_vec())
}

fn read_client(
    socket: UnixStream,
    mut raw: Vec<u8>,
    tx: &mpsc::SyncSender<Message>,
) -> io::Result<()> {
    socket.set_write_timeout(Some(Duration::from_secs(30)))?;
    let shared = Arc::new(socket);
    let mut chunk = [0u8; 8192];
    let mut scan = 0usize;
    loop {
        if raw.first() == Some(&FRAME_MAGIC) {
            if raw.len() >= 5 {
                let payload_len = u32::from_le_bytes(raw[1..5].try_into().unwrap()) as u64;
                if payload_len > MAX_LINE {
                    let _ = tx.send((
                        Incoming::Binary(Err("binary request exceeds 64 MiB".into())),
                        Arc::clone(&shared),
                    ));
                    return Ok(());
                }
                let total = 5 + payload_len as usize;
                if raw.len() >= total {
                    let req = decode_binary_req(&raw[5..total]);
                    raw.drain(..total);
                    scan = 0;
                    let done = req.is_err();
                    if tx.send((Incoming::Binary(req), Arc::clone(&shared))).is_err() || done {
                        return Ok(());
                    }
                    continue;
                }
            }
            let n = shared.as_ref().read(&mut chunk)?;
            if n == 0 {
                if !raw.is_empty() {
                    let _ = tx.send((
                        Incoming::Binary(Err("truncated binary request".into())),
                        Arc::clone(&shared),
                    ));
                }
                return Ok(());
            }
            if (raw.len() + n) as u64 > MAX_LINE + 5 {
                let _ = tx.send((
                    Incoming::Binary(Err("binary request exceeds 64 MiB".into())),
                    Arc::clone(&shared),
                ));
                return Ok(());
            }
            raw.extend_from_slice(&chunk[..n]);
            continue;
        }
        if let Some(rel) = raw[scan..].iter().position(|&b| b == b'\n') {
            let end = scan + rel + 1;
            let request = if end as u64 > MAX_LINE {
                Err("JSON line exceeds 64 MiB".into())
            } else {
                std::str::from_utf8(&raw[..end])
                    .map(str::to_owned)
                    .map_err(Into::into)
            };
            raw.drain(..end);
            scan = 0;
            let done = request.is_err();
            if tx.send((Incoming::Json(request), Arc::clone(&shared))).is_err() || done {
                return Ok(());
            }
            continue;
        }
        scan = raw.len();
        if scan as u64 >= MAX_LINE {
            let _ = tx.send((
                Incoming::Json(Err("JSON line exceeds 64 MiB".into())),
                Arc::clone(&shared),
            ));
            return Ok(());
        }
        let n = shared.as_ref().read(&mut chunk)?;
        if n == 0 {
            if !raw.is_empty() {
                let request = std::str::from_utf8(&raw)
                    .map(str::to_owned)
                    .map_err(Into::into);
                let _ = tx.send((Incoming::Json(request), Arc::clone(&shared)));
            }
            return Ok(());
        }
        if (raw.len() + n) as u64 > MAX_LINE {
            let _ = tx.send((
                Incoming::Json(Err("JSON line exceeds 64 MiB".into())),
                Arc::clone(&shared),
            ));
            return Ok(());
        }
        raw.extend_from_slice(&chunk[..n]);
    }
}

pub fn serve(socket: &Path, config: Config) -> Result<()> {
    let (binding, listener) = Socket::bind(socket)?;
    let mut server = Server::new(config)?;
    let (tx, rx) = mpsc::sync_channel(16);
    // Most editors send a succession of short requests. Keep a reader
    // ready to take that stream without a native thread launch per edit.
    // A zero-capacity rendezvous never queues a new client behind an idle
    // JSONL connection. Overlapping clients keep independent readers.
    let (handoff, next) = mpsc::sync_channel::<(UnixStream, Vec<u8>)>(0);
    let reader = tx.clone();
    thread::Builder::new().spawn(move || {
        for (socket, prefill) in next {
            let _ = read_client(socket, prefill, &reader);
        }
    })?;
    let fast_tx = tx.clone();
    thread::Builder::new().spawn(move || {
        for conn in listener.incoming() {
            let socket = match conn {
                Ok(s) => s,
                Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
                Err(_) => break,
            };
            let prefill = match try_read_single(&socket) {
                FastRead::Done => continue,
                FastRead::Single(req) => {
                    if fast_tx.send((Incoming::Json(req), Arc::new(socket))).is_err() {
                        break;
                    }
                    continue;
                }
                FastRead::Fallback(prefill) => prefill,
            };
            let (socket, prefill) = match handoff.try_send((socket, prefill)) {
                Ok(()) => continue,
                Err(mpsc::TrySendError::Full(pair) | mpsc::TrySendError::Disconnected(pair)) => {
                    pair
                }
            };
            let sender = tx.clone();
            let _ = thread::Builder::new().spawn(move || {
                let _ = read_client(socket, prefill, &sender);
            });
        }
    })?;
    println!("{}", encode(&server.response("ready", server.status())));
    io::stdout().flush()?;
    let mut reply_buf = String::with_capacity(8192);
    let mut frame_buf = Vec::with_capacity(8192);
    for (incoming, conn) in rx {
        let mut id = None;
        let (binary, result) = match incoming {
            Incoming::Json(raw) => (
                false,
                raw.and_then(|s| parse(&s)).and_then(|mut req| {
                    id = req.remove("id");
                    server.handle(req)
                }),
            ),
            Incoming::Binary(req) => (
                true,
                req.and_then(|r| {
                    id = r.id.map(Json::from);
                    server.handle_binary(r)
                }),
            ),
        };
        let (mut reply, stop) = result.unwrap_or_else(|e| (failure(e), false));
        if let Some(id) = id {
            reply.insert("id".into(), id);
        }
        if stop {
            // A client may immediately start another server on the same path.
            drop(binding);
            send_reply(&conn, &reply, binary, &mut reply_buf, &mut frame_buf);
            return Ok(());
        }
        send_reply(&conn, &reply, binary, &mut reply_buf, &mut frame_buf);
    }
    Err("socket listener stopped unexpectedly".into())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn module_identity_and_no_export_traversal() {
        let root = Path::new("/p");
        let file = Path::new("/p/M/Proof.lean");
        assert_eq!(module_name(file, root, None).unwrap(), ["M", "Proof"]);
        assert_eq!(module_name(file, root, Some("X.Y")).unwrap(), ["X", "Y"]);
        assert_eq!(
            module_name(Path::new("/q/Other.lean"), root, None).unwrap(),
            ["Other"]
        );
        for bad in ["", "Bad..Module", "/tmp/Poison", "X.\\evil", "X...Y"] {
            assert!(module_name(file, root, Some(bad)).is_err());
        }
    }

    #[test]
    fn a_half_closed_client_can_still_receive_ordered_replies() {
        let (mut client, socket) = UnixStream::pair().unwrap();
        let (tx, rx) = mpsc::sync_channel(2);
        client.write_all(b"{\"id\":1}\n{\"id\":2}\n").unwrap();
        client.shutdown(std::net::Shutdown::Write).unwrap();
        read_client(socket, Vec::new(), &tx).unwrap();
        drop(tx);
        for (request, conn) in rx {
            match request {
                Incoming::Json(s) => (&*conn).write_all(s.unwrap().as_bytes()).unwrap(),
                Incoming::Binary(_) => panic!("expected json"),
            }
        }
        let mut replies = String::new();
        client.read_to_string(&mut replies).unwrap();
        assert_eq!(replies, "{\"id\":1}\n{\"id\":2}\n");
    }

    #[test]
    fn binary_frame_roundtrip_and_persistent_auto_detect() {
        let req = BinaryReq {
            op: BinaryOp::CheckEdit,
            id: Some(42),
            file: "/p/A.lean".into(),
            module: Some("A".into()),
            source: Some("def x := 1\n".into()),
            kernel: true,
        };
        let mut frame = Vec::new();
        encode_binary_req(&req, &mut frame).unwrap();
        assert_eq!(frame[0], FRAME_MAGIC);
        let len = u32::from_le_bytes(frame[1..5].try_into().unwrap()) as usize;
        assert_eq!(len + 5, frame.len());
        assert_eq!(decode_binary_req(&frame[5..]).unwrap(), req);

        // Malformed frames rejected
        assert!(decode_binary_req(&[]).is_err());
        assert!(decode_binary_req(&[99, 0, 0, 0, 0, 0]).is_err());
        assert!(decode_binary_req(&[OP_STATUS, 0x80, 0, 0, 0, 0]).is_err());
        assert!(decode_binary_req(&[OP_STATUS, 0, 0, 0, 0, 0, 0]).is_err()); // trailing
        assert!(decode_binary_req(&[OP_CHECK_EDIT, 0, 0, 0, 0, 0]).is_err()); // empty file
        let mut bad_status = frame[5..].to_vec();
        bad_status[0] = OP_STATUS;
        assert!(decode_binary_req(&bad_status).is_err());

        // Auto-detect mixed persistent binary + JSONL stream on a single socket
        let (mut client, socket) = UnixStream::pair().unwrap();
        let (tx, rx) = mpsc::sync_channel(4);
        client.write_all(&frame).unwrap();
        client.write_all(b"{\"op\":\"status\",\"id\":7}\n").unwrap();
        let status_req = BinaryReq {
            op: BinaryOp::Status,
            id: None,
            file: String::new(),
            module: None,
            source: None,
            kernel: false,
        };
        let mut sframe = Vec::new();
        encode_binary_req(&status_req, &mut sframe).unwrap();
        client.write_all(&sframe).unwrap();
        client.shutdown(std::net::Shutdown::Write).unwrap();
        read_client(socket, Vec::new(), &tx).unwrap();
        drop(tx);
        let msgs: Vec<_> = rx.into_iter().collect();
        assert_eq!(msgs.len(), 3);
        assert!(matches!(&msgs[0].0, Incoming::Binary(Ok(r)) if r == &req));
        assert!(matches!(&msgs[1].0, Incoming::Json(Ok(s)) if s == "{\"op\":\"status\",\"id\":7}\n"));
        assert!(matches!(&msgs[2].0, Incoming::Binary(Ok(r)) if r == &status_req));
    }

    #[test]
    fn sockets_are_private_and_do_not_replace_files() {
        let root = PrivateDir::create(&env::temp_dir()).unwrap();
        let path = root.0.join("daemon.sock");
        let (binding, listener) = Socket::bind(&path).unwrap();
        assert_eq!(fs::metadata(&path).unwrap().mode() & 0o777, 0o600);
        assert!(Socket::bind(&path).is_err());
        let _client = UnixStream::connect(&path).unwrap();
        listener.accept().unwrap();
        fs::remove_file(&path).unwrap();
        fs::write(&path, b"another owner").unwrap();
        drop(binding);
        assert!(Socket::bind(&path).is_err());
        assert_eq!(fs::read(path).unwrap(), b"another owner");
    }
}
