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
    mpsc,
};
use std::thread;
use std::time::{Duration, Instant};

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
        let file = self.config.root.join(string(&req, "file")?);
        let file = document_path(&file, req.contains_key("source"))
            .map_err(|e| format!("{}: {e}", file.display()))?;
        if file.extension().is_none_or(|e| e != "lean") {
            return Err("expected a .lean file".into());
        }
        let source = match req.remove("source") {
            None => read_file(&file)?,
            Some(Json::Str(s)) => s,
            _ => return Err("source must be a string".into()),
        };
        let explicit = req
            .contains_key("module")
            .then(|| string(&req, "module"))
            .transpose()?;
        let key = Key {
            module: module_name(&file, &self.config.root, explicit)?,
            file,
        };
        let name = key.module.join(".");
        let cross = req.contains_key("kernel") && flag(&req, "kernel")?;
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
        let try_replay = string(&req, "op")? == "check-edit"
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
}

// Blocking I/O, no busy waiting. A client may keep a JSONL connection open
// without holding the document cache or preventing other clients from stopping.
type Message = (Result<String>, UnixStream);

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

fn send_reply(conn: &mut UnixStream, reply: &Object, buf: &mut String) {
    buf.clear();
    encode_object_into(buf, reply);
    buf.push('\n');
    let _ = conn.write_all(buf.as_bytes());
}

enum FastRead {
    Done,
    Single(Result<String>),
    Fallback(Vec<u8>),
}

// Try to receive a single-request message directly in the acceptor thread
// (skipping the reader-thread handoff wakeup and try_clone syscall when the
// client has already sent the full JSON line and half-closed write).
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
    let _ = socket.set_nonblocking(false);
    FastRead::Fallback(stack[..n].to_vec())
}

fn read_client(
    socket: UnixStream,
    mut raw: Vec<u8>,
    tx: &mpsc::SyncSender<Message>,
) -> io::Result<()> {
    socket.set_write_timeout(Some(Duration::from_secs(30)))?;
    let mut chunk = [0u8; 4096];
    let mut scan = 0usize;
    loop {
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
            if tx.send((request, socket.try_clone()?)).is_err() || done {
                return Ok(());
            }
            continue;
        }
        scan = raw.len();
        if scan as u64 >= MAX_LINE {
            let _ = tx.send((Err("JSON line exceeds 64 MiB".into()), socket.try_clone()?));
            return Ok(());
        }
        let n = (&socket).read(&mut chunk)?;
        if n == 0 {
            if !raw.is_empty() {
                let request = std::str::from_utf8(&raw)
                    .map(str::to_owned)
                    .map_err(Into::into);
                let _ = tx.send((request, socket.try_clone()?));
            }
            return Ok(());
        }
        if (raw.len() + n) as u64 > MAX_LINE {
            let _ = tx.send((Err("JSON line exceeds 64 MiB".into()), socket.try_clone()?));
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
                    if fast_tx.send((req, socket)).is_err() {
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
    for (raw, mut conn) in rx {
        let mut id = None;
        let result = raw.and_then(|s| parse(&s)).and_then(|mut req| {
            id = req.remove("id");
            server.handle(req)
        });
        let (mut reply, stop) = result.unwrap_or_else(|e| (failure(e), false));
        if let Some(id) = id {
            reply.insert("id".into(), id);
        }
        if stop {
            // A client may immediately start another server on the same path.
            drop(binding);
            send_reply(&mut conn, &reply, &mut reply_buf);
            return Ok(());
        }
        send_reply(&mut conn, &reply, &mut reply_buf);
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
        for (request, mut conn) in rx {
            conn.write_all(request.unwrap().as_bytes()).unwrap();
        }
        let mut replies = String::new();
        client.read_to_string(&mut replies).unwrap();
        assert_eq!(replies, "{\"id\":1}\n{\"id\":2}\n");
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
