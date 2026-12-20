use crate::protocol::{encode, failure, flag, line, object, parse, string, Json, Object, MAX_LINE};
use crate::worker::Worker;
use crate::{Config, Result};
use std::collections::VecDeque;
use std::env;
use std::fs::{self, DirBuilder, File, Permissions};
use std::io::{self, BufReader, Read, Write};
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
    if !path.is_file() {
        return Err(format!("expected a regular file: {}", path.display()).into());
    }
    let mut source = String::new();
    File::open(path)?
        .take(MAX_LINE + 1)
        .read_to_string(&mut source)?;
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
        fs::write(&script, WORKER)?;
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
        let scratch = cross.then(|| PrivateDir::create(&self.dir.0)).transpose()?;
        let olean = if let Some(dir) = &scratch {
            if key.module.iter().any(|s| s.contains('.')) {
                return Err("kernel mode requires an unambiguous dotted module name".into());
            }
            let path = dir.0.join(key.module.join("/")).with_extension("olean");
            fs::create_dir_all(path.parent().ok_or("invalid export path")?)?;
            path.to_str().ok_or("non-UTF-8 export path")?.into()
        } else {
            Json::Null
        };
        let request = object([
            ("file", key.file.to_str().ok_or("non-UTF-8 file")?.into()),
            ("source", source.into()),
            (
                "moduleName",
                Json::Array(key.module.iter().cloned().map(Json::Str).collect()),
            ),
            ("olean", olean),
        ]);
        let previous = self
            .cache
            .iter()
            .position(|(k, _)| k == &key)
            .and_then(|idx| self.cache.remove(idx))
            .and_then(|(_, mut w)| w.running().then_some(w))
            .filter(Worker::fresh);
        let mut worker = match previous {
            Some(w) => w,
            None => self.start()?,
        };
        let mut reply = match worker.check(&request, &self.config.root)? {
            Some(reply) => reply,
            None => {
                // Header changed. Do not reinitialize imported Lean modules in place.
                drop(worker);
                worker = self.start()?;
                worker
                    .check(&request, &self.config.root)?
                    .ok_or("fresh worker requested restart")?
            }
        };
        let lean_ok = flag(&reply, "accepted")?;
        let mut kernel = Json::Null;
        if let Some(dir) = scratch.filter(|_| lean_ok) {
            let report = worker.cross_check(&self.config, &name, &dir.0)?;
            if let Some(Json::Object(check)) = report.get("check") {
                reply.insert("accepted".into(), flag(check, "accepted")?.into());
            }
            kernel = Json::Object(report);
        }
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

fn read_client(socket: UnixStream, tx: mpsc::SyncSender<Message>) -> io::Result<()> {
    socket.set_write_timeout(Some(Duration::from_secs(30)))?;
    let mut input = BufReader::new(socket);
    loop {
        let request = match line(&mut input) {
            Ok(None) => return Ok(()),
            Ok(Some(text)) => Ok(text),
            Err(err) => Err(err),
        };
        let done = request.is_err();
        if tx.send((request, input.get_ref().try_clone()?)).is_err() || done {
            return Ok(());
        }
    }
}

pub fn serve(socket: &Path, config: Config) -> Result<()> {
    let (binding, listener) = Socket::bind(socket)?;
    let mut server = Server::new(config)?;
    let (tx, rx) = mpsc::sync_channel(16);
    thread::Builder::new().spawn(move || {
        for conn in listener.incoming() {
            let socket = match conn {
                Ok(s) => s,
                Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
                Err(_) => break,
            };
            let sender = tx.clone();
            let _ = thread::Builder::new().spawn(move || {
                let _ = read_client(socket, sender);
            });
        }
    })?;
    println!("{}", encode(&server.response("ready", server.status())));
    io::stdout().flush()?;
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
            let _ = writeln!(conn, "{}", encode(&reply));
            return Ok(());
        }
        let _ = writeln!(conn, "{}", encode(&reply));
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
