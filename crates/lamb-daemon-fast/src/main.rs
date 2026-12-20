#![forbid(unsafe_code)]
//! Untrusted local Lean frontend service. Elaborating Lean may execute code.

// This module also contains IR packing code unused by the daemon.
#[allow(dead_code)]
#[rustfmt::skip]
#[path = "../../lamb-kernel-cli/src/json.rs"]
mod kernel_json;
#[allow(dead_code)]
#[rustfmt::skip]
#[path = "../../lamb-daemon/src/protocol.rs"]
mod protocol;
mod report;
mod server;
mod wire;
mod worker;

use protocol::{encode, failure, MAX_LINE};
use server::{encode_binary_req, BinaryOp, BinaryReq, FRAME_MAGIC};
use std::env;
use std::io::{self, BufRead, BufReader, Read, Write};
use std::os::unix::net::UnixStream;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error + Send + Sync>>;

const HELP: &str = r#"lamb-daemon-v2 2.0.0  —  local incremental Lean elaboration (trusted files only)

  lamb-daemon-v2 serve --socket PATH [--root DIR] [--lean-version VERSION]
                    [--lean-path PATHS] [--lake] [--max-files N] [--kernel-bin PATH]
                    [--lean-4.35-compat]
  lamb-daemon-v2 warm FILE --socket PATH [--stdin] [--module NAME] [--kernel]
  lamb-daemon-v2 check-edit FILE --socket PATH [--stdin] [--module NAME] [--kernel]
  lamb-daemon-v2 client --socket PATH [--binary]
  lamb-daemon-v2 status --socket PATH
  lamb-daemon-v2 stop --socket PATH

LAMB_DAEMON_SOCKET can supply --socket. The server stays in the foreground and
prints one ready JSON object. Use Lean 4.32.2, 4.34.0, or 4.35.0 (default from
DIR/lean-toolchain or 4.34.0). --lake runs the worker under lake env. --lean-path
overrides LEAN_PATH. --max-files bounds resident document workers (default 2).
Both warm and check-edit elaborate the current file. --stdin replaces its contents
in memory. --kernel checks a whole slice on warm and a checked declaration
delta when eligible on check-edit. --kernel-bin always runs the specified
external checker on the full temporary module. Native workers are loaded from
LAMB_DAEMON_WORKER_DIR or next to the daemon. Build with scripts/build_worker.sh.
--lean-4.35-compat explicitly admits the pinned official 4.35.0 String/Char
templates. It checks worker and module commit IDs, and reports each use.
The default preserves v1 prelude rejection. Incompatible with --kernel-bin.
Exit codes are 0 for success, 1 for rejection, and 2 for a service or input error."#;

pub struct Config {
    root: PathBuf,
    lean_version: String,
    lean_path: Option<String>,
    lake: bool,
    max_files: usize,
    kernel_bin: Option<PathBuf>,
    compat_435: bool,
}

fn version(explicit: Option<String>, root: &Path) -> Result<String> {
    let pin = match explicit {
        Some(s) => s,
        None => match std::fs::read_to_string(root.join("lean-toolchain")) {
            Ok(pin) => pin,
            Err(e) if e.kind() == io::ErrorKind::NotFound => "4.34.0".into(),
            Err(e) => return Err(e.into()),
        },
    };
    let v = pin
        .trim()
        .trim_start_matches("leanprover/lean4:")
        .trim_start_matches('v');
    match v {
        "4.32.2" | "4.34.0" | "4.35.0" => Ok(v.into()),
        _ => Err(format!("unsupported Lean version '{}'", pin.trim()).into()),
    }
}

/// Zero-allocation scanner for top-level `"ok"` and optional `"accepted"` booleans
/// in a server JSON line. Falls back to `protocol::parse` on unexpected syntax.
fn reply_exit_code(reply: &str) -> Result<u8> {
    let b = reply.as_bytes();
    let mut i = 0usize;
    let skip_ws = |idx: &mut usize| {
        while *idx < b.len() && matches!(b[*idx], b' ' | b'\t' | b'\r' | b'\n') {
            *idx += 1;
        }
    };
    let read_str = |idx: &mut usize| -> Option<&[u8]> {
        if b.get(*idx) != Some(&b'"') {
            return None;
        }
        *idx += 1;
        let start = *idx;
        while *idx < b.len() {
            match b[*idx] {
                b'"' => {
                    let s = &b[start..*idx];
                    *idx += 1;
                    return Some(s);
                }
                b'\\' => *idx = (*idx).checked_add(2)?,
                _ => *idx += 1,
            }
        }
        None
    };
    let skip_val = |idx: &mut usize| -> Option<()> {
        let mut depth = 0usize;
        loop {
            match *b.get(*idx)? {
                b'"' => {
                    read_str(idx)?;
                }
                b'{' | b'[' => {
                    depth += 1;
                    *idx += 1;
                }
                b'}' | b']' => {
                    if depth == 0 {
                        return Some(());
                    }
                    depth -= 1;
                    *idx += 1;
                }
                b',' if depth == 0 => return Some(()),
                _ => *idx += 1,
            }
        }
    };
    let fallback = || -> Result<u8> {
        let fields = protocol::parse(reply)?;
        if !protocol::flag(&fields, "ok")? {
            Ok(2)
        } else if fields.contains_key("accepted") && !protocol::flag(&fields, "accepted")? {
            Ok(1)
        } else {
            Ok(0)
        }
    };
    skip_ws(&mut i);
    if b.get(i) != Some(&b'{') {
        return fallback();
    }
    i += 1;
    let mut ok = None;
    let mut accepted = None;
    loop {
        skip_ws(&mut i);
        if b.get(i) == Some(&b'}') {
            i += 1;
            skip_ws(&mut i);
            if i != b.len() {
                return fallback();
            }
            break;
        }
        let Some(k) = read_str(&mut i) else {
            return fallback();
        };
        skip_ws(&mut i);
        if b.get(i) != Some(&b':') {
            return fallback();
        }
        i += 1;
        skip_ws(&mut i);
        if k == b"ok" || k == b"accepted" {
            let val = if b[i..].starts_with(b"true") {
                i += 4;
                true
            } else if b[i..].starts_with(b"false") {
                i += 5;
                false
            } else {
                return fallback();
            };
            if k == b"ok" {
                if ok.replace(val).is_some() {
                    return fallback();
                }
            } else if accepted.replace(val).is_some() {
                return fallback();
            }
        } else if skip_val(&mut i).is_none() {
            return fallback();
        }
        skip_ws(&mut i);
        match b.get(i) {
            Some(b',') => i += 1,
            Some(b'}') => {}
            _ => return fallback(),
        }
    }
    let Some(ok) = ok else {
        return fallback();
    };
    Ok(if !ok {
        2
    } else if accepted == Some(false) {
        1
    } else {
        0
    })
}

fn read_reply(conn: &mut UnixStream) -> Result<String> {
    let mut stack = [0u8; 8192];
    let mut used = 0usize;
    loop {
        if used == stack.len() {
            let mut overflow = Vec::with_capacity(stack.len() * 2);
            overflow.extend_from_slice(&stack);
            let mut chunk = [0u8; 8192];
            loop {
                let n = conn.read(&mut chunk)?;
                if n == 0 {
                    break;
                }
                if (overflow.len() + n) as u64 > MAX_LINE {
                    return Err("JSON line exceeds 64 MiB".into());
                }
                let slice = &chunk[..n];
                if let Some(pos) = slice.iter().position(|&b| b == b'\n') {
                    overflow.extend_from_slice(&slice[..=pos]);
                    return Ok(String::from_utf8(overflow)?);
                }
                overflow.extend_from_slice(slice);
            }
            if overflow.is_empty() {
                return Err("daemon closed without a reply".into());
            }
            return Ok(String::from_utf8(overflow)?);
        }
        let n = conn.read(&mut stack[used..])?;
        if n == 0 {
            if used == 0 {
                return Err("daemon closed without a reply".into());
            }
            return Ok(std::str::from_utf8(&stack[..used])?.to_owned());
        }
        let prev = used;
        used += n;
        if let Some(rel) = stack[prev..used].iter().position(|&b| b == b'\n') {
            return Ok(std::str::from_utf8(&stack[..prev + rel + 1])?.to_owned());
        }
    }
}

fn client(socket: &Path, mut msg: String) -> Result<u8> {
    let mut conn =
        UnixStream::connect(socket).map_err(|e| format!("connect {}: {e}", socket.display()))?;
    if msg.len() as u64 >= MAX_LINE {
        return Err("request exceeds 64 MiB".into());
    }
    msg.push('\n');
    conn.write_all(msg.as_bytes())?;
    let _ = conn.shutdown(std::net::Shutdown::Write);
    let reply = read_reply(&mut conn)?;
    let code = reply_exit_code(&reply)?;
    let mut out = io::stdout().lock();
    out.write_all(reply.as_bytes())?;
    Ok(code)
}

fn read_binary_reply(conn: &mut UnixStream, buf: &mut Vec<u8>) -> Result<(u8, String)> {
    let mut hdr = [0u8; 5];
    conn.read_exact(&mut hdr)
        .map_err(|e| format!("daemon binary reply header: {e}"))?;
    if hdr[0] != FRAME_MAGIC {
        return Err(format!("unexpected binary reply magic 0x{:02x}", hdr[0]).into());
    }
    let len = u32::from_le_bytes(hdr[1..5].try_into().unwrap()) as usize;
    if len == 0 || (len as u64) > MAX_LINE + 1 {
        return Err("invalid binary reply length".into());
    }
    buf.clear();
    buf.resize(len, 0);
    conn.read_exact(buf)
        .map_err(|e| format!("daemon binary reply body: {e}"))?;
    let code = buf[0];
    let text = std::str::from_utf8(&buf[1..])?.to_owned();
    Ok((code, text))
}

fn json_to_binary_req(line: &str) -> Result<BinaryReq> {
    let mut obj = protocol::parse(line)?;
    let op = match protocol::string(&obj, "op")? {
        "warm" => BinaryOp::Warm,
        "check-edit" => BinaryOp::CheckEdit,
        "status" => BinaryOp::Status,
        "stop" => BinaryOp::Stop,
        other => return Err(format!("unknown operation '{other}'").into()),
    };
    let id = match obj.remove("id") {
        None => None,
        Some(protocol::Json::Int(i)) => {
            Some(i.as_u64().ok_or("binary mode requires unsigned integer id")?)
        }
        _ => return Err("binary mode requires unsigned integer id".into()),
    };
    let edit = matches!(op, BinaryOp::Warm | BinaryOp::CheckEdit);
    let file = if edit {
        let raw = protocol::string(&obj, "file")?.to_owned();
        let p = Path::new(&raw);
        if p.is_absolute() {
            raw
        } else {
            std::path::absolute(p)?
                .to_str()
                .ok_or("non-UTF-8 path")?
                .to_owned()
        }
    } else {
        String::new()
    };
    let module = match obj.remove("module") {
        None => None,
        Some(protocol::Json::Str(s)) if edit => Some(s),
        _ => return Err("invalid or unexpected field 'module'".into()),
    };
    let source = match obj.remove("source") {
        None => None,
        Some(protocol::Json::Str(s)) if edit => Some(s),
        _ => return Err("invalid or unexpected field 'source'".into()),
    };
    let kernel = match obj.remove("kernel") {
        None => false,
        Some(protocol::Json::Bool(b)) if edit => b,
        _ => return Err("invalid or unexpected field 'kernel'".into()),
    };
    obj.remove("op");
    if edit {
        obj.remove("file");
    }
    if let Some((k, _)) = obj.iter().next() {
        return Err(format!("unknown field '{k}'").into());
    }
    Ok(BinaryReq {
        op,
        id,
        file,
        module,
        source,
        kernel,
    })
}

fn persistent_client(socket: &Path, binary: bool) -> Result<u8> {
    let conn =
        UnixStream::connect(socket).map_err(|e| format!("connect {}: {e}", socket.display()))?;
    let mut writer = conn.try_clone()?;
    let mut reader = BufReader::new(conn);
    let stdin = io::stdin();
    let mut stdin_lock = stdin.lock();
    let stdout = io::stdout();
    let mut out = stdout.lock();
    let mut line = String::new();
    let mut reply_line = String::new();
    let mut frame_in = Vec::with_capacity(8192);
    let mut frame_out = Vec::with_capacity(8192);
    loop {
        line.clear();
        let n = stdin_lock
            .by_ref()
            .take(MAX_LINE + 1)
            .read_line(&mut line)? as u64;
        if n == 0 {
            return Ok(0);
        }
        if n > MAX_LINE {
            return Err("JSON line exceeds 64 MiB".into());
        }
        let trimmed = line.trim_end_matches(['\r', '\n']);
        if trimmed.is_empty() {
            continue;
        }
        let is_stop = if binary {
            let req = match json_to_binary_req(trimmed) {
                Ok(r) => r,
                Err(e) => {
                    out.write_all(encode(&failure(e)).as_bytes())?;
                    out.write_all(b"\n")?;
                    out.flush()?;
                    continue;
                }
            };
            let stop = matches!(req.op, BinaryOp::Stop);
            encode_binary_req(&req, &mut frame_out)?;
            writer.write_all(&frame_out)?;
            writer.flush()?;
            let (_code, text) = read_binary_reply(reader.get_mut(), &mut frame_in)?;
            out.write_all(text.as_bytes())?;
            if !text.ends_with('\n') {
                out.write_all(b"\n")?;
            }
            out.flush()?;
            stop
        } else {
            let stop = trimmed.contains("\"stop\"")
                && protocol::parse(trimmed)
                    .ok()
                    .and_then(|o| o.get("op").and_then(|v| match v {
                        protocol::Json::Str(s) => Some(s == "stop"),
                        _ => None,
                    }))
                    == Some(true);
            writer.write_all(trimmed.as_bytes())?;
            writer.write_all(b"\n")?;
            writer.flush()?;
            reply_line.clear();
            let rn = reader
                .by_ref()
                .take(MAX_LINE + 1)
                .read_line(&mut reply_line)? as u64;
            if rn == 0 {
                return Err("daemon closed without a reply".into());
            }
            if rn > MAX_LINE {
                return Err("JSON line exceeds 64 MiB".into());
            }
            out.write_all(reply_line.as_bytes())?;
            if !reply_line.ends_with('\n') {
                out.write_all(b"\n")?;
            }
            out.flush()?;
            stop
        };
        if is_stop {
            return Ok(0);
        }
    }
}

fn run() -> Result<u8> {
    let mut args = env::args_os().skip(1);
    let next_arg = |iter: &mut std::iter::Skip<env::ArgsOs>| -> Result<Option<String>> {
        match iter.next() {
            Some(s) => Ok(Some(
                s.into_string().map_err(|_| "arguments must be UTF-8")?,
            )),
            None => Ok(None),
        }
    };
    let mut socket = env::var_os("LAMB_DAEMON_SOCKET").map(PathBuf::from);
    let mut op = String::new();
    let mut file = None;
    let mut module = None;
    let mut stdin = false;
    let mut kernel = false;
    let mut root = PathBuf::from(".");
    let mut lean_version = None;
    let mut lean_path = None;
    let mut lake = false;
    let mut max_files = 2;
    let mut kernel_bin: Option<PathBuf> = None;
    let mut compat_435 = false;
    let mut binary = false;
    while let Some(arg) = next_arg(&mut args)? {
        let edit = matches!(op.as_str(), "warm" | "check-edit");
        let mut value = || -> Result<String> {
            next_arg(&mut args)?.ok_or_else(|| format!("missing value for {arg}").into())
        };
        match arg.as_str() {
            "-h" | "--help" | "help" => {
                println!("{HELP}");
                return Ok(0);
            }
            "--version" => {
                println!("lamb-daemon-v2 {}", env!("CARGO_PKG_VERSION"));
                return Ok(0);
            }
            "--socket" => socket = Some(value()?.into()),
            "serve" | "warm" | "check-edit" | "client" | "status" | "stop" if op.is_empty() => {
                op = arg
            }
            "--root" if op == "serve" => root = value()?.into(),
            "--lean-version" if op == "serve" => lean_version = Some(value()?),
            "--lean-path" if op == "serve" => lean_path = Some(value()?),
            "--lake" if op == "serve" => lake = true,
            "--max-files" if op == "serve" => max_files = value()?.parse()?,
            "--lean-4.35-compat" if op == "serve" => compat_435 = true,
            "--kernel-bin" if op == "serve" => kernel_bin = Some(value()?.into()),
            "--binary" if op == "client" => binary = true,
            "--stdin" if edit => stdin = true,
            "--kernel" if edit => kernel = true,
            "--module" if edit => module = Some(value()?),
            "--file" if edit && file.is_none() => file = Some(value()?),
            _ if edit && file.is_none() && !arg.starts_with('-') => file = Some(arg),
            _ => return Err(format!("unexpected argument '{arg}' (see --help)").into()),
        }
    }
    if op.is_empty() {
        return Err("expected a command (see --help)".into());
    }
    let socket = socket.ok_or("missing --socket PATH or LAMB_DAEMON_SOCKET")?;
    if op == "client" {
        return persistent_client(&socket, binary);
    }
    if op == "serve" {
        let root = root.canonicalize()?;
        if !root.is_dir() || max_files == 0 {
            return Err("expected a project directory and --max-files >= 1".into());
        }
        if let Some(path) = kernel_bin.as_mut().filter(|p| p.components().count() > 1) {
            *path = std::path::absolute(&*path)?;
        }
        let lean_version = version(lean_version, &root)?;
        if compat_435 && (lean_version != "4.35.0" || kernel_bin.is_some()) {
            return Err("--lean-4.35-compat requires Lean 4.35.0 and the built-in checker".into());
        }
        server::serve(
            &socket,
            Config {
                root,
                lean_version,
                lean_path,
                lake,
                max_files,
                kernel_bin,
                compat_435,
            },
        )?;
        return Ok(0);
    }
    let mut req = String::with_capacity(128);
    req.push_str("{\"op\":");
    kernel_json::write_json_string(&mut req, &op);
    if matches!(op.as_str(), "warm" | "check-edit") {
        let raw_file = file.ok_or("expected FILE")?;
        let file_path = Path::new(&raw_file);
        let abs_buf;
        let file_str = if file_path.is_absolute() {
            raw_file.as_str()
        } else {
            abs_buf = std::path::absolute(file_path)?;
            abs_buf.to_str().ok_or("non-UTF-8 path")?
        };
        req.push_str(",\"file\":");
        kernel_json::write_json_string(&mut req, file_str);
        if stdin {
            let mut source = String::new();
            io::stdin().take(MAX_LINE + 1).read_to_string(&mut source)?;
            if source.len() as u64 > MAX_LINE {
                return Err("source exceeds 64 MiB".into());
            }
            req.push_str(",\"source\":");
            kernel_json::write_json_string(&mut req, &source);
        }
        if let Some(name) = module {
            req.push_str(",\"module\":");
            kernel_json::write_json_string(&mut req, &name);
        }
        if kernel {
            req.push_str(",\"kernel\":true");
        }
    }
    req.push('}');
    client(&socket, req)
}

fn main() -> ExitCode {
    match run() {
        Ok(code) => code.into(),
        Err(e) => {
            println!("{}", encode(&failure(e)));
            2.into()
        }
    }
}

#[cfg(test)]
mod tests {
    use super::reply_exit_code;

    #[test]
    fn fast_reply_exit_code_matches_strict_parse() {
        assert_eq!(reply_exit_code("{\"ok\":true}\n").unwrap(), 0);
        assert_eq!(reply_exit_code("{\"accepted\":true,\"ok\":true}\n").unwrap(), 0);
        assert_eq!(reply_exit_code("{\"accepted\":false,\"ok\":true}\n").unwrap(), 1);
        assert_eq!(reply_exit_code("{\"ok\":false,\"error\":\"boom\"}\n").unwrap(), 2);
        assert_eq!(
            reply_exit_code("{\"msg\":\"\\\"ok\\\":false\",\"nested\":{\"accepted\":false},\"ok\":true}\n").unwrap(),
            0
        );
        assert!(reply_exit_code("{\"ok\":true,\"ok\":false}\n").is_err());
        assert!(reply_exit_code("{\"accepted\":1,\"ok\":true}\n").is_err());
        assert!(reply_exit_code("{\"accepted\":true}\n").is_err());
        assert!(reply_exit_code("not json\n").is_err());
    }
}
