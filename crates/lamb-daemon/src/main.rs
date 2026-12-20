#![forbid(unsafe_code)]
//! Untrusted local Lean frontend service. Elaborating Lean may execute code.

// This module also contains IR packing code unused by the daemon.
#[allow(dead_code)]
#[rustfmt::skip]
#[path = "../../lamb-kernel-cli/src/json.rs"]
mod kernel_json;
mod protocol;
mod server;
mod worker;

use protocol::{encode, failure, flag, line, object, parse, Object, MAX_LINE};
use std::env;
use std::io::{self, BufReader, Read, Write};
use std::os::unix::net::UnixStream;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error + Send + Sync>>;

const HELP: &str = r#"lamb-daemon 1.0.0  —  local incremental Lean elaboration (trusted files only)

  lamb-daemon serve --socket PATH [--root DIR] [--lean-version VERSION]
                    [--lean-path PATHS] [--lake] [--max-files N] [--kernel-bin PATH]
  lamb-daemon warm FILE --socket PATH [--stdin] [--module NAME] [--kernel]
  lamb-daemon check-edit FILE --socket PATH [--stdin] [--module NAME] [--kernel]
  lamb-daemon status --socket PATH
  lamb-daemon stop --socket PATH

LAMB_DAEMON_SOCKET can supply --socket. The server stays in the foreground and
prints one ready JSON object. Use Lean 4.32.2, 4.34.0, or 4.35.0 (default from
DIR/lean-toolchain or 4.34.0). --lake runs the worker under lake env. --lean-path
overrides LEAN_PATH. --max-files bounds resident document workers (default 2).
Both warm and check-edit elaborate the current file. --stdin replaces its contents
in memory. --kernel checks the resulting temporary .olean with lamb-kernel.
Exit codes are 0 for success, 1 for rejection, and 2 for a service or input error."#;

pub struct Config {
    root: PathBuf,
    lean_version: String,
    lean_path: Option<String>,
    lake: bool,
    max_files: usize,
    kernel_bin: PathBuf,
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

fn client(socket: &Path, request: Object) -> Result<u8> {
    let mut conn =
        UnixStream::connect(socket).map_err(|e| format!("connect {}: {e}", socket.display()))?;
    let msg = encode(&request);
    if msg.len() as u64 >= MAX_LINE {
        return Err("request exceeds 64 MiB".into());
    }
    writeln!(conn, "{msg}")?;
    let reply = line(&mut BufReader::new(conn))?.ok_or("daemon closed without a reply")?;
    let fields = parse(&reply)?;
    let code = if !flag(&fields, "ok")? {
        2
    } else if fields.contains_key("accepted") && !flag(&fields, "accepted")? {
        1
    } else {
        0
    };
    print!("{reply}");
    Ok(code)
}

fn run() -> Result<u8> {
    let mut args = env::args_os()
        .skip(1)
        .map(|s| s.into_string().map_err(|_| "arguments must be UTF-8"))
        .collect::<std::result::Result<Vec<_>, _>>()?
        .into_iter();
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
    let mut kernel_bin = PathBuf::from("lamb-kernel");
    while let Some(arg) = args.next() {
        let edit = matches!(op.as_str(), "warm" | "check-edit");
        let mut value = || {
            args.next()
                .ok_or_else(|| format!("missing value for {arg}"))
        };
        match arg.as_str() {
            "-h" | "--help" | "help" => {
                println!("{HELP}");
                return Ok(0);
            }
            "--version" => {
                println!("lamb-daemon {}", env!("CARGO_PKG_VERSION"));
                return Ok(0);
            }
            "--socket" => socket = Some(value()?.into()),
            "serve" | "warm" | "check-edit" | "status" | "stop" if op.is_empty() => op = arg,
            "--root" if op == "serve" => root = value()?.into(),
            "--lean-version" if op == "serve" => lean_version = Some(value()?),
            "--lean-path" if op == "serve" => lean_path = Some(value()?),
            "--lake" if op == "serve" => lake = true,
            "--max-files" if op == "serve" => max_files = value()?.parse()?,
            "--kernel-bin" if op == "serve" => kernel_bin = value()?.into(),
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
    if op == "serve" {
        let root = root.canonicalize()?;
        if !root.is_dir() || max_files == 0 {
            return Err("expected a project directory and --max-files >= 1".into());
        }
        if kernel_bin.components().count() > 1 {
            kernel_bin = std::path::absolute(kernel_bin)?;
        }
        let lean_version = version(lean_version, &root)?;
        server::serve(
            &socket,
            Config {
                root,
                lean_version,
                lean_path,
                lake,
                max_files,
                kernel_bin,
            },
        )?;
        return Ok(0);
    }
    let mut req = object([("op", op.as_str().into())]);
    if matches!(op.as_str(), "warm" | "check-edit") {
        let file = std::path::absolute(file.ok_or("expected FILE")?)?;
        req.insert("file".into(), file.to_str().ok_or("non-UTF-8 path")?.into());
        if stdin {
            let mut source = String::new();
            io::stdin().take(MAX_LINE + 1).read_to_string(&mut source)?;
            if source.len() as u64 > MAX_LINE {
                return Err("source exceeds 64 MiB".into());
            }
            req.insert("source".into(), source.into());
        }
        if let Some(name) = module {
            req.insert("module".into(), name.into());
        }
        if kernel {
            req.insert("kernel".into(), true.into());
        }
    }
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
