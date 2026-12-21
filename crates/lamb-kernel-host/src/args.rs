//! Keep the order of option processing, including the budget reported on errors.
use lamb_kernel_core::{CheckConfig, DEFAULT_ARENA_WORDS, MAX_MEMO_POW2};

#[derive(Clone, Copy, PartialEq)]
pub enum Format {
    Auto,
    Bin,
    Json,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Compat {
    #[default]
    V1,
    Lean4,
}

impl Compat {
    #[inline]
    pub fn as_str(self) -> &'static str {
        match self {
            Self::V1 => "v1",
            Self::Lean4 => "lean4",
        }
    }

    #[inline]
    pub fn is_lean4(self) -> bool {
        self == Self::Lean4
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum HashMode {
    #[default]
    Auto,
    Tree,
    Linear,
}

pub struct Args<'a> {
    pub paths: Vec<&'a str>,
    pub format: Format,
    pub budget: u32,
    pub config: CheckConfig,
    pub jobs: usize,
    pub perf: Option<&'a str>,
    pub warmup: u32,
    pub repeat: u32,
    pub module: Option<&'a str>,
    pub search: Vec<&'a str>,
    pub sysroot: Option<&'a str>,
    pub mode: &'a str,
    pub out_lkir: Option<&'a str>,
    pub out_json: Option<&'a str>,
    pub check: bool,
    pub no_hash: bool,
    pub hash_mode: HashMode,
    pub dedup: bool,
    pub cache_dir: Option<&'a str>,
    pub decl_cache_dir: Option<&'a str>,
    pub emit_cert: Option<&'a str>,
    pub emit_cert_v2: Option<&'a str>,
    pub emit_cert_v3: Option<&'a str>,
    pub socket: Option<&'a str>,
    pub stdio: bool,
    pub preload_modules: Vec<&'a str>,
    pub compat: Compat,
}

impl Default for Args<'_> {
    fn default() -> Self {
        Self {
            paths: Vec::new(),
            format: Format::Auto,
            budget: DEFAULT_ARENA_WORDS,
            config: CheckConfig::default(),
            jobs: 1,
            perf: None,
            warmup: 0,
            repeat: 1,
            module: None,
            search: Vec::new(),
            sysroot: None,
            mode: "slice",
            out_lkir: None,
            out_json: None,
            check: false,
            no_hash: false,
            hash_mode: HashMode::Auto,
            dedup: false,
            cache_dir: None,
            decl_cache_dir: None,
            emit_cert: None,
            emit_cert_v2: None,
            emit_cert_v3: None,
            socket: None,
            stdio: false,
            preload_modules: Vec::new(),
            compat: Compat::V1,
        }
    }
}

type Error = (&'static str, String);

fn cli(detail: impl Into<String>) -> Error {
    ("cli_error", detail.into())
}

impl<'a> Args<'a> {
    pub fn parse(&mut self, cmd: &str, args: &'a [String]) -> Result<(), Error> {
        let mut iter = args.iter().map(String::as_str);
        while let Some(key) = iter.next() {
            let mut value = |flag: &str| {
                iter.next()
                    .ok_or_else(|| cli(format!("missing value for {flag}")))
            };
            match key {
                "--arena-words" | "--repeat" | "--warmup"
                    if key == "--arena-words" || cmd == "batch" =>
                {
                    let v = value(key)?;
                    let n = v
                        .parse::<u32>()
                        .ok()
                        .filter(|&n| n != 0 || key == "--warmup")
                        .ok_or_else(|| cli(format!("invalid {key} '{v}'")))?;
                    match key {
                        "--repeat" => self.repeat = n,
                        "--warmup" => self.warmup = n,
                        _ => self.budget = n,
                    }
                }
                "--memo-pow2" => {
                    let v = value(key)?;
                    self.config.memo_pow2 = v
                        .parse()
                        .ok()
                        .filter(|&k| k <= MAX_MEMO_POW2)
                        .ok_or_else(|| {
                            let mut message = format!("invalid --memo-pow2 '{v}'");
                            if cmd == "check" {
                                message.push_str(&format!(", expected 0..={MAX_MEMO_POW2}"));
                            }
                            ("invalid_memo_pow2", message)
                        })?;
                }
                "--jobs" => {
                    self.jobs = match value(key)? {
                        "1" => 1,
                        "4" => 4,
                        "8" => 8,
                        "12" => 12,
                        "16" => 16,
                        "auto" => {
                            std::thread::available_parallelism().map_or(1, |n| n.get().min(16))
                        }
                        v => {
                            return Err(cli(format!(
                                "invalid --jobs '{v}', expected 1|4|8|12|16|auto"
                            )))
                        }
                    }
                }
                "--no-hash" if cmd != "serve" => self.no_hash = true,
                "--hash" if cmd == "check" || cmd == "batch" || cmd == "serve" => {
                    self.hash_mode = match value(key)? {
                        "tree" => HashMode::Tree,
                        "linear" => HashMode::Linear,
                        v => {
                            return Err(cli(format!(
                                "invalid --hash '{v}', expected tree|linear"
                            )))
                        }
                    }
                }
                "--dedup" if cmd == "batch" => self.dedup = true,
                "--cache-dir" if cmd == "check" || cmd == "batch" => {
                    self.cache_dir = Some(value(key)?)
                }
                "--decl-cache-dir" if cmd == "check" || cmd == "batch" || cmd == "serve" => {
                    self.decl_cache_dir = Some(value(key)?)
                }
                "--emit-cert" if cmd == "check" => self.emit_cert = Some(value(key)?),
                "--emit-cert-v2" if cmd == "check" || cmd == "olean" => {
                    self.emit_cert_v2 = Some(value(key)?)
                }
                "--emit-cert-v3" if cmd == "check" || cmd == "olean" => {
                    self.emit_cert_v3 = Some(value(key)?)
                }
                "--socket" if cmd == "serve" => self.socket = Some(value(key)?),
                "--stdio" if cmd == "serve" => self.stdio = true,
                "--preload-module" if cmd == "serve" => {
                    self.preload_modules.push(value(key)?);
                }
                "--compat" => {
                    self.compat = match value(key)? {
                        "v1" => Compat::V1,
                        "lean4" => Compat::Lean4,
                        v => return Err(cli(format!("invalid --compat '{v}', expected v1|lean4"))),
                    }
                }
                "--format" if cmd != "olean" => {
                    self.format = match value(key)? {
                        "auto" => Format::Auto,
                        "bin" => Format::Bin,
                        "json" => Format::Json,
                        v if cmd == "batch" => return Err(cli(format!("invalid --format '{v}'"))),
                        v => {
                            return Err(cli(format!(
                                "invalid --format '{v}', expected auto|bin|json"
                            )))
                        }
                    }
                }
                "--preset" if cmd == "check" => match value(key)? {
                    "default" | "sound_strict" => {}
                    v => {
                        return Err(cli(format!(
                            "unsupported --preset '{v}' (lamb-kernel supports sound_strict only)"
                        )))
                    }
                },
                "--knob" if cmd == "check" => {
                    let kv = value(key)?;
                    match kv.split_once('=') {
                        Some(("memo_pow2", v)) => {
                            self.config.memo_pow2 = v
                                .parse()
                                .ok()
                                .filter(|&k| k <= MAX_MEMO_POW2)
                                .ok_or_else(|| {
                                    ("invalid_memo_pow2", format!("invalid memo_pow2 knob '{v}'"))
                                })?;
                        }
                        Some((_, "false" | "0")) => {}
                        Some(_) => return Err(cli(format!("unsupported soundness knob '{kv}'"))),
                        None => {
                            return Err(cli(format!("invalid --knob '{kv}', expected KEY=VAL")))
                        }
                    }
                }
                "--perf-out" | "--out-perf" if key == "--perf-out" || cmd != "check" => {
                    self.perf = Some(value(if cmd == "batch" {
                        "--out-perf"
                    } else {
                        "--perf-out"
                    })?);
                }
                "--module" if cmd == "olean" => self.module = Some(value(key)?),
                "--sysroot" if cmd == "olean" || cmd == "serve" => self.sysroot = Some(value(key)?),
                "--search-path" if cmd == "olean" || cmd == "serve" => self
                    .search
                    .extend(value(key)?.split(':').filter(|s| !s.is_empty())),
                "--mode" if cmd == "olean" || cmd == "serve" => {
                    self.mode = match value(key)? {
                        v @ ("slice" | "full") => v,
                        v => return Err(cli(format!("invalid --mode '{v}', expected slice|full"))),
                    }
                }
                "--out-lkir" if cmd == "olean" => self.out_lkir = Some(value(key)?),
                "--out-json" if cmd == "olean" => self.out_json = Some(value(key)?),
                "--check" if cmd == "olean" => self.check = true,
                path if (cmd == "check" || cmd == "batch") && !path.starts_with('-') => {
                    if cmd == "check" && !self.paths.is_empty() {
                        return Err(cli("unexpected extra positional argument"));
                    }
                    self.paths.push(path);
                }
                _ => return Err(cli(format!("unknown option '{key}'"))),
            }
        }
        match cmd {
            "check" if self.paths.is_empty() => Err(cli("usage: lamb-kernel check <ir_path> [--format auto|bin|json] [--arena-words N] [--memo-pow2 K] [--preset NAME] [--knob K=V] [--perf-out PATH] [--jobs 1|4|8|12|16|auto] [--no-hash] [--hash tree|linear] [--cache-dir PATH] [--decl-cache-dir PATH] [--emit-cert PATH] [--emit-cert-v2 PATH] [--emit-cert-v3 PATH] [--compat v1|lean4]")),
            "batch" if self.paths.is_empty() => Err(cli("usage: lamb-kernel batch <ir_path>... [--format auto|bin|json] [--arena-words N] [--memo-pow2 K] [--repeat N] [--warmup N] [--out-perf PATH] [--jobs 1|4|8|12|16|auto] [--no-hash] [--hash tree|linear] [--dedup] [--cache-dir PATH] [--decl-cache-dir PATH] [--compat v1|lean4]")),
            "olean" if self.module.is_none() => Err(cli("usage: lamb-kernel olean --module <MOD> [--search-path <P1:P2>] [--sysroot <DIR>] [--mode slice|full] [--out-lkir PATH] [--out-json PATH] [--check] [--no-hash] [--emit-cert-v2 PATH] [--emit-cert-v3 PATH] [--arena-words N] [--memo-pow2 K] [--perf-out PATH] [--jobs 1|4|8|12|16|auto] [--compat v1|lean4]")),
            "serve" if self.socket.is_none() == !self.stdio => Err(cli("usage: lamb-kernel serve (--socket PATH | --stdio) [--preload-module NAME]... [--sysroot DIR] [--search-path P1:P2] [--decl-cache-dir PATH] [--hash tree|linear] [--compat v1|lean4] [--jobs N] [--arena-words N] [--memo-pow2 K]")),
            _ => Ok(()),
        }
    }
}
