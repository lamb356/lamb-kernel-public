//! Immutable validated views outlive every pass. Only the scalar fallback
//! needs a budget-sized arena, which each worker can reuse across files.
use crate::{args::Format, json::json_bytes_to_lkir_bin, prelude::valid_prelude, Args};
use lamb_kernel_core::{
    check_ir_view_in_arena,
    ir::{sha256_hex, IrView, IR_MAGIC},
    CheckOutcome, ErrorKind,
};
use lamb_kernel_fast::{DedupCache, DedupStats, RunOptions};
use ring::digest::{self, SHA256};
use serde_json::{json, Value};
use std::{
    cell::RefCell,
    cmp::Reverse,
    fs,
    io::Read,
    path::{Path, PathBuf},
    sync::{
        atomic::{AtomicU64, Ordering},
        Mutex, OnceLock,
    },
    thread,
    time::Instant,
};

pub struct Input<'a> {
    pub path: &'a str,
    pub view: IrView<'a>,
    pub sha: String,
}

pub fn digest(bin: &[u8]) -> String {
    let hash = digest::digest(&SHA256, bin);
    let bytes = hash.as_ref().try_into().expect("SHA-256 is 32 bytes");
    String::from_utf8(sha256_hex(bytes).to_vec()).unwrap()
}

pub fn read(path: &str, fmt: Format) -> Result<Vec<u8>, String> {
    let meta = fs::symlink_metadata(path).map_err(|e| format!("failed to stat '{path}': {e}"))?;
    if !meta.is_file() {
        return Err(format!("file is symlink or not regular: '{path}'"));
    }
    let mut file = fs::File::open(path).map_err(|e| format!("failed to read '{path}': {e}"))?;
    let fmeta = file.metadata().map_err(|e| format!("failed to stat '{path}': {e}"))?;
    if !fmeta.is_file() {
        return Err(format!("file is symlink or not regular: '{path}'"));
    }
    let cap = usize::try_from(fmeta.len()).unwrap_or(0).saturating_add(1);
    let mut raw = Vec::new();
    raw.try_reserve_exact(cap)
        .map_err(|e| format!("failed to allocate buffer for '{path}': {e}"))?;
    file.read_to_end(&mut raw)
        .map_err(|e| format!("failed to read '{path}': {e}"))?;
    let binary = match fmt {
        Format::Bin => true,
        Format::Json => false,
        Format::Auto => {
            raw.starts_with(&IR_MAGIC) || Path::new(path).extension().is_some_and(|s| s == "lkir")
        }
    };
    if binary {
        Ok(raw)
    } else {
        json_bytes_to_lkir_bin(&raw)
    }
}

pub const CACHE_SCHEMA: &str = "lamb_kernel_cache_entry_v1";

pub struct CacheStore {
    dir: PathBuf,
    exe_sha: String,
    seq: AtomicU64,
}

#[derive(Clone, Debug)]
pub struct CachedRecord {
    pub key: String,
    pub mode: String,
    pub compat: String,
    pub ir_sha256: String,
    pub accepted: bool,
    pub arena_words_budget: u32,
    pub arena_words_peak: u32,
    pub decls_checked: u32,
    pub error_kind: Option<String>,
    pub error_detail: Option<String>,
    pub exprs_visited: u64,
    pub first_error_decl: Option<String>,
    pub has_sorry_ax: bool,
    pub memo_evictions: u64,
    pub memo_hits: u64,
    pub memo_misses: u64,
    pub memo_pow2: u32,
    pub used_axioms: Vec<String>,
    pub used_axioms_count: u32,
}

impl CachedRecord {
    fn body_json(&self) -> Value {
        json!({
            "accepted": self.accepted,
            "arena_words_budget": self.arena_words_budget,
            "arena_words_peak": self.arena_words_peak,
            "compat": self.compat,
            "decls_checked": self.decls_checked,
            "error_detail": self.error_detail,
            "error_kind": self.error_kind,
            "exprs_visited": self.exprs_visited,
            "first_error_decl": self.first_error_decl,
            "has_sorry_ax": self.has_sorry_ax,
            "ir_sha256": self.ir_sha256,
            "key": self.key,
            "memo_evictions": self.memo_evictions,
            "memo_hits": self.memo_hits,
            "memo_misses": self.memo_misses,
            "memo_pow2": self.memo_pow2,
            "mode": self.mode,
            "schema": CACHE_SCHEMA,
            "used_axioms": self.used_axioms,
            "used_axioms_count": self.used_axioms_count,
        })
    }

    pub fn to_outcome(&self) -> CheckOutcome {
        let error_kind = self.error_kind.as_deref().map(parse_error_kind);
        CheckOutcome {
            accepted: self.accepted,
            arena_words_budget: self.arena_words_budget,
            arena_words_peak: self.arena_words_peak,
            decls_checked: self.decls_checked,
            exprs_visited: self.exprs_visited,
            error_kind,
            ir_error: None,
            first_error_decl_idx: None,
            first_error_name_idx: None,
            has_sorry_ax: self.has_sorry_ax,
            memo_pow2: self.memo_pow2,
            memo_hits: self.memo_hits,
            memo_misses: self.memo_misses,
            memo_evictions: self.memo_evictions,
            whnf_hits: 0,
            whnf_misses: 0,
            whnf_evictions: 0,
            infer_hits: 0,
            infer_misses: 0,
            infer_evictions: 0,
            used_axioms_count: self.used_axioms_count,
        }
    }
}

fn parse_error_kind(s: &str) -> ErrorKind {
    match s {
        "arena_oom" => ErrorKind::ArenaOom,
        "malformed_ir" => ErrorKind::MalformedIr,
        "invalid_memo_pow2" => ErrorKind::InvalidMemoPow2,
        "already_declared" => ErrorKind::AlreadyDeclared,
        "unknown_constant" => ErrorKind::UnknownConstant,
        "decl_type_mismatch" => ErrorKind::DeclTypeMismatch,
        "thm_type_is_not_prop" => ErrorKind::ThmTypeIsNotProp,
        "app_type_mismatch" => ErrorKind::AppTypeMismatch,
        "expr_type_mismatch" => ErrorKind::ExprTypeMismatch,
        "let_type_mismatch" => ErrorKind::LetTypeMismatch,
        "fun_expected" => ErrorKind::FunExpected,
        "type_expected" => ErrorKind::TypeExpected,
        "invalid_proj" => ErrorKind::InvalidProj,
        "duplicate_level_param" => ErrorKind::DuplicateLevelParam,
        "unknown_level_param" => ErrorKind::UnknownLevelParam,
        "level_param_arity" => ErrorKind::LevelParamArity,
        "invalid_induct" => ErrorKind::InvalidInduct,
        "invalid_quot" => ErrorKind::InvalidQuot,
        "unsafe_in_safe" => ErrorKind::UnsafeInSafe,
        "partial_in_safe" => ErrorKind::PartialInSafe,
        "whnf_limit" => ErrorKind::WhnfLimit,
        "stack_overflow" => ErrorKind::StackOverflow,
        _ => ErrorKind::Other,
    }
}

impl CacheStore {
    pub fn open(dir: &str) -> Result<Self, String> {
        let path = PathBuf::from(dir);
        fs::create_dir_all(&path)
            .map_err(|e| format!("failed to create --cache-dir '{dir}': {e}"))?;
        let exe = std::env::current_exe()
            .map_err(|e| format!("failed to locate kernel binary for cache key: {e}"))?;
        let exe_bytes = fs::read(&exe)
            .map_err(|e| format!("failed to read kernel binary '{}' for cache key: {e}", exe.display()))?;
        Ok(Self {
            dir: path,
            exe_sha: digest(&exe_bytes),
            seq: AtomicU64::new(0),
        })
    }

    pub fn key(&self, mode: &str, args: &Args<'_>, ir_sha: &str) -> String {
        let mut ctx = digest::Context::new(&SHA256);
        ctx.update(b"lamb_kernel_cache_key_v1\0");
        ctx.update(mode.as_bytes());
        ctx.update(b"\0");
        ctx.update(self.exe_sha.as_bytes());
        ctx.update(b"\0");
        ctx.update(args.compat.as_str().as_bytes());
        ctx.update(b"\0");
        ctx.update(&args.budget.to_le_bytes());
        ctx.update(&args.config.memo_pow2.to_le_bytes());
        ctx.update(b"\0");
        ctx.update(ir_sha.as_bytes());
        let hash = ctx.finish();
        let bytes = hash.as_ref().try_into().expect("SHA-256 is 32 bytes");
        String::from_utf8(sha256_hex(bytes).to_vec()).unwrap()
    }

    fn entry_path(&self, key: &str) -> PathBuf {
        self.dir.join(format!("{key}.json"))
    }

    pub fn get(&self, key: &str, mode: &str, args: &Args<'_>, ir_sha: &str) -> Option<CachedRecord> {
        let bytes = fs::read(self.entry_path(key)).ok()?;
        let val: Value = serde_json::from_slice(&bytes).ok()?;
        let obj = val.as_object()?;
        if obj.get("schema")?.as_str()? != CACHE_SCHEMA
            || obj.get("key")?.as_str()? != key
            || obj.get("mode")?.as_str()? != mode
            || obj.get("compat")?.as_str()? != args.compat.as_str()
            || obj.get("ir_sha256")?.as_str()? != ir_sha
        {
            return None;
        }
        let budget = u32::try_from(obj.get("arena_words_budget")?.as_u64()?).ok()?;
        let memo_pow2 = u32::try_from(obj.get("memo_pow2")?.as_u64()?).ok()?;
        if budget != args.budget || memo_pow2 != args.config.memo_pow2 {
            return None;
        }
        let stored_sum = obj.get("entry_sha256")?.as_str()?;
        let mut without_sum = obj.clone();
        without_sum.remove("entry_sha256");
        let canonical = crate::report::line(&Value::Object(without_sum));
        if digest(canonical.as_bytes()) != stored_sum {
            return None;
        }
        let accepted = obj.get("accepted")?.as_bool()?;
        let error_kind = match obj.get("error_kind")? {
            Value::Null => None,
            Value::String(s) => Some(s.clone()),
            _ => return None,
        };
        if accepted != error_kind.is_none() {
            return None;
        }
        let error_detail = match obj.get("error_detail")? {
            Value::Null => None,
            Value::String(s) => Some(s.clone()),
            _ => return None,
        };
        let first_error_decl = match obj.get("first_error_decl")? {
            Value::Null => None,
            Value::String(s) => Some(s.clone()),
            _ => return None,
        };
        let used_axioms = obj
            .get("used_axioms")?
            .as_array()?
            .iter()
            .map(|v| v.as_str().map(String::from))
            .collect::<Option<Vec<_>>>()?;
        Some(CachedRecord {
            key: key.to_string(),
            mode: mode.to_string(),
            compat: args.compat.as_str().to_string(),
            ir_sha256: ir_sha.to_string(),
            accepted,
            arena_words_budget: budget,
            arena_words_peak: u32::try_from(obj.get("arena_words_peak")?.as_u64()?).ok()?,
            decls_checked: u32::try_from(obj.get("decls_checked")?.as_u64()?).ok()?,
            error_kind,
            error_detail,
            exprs_visited: obj.get("exprs_visited")?.as_u64()?,
            first_error_decl,
            has_sorry_ax: obj.get("has_sorry_ax")?.as_bool()?,
            memo_evictions: obj.get("memo_evictions")?.as_u64()?,
            memo_hits: obj.get("memo_hits")?.as_u64()?,
            memo_misses: obj.get("memo_misses")?.as_u64()?,
            memo_pow2,
            used_axioms,
            used_axioms_count: u32::try_from(obj.get("used_axioms_count")?.as_u64()?).ok()?,
        })
    }

    pub fn put(&self, rec: &CachedRecord) -> Result<(), String> {
        let mut body = rec.body_json();
        let canonical = crate::report::line(&body);
        let sum = digest(canonical.as_bytes());
        body["entry_sha256"] = json!(sum);
        let payload = crate::report::line(&body);
        let seq = self.seq.fetch_add(1, Ordering::Relaxed);
        let tmp = self
            .dir
            .join(format!(".{}.tmp.{}.{}", rec.key, std::process::id(), seq));
        let dst = self.entry_path(&rec.key);
        fs::write(&tmp, payload.as_bytes())
            .map_err(|e| format!("failed to write cache entry '{}': {e}", tmp.display()))?;
        fs::rename(&tmp, &dst).map_err(|e| {
            let _ = fs::remove_file(&tmp);
            format!("failed to commit cache entry '{}': {e}", dst.display())
        })
    }
}

thread_local! {
    static VALIDATE_SCRATCH: RefCell<Vec<u32>> = const { RefCell::new(Vec::new()) };
}

pub fn validate(bin: &[u8]) -> Result<IrView<'_>, String> {
    let h = IrView::parse_header(bin).map_err(|e| e.to_string())?;
    // A truncated wire header cannot force an expression-sized allocation.
    let words = if h.total_bytes().map_err(|e| e.to_string())? == bin.len() {
        h.n_exprs as usize
    } else {
        0
    };
    // IrView::validate writes every scratch[idx] strictly before reading it
    // (enforced backward DAG edges), so reusing the buffer skips calloc/mmap churn.
    VALIDATE_SCRATCH.with(|cell| {
        let mut scratch = cell.borrow_mut();
        if scratch.len() < words {
            scratch.resize(words, 0);
        }
        IrView::validate(bin, &mut scratch[..words]).map_err(|e| e.to_string())
    })
}

// A thread can fail during TLS initialization even after spawn succeeds.
// Reserve headroom for the stacks, glibc heap mappings and scalar replays.
#[cfg(target_os = "linux")]
pub fn available(jobs: usize, budget: u32) -> usize {
    if jobs == 1 {
        return 1;
    }
    fn field<'a>(s: &'a str, key: &str) -> Option<&'a str> {
        s.lines()
            .find_map(|line| line.strip_prefix(key))?
            .split_whitespace()
            .next()
    }
    let Ok(limits) = fs::read_to_string("/proc/self/limits") else {
        return 1;
    };
    if field(&limits, "Max open files")
        .and_then(|s| s.parse::<usize>().ok())
        .is_some_and(|n| n < jobs + 3)
    {
        return 1;
    }
    let limit = field(&limits, "Max address space");
    if limit == Some("unlimited") {
        return jobs;
    }
    let Some(limit) = limit.and_then(|s| s.parse::<u64>().ok()) else {
        return 1;
    };
    let used = fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|s| field(&s, "VmSize:")?.parse::<u64>().ok());
    let Some(used) = used else {
        return 1;
    };
    let stack = std::env::var("RUST_MIN_STACK")
        .ok()
        .and_then(|s| s.parse::<u64>().ok())
        .unwrap_or(2 << 20);
    let extra = stack
        .saturating_add(128 << 20)
        .saturating_mul((jobs - 1) as u64);
    let need = extra.saturating_add(jobs as u64 * u64::from(budget) * 4);
    if limit.saturating_sub(used.saturating_mul(1024)) >= need {
        jobs
    } else {
        1
    }
}

#[cfg(not(target_os = "linux"))]
pub fn available(jobs: usize, _: u32) -> usize {
    jobs
}

#[derive(Default)]
pub struct Worker {
    jobs: usize,
    arena: Vec<u32>,
    pub ids: Vec<u32>,
}

impl Worker {
    pub fn new(jobs: usize) -> Self {
        Self {
            jobs,
            ..Self::default()
        }
    }

    pub fn check(&mut self, view: &IrView<'_>, args: &Args<'_>) -> CheckOutcome {
        self.ids.resize((view.n_decls() as usize).max(1), 0);
        let opts = RunOptions {
            compat_lean4: args.compat.is_lean4(),
            dedup: false,
        };
        if let Some(result) = lamb_kernel_fast::check_with_options(
            view,
            args.budget,
            args.config,
            &mut self.ids,
            self.jobs,
            opts,
        ) {
            return result;
        }
        self.replay(view,args)
    }

    fn replay(&mut self,view:&IrView<'_>,args:&Args<'_>) -> CheckOutcome {
        let budget = args.budget;
        let config = args.config;
        // Loading rejects malformed input first, exactly like v1. Inside the
        // kernel the validation scratch requirement precedes the prelude guard.
        if view.n_exprs() > budget {
            return CheckOutcome::error(ErrorKind::ArenaOom, None, budget, 0, config.memo_pow2);
        }
        if !valid_prelude(view) {
            return CheckOutcome::error(
                ErrorKind::InvalidInduct,
                None,
                budget,
                view.n_exprs(),
                config.memo_pow2,
            );
        }
        self.ids.resize((view.n_decls() as usize).max(1), 0);
        if self.arena.len() != budget as usize {
            self.arena = vec![0; budget as usize];
        }
        let mut result=check_ir_view_in_arena(view,&mut self.arena,config,&mut self.ids);
        result.arena_words_peak = result.arena_words_peak.max(view.n_exprs());
        result
    }
}

// Each worker gets its initial assignment before launch. Pull the remainder
// from one queue, and let the caller drain work if a helper cannot start.
fn run<T: Send>(
    workers: &mut [Worker],
    mut tasks: impl Iterator<Item = T> + Send,
    exec: impl Fn(&mut Worker, T) + Sync,
) {
    if workers.len() == 1 {
        return tasks.for_each(|task| exec(&mut workers[0], task));
    }
    let mut first: Vec<_> = workers.iter_mut().map(|w| (w, tasks.next())).collect();
    let rest = Mutex::new(tasks);
    let work = |(worker, task): &mut (&mut Worker, Option<T>)| {
        while let Some(t) = task.take().or_else(|| rest.lock().unwrap().next()) {
            exec(worker, t);
        }
    };
    let (caller, helpers) = first.split_last_mut().unwrap();
    let mut launched = 0;
    thread::scope(|s| {
        for w in &mut *helpers {
            if thread::Builder::new().spawn_scoped(s, || work(w)).is_err() {
                break;
            }
            launched += 1;
        }
        work(caller);
    });
    helpers[launched..].iter_mut().for_each(work);
}

pub type File = OnceLock<Result<Vec<u8>,String>>;

pub struct Pass<'a> {
    pub inputs:Vec<Input<'a>>,
    pub results:Vec<Measurement>,
    pub elapsed:u128,
    pub dedup_stats:Option<DedupStats>,
}

// Digest and lowering share an immutable byte buffer. All loads, hashes
// and results are collected in argument order, including error paths.
pub fn process<'a>(bins:&'a [File],args:&'a Args<'_>)->Result<Pass<'a>,String> {
    let raw=|i:usize| {
        let path=args.paths[i];
        bins[i].get_or_init(||read(path,args.format))
            .as_deref().map_err(|e|format!("{path}: {e}"))
    };
    let parse=|i:usize|validate(raw(i)?).map_err(|e|format!("{}: {e}",args.paths[i]));
    let n=bins.len();
    let serial_inputs=|inputs:&mut Vec<Input<'a>>|->Result<(),String> {
        inputs.reserve(n);
        for (i,&path) in args.paths.iter().enumerate() {
            let view=parse(i)?;
            let sha=if args.no_hash {String::new()} else {digest(raw(i)?)};
            inputs.push(Input{path,view,sha});
        }
        Ok(())
    };
    let use_dedup = args.dedup && args.repeat == 1 && args.warmup == 0;
    if !use_dedup && (args.jobs==1 || n>128 || args.repeat!=1 || args.warmup!=0) {
        // Preserve v1's serial preflight under tight resource limits.
        let mut inputs=Vec::new();
        serial_inputs(&mut inputs)?;
        let (results,elapsed)=batch(&inputs,args);
        return Ok(Pass{inputs,results,elapsed,dedup_stats:None});
    }
    let sizes:Vec<_>=args.paths.iter().map(|p|fs::symlink_metadata(p).map_or(0,|m|m.len())).collect();
    let total=sizes.iter().fold(0u64,|n,v|n.saturating_add(*v));
    let width=if use_dedup {
        args.jobs
    } else {
        args.jobs.min((total/(48<<10)).max(1) as usize)
    };
    if !use_dedup && width==1 {
        // Tiny batches skip scheduler/OnceLock/thread-pool overhead entirely.
        let mut inputs=Vec::new();
        serial_inputs(&mut inputs)?;
        let mut worker=Worker::new(1);
        let start=Instant::now();
        let results=inputs.iter().enumerate().map(|(index,input)| {
            let t=Instant::now();
            let outcome=worker.check(&input.view,args);
            Measurement{index,outcome,ns:t.elapsed().as_nanos()}
        }).collect();
        return Ok(Pass{inputs,results,elapsed:start.elapsed().as_nanos(),dedup_stats:None});
    }
    let views:Vec<_>=(0..n).map(|_|OnceLock::new()).collect();
    let hashes:Vec<_>=if args.no_hash {
        Vec::new()
    } else {
        (0..n).map(|_|OnceLock::new()).collect()
    };
    let opts = RunOptions {
        compat_lean4: args.compat.is_lean4(),
        dedup: use_dedup,
    };
    let dedup_cache = use_dedup.then(DedupCache::new);
    let start=Instant::now();
    let checked=lamb_kernel_fast::schedule_with_options(
        &sizes,args.budget,args.config,width,opts,dedup_cache.as_ref(),
        |i| views[i].get_or_init(||parse(i)).as_ref().ok().copied(),
        |i| {
            if !args.no_hash {
                hashes[i].get_or_init(||raw(i).map(digest));
            }
        },
    );
    let mut inputs=Vec::with_capacity(n);
    if args.no_hash {
        for (&path,v) in args.paths.iter().zip(views) {
            inputs.push(Input{path,view:v.into_inner().unwrap()?,sha:String::new()});
        }
    } else {
        for ((&path,v),h) in args.paths.iter().zip(views).zip(hashes) {
            inputs.push(Input{path,view:v.into_inner().unwrap()?,sha:h.into_inner().unwrap()?});
        }
    }
    let mut scalar=Worker::new(1);
    let results=checked.into_iter().enumerate().map(|(index,res)|{
        let (outcome,ns)=res.unwrap_or_else(|| {
            let t=Instant::now();
            let oc=scalar.replay(&inputs[index].view,args);
            (oc,t.elapsed().as_nanos())
        });
        Measurement{index,outcome,ns}
    }).collect();
    let dedup_stats = dedup_cache.as_ref().map(DedupCache::stats);
    Ok(Pass{inputs,results,elapsed:start.elapsed().as_nanos(),dedup_stats})
}

pub struct Measurement {
    pub index: usize,
    pub outcome: CheckOutcome,
    pub ns: u128,
}

struct Task {
    measurement: Measurement,
    warmup: u32,
    repeat: u32,
}

fn share(count: u32, i: u32, copies: u32) -> u32 {
    count / copies + u32::from(i < count % copies)
}

fn workers(costs: &[u64], jobs: usize) -> Vec<Worker> {
    let total = costs.iter().sum::<u64>();
    let mut widths = vec![1; jobs.min(costs.len())];
    // Give a dominant file more than one core when it alone exceeds a fair
    // share of the pass. Spare cores go to the largest remaining cost/core.
    while widths.len() > 1 && costs.len() >= jobs {
        let best = (0..widths.len() - 1)
            .max_by_key(|&i| costs[i] / widths[i] as u64)
            .unwrap();
        if costs[best] * jobs as u64 * 4 <= total * widths[best] as u64 * 5 {
            break;
        }
        widths.pop();
        widths[best] += 1;
    }
    while widths.iter().sum::<usize>() < jobs {
        let best = (0..widths.len())
            .max_by_key(|&i| costs[i] / widths[i] as u64)
            .unwrap();
        widths[best] += 1;
    }
    widths.into_iter().map(Worker::new).collect()
}

pub fn batch(inputs: &[Input<'_>], args: &Args<'_>) -> (Vec<Measurement>, u128) {
    let copies = args.repeat.min(args.jobs as u32);
    let mut tasks = Vec::new();
    for index in 0..inputs.len() {
        for i in 0..copies {
            tasks.push(Task {
                measurement: Measurement {
                    index,
                    outcome: CheckOutcome::error(
                        ErrorKind::Other,
                        None,
                        args.budget,
                        0,
                        args.config.memo_pow2,
                    ),
                    ns: 0,
                },
                warmup: share(args.warmup, i, copies),
                repeat: share(args.repeat, i, copies),
            });
        }
    }
    let cost = |t: &Task| u64::from(inputs[t.measurement.index].view.n_exprs().max(1));
    if args.jobs > 1 {
        tasks.sort_by_key(|t| Reverse(cost(t)));
    }
    let mut workers = workers(&tasks.iter().map(cost).collect::<Vec<_>>(), args.jobs);
    if args.warmup != 0 {
        run(&mut workers, tasks.iter(), |worker, task| {
            for _ in 0..task.warmup {
                worker.check(&inputs[task.measurement.index].view, args);
            }
        });
    }
    let start = Instant::now();
    run(&mut workers, tasks.iter_mut(), |worker, task| {
        let m = &mut task.measurement;
        let t = Instant::now();
        for _ in 0..task.repeat {
            m.outcome = worker.check(&inputs[m.index].view, args);
        }
        m.ns = t.elapsed().as_nanos();
    });
    let elapsed = start.elapsed().as_nanos();
    tasks.sort_by_key(|t| t.measurement.index);
    let results = tasks.into_iter().map(|t| t.measurement).collect::<Vec<_>>();
    let mut merged = Vec::with_capacity(inputs.len());
    for group in results.chunks(copies as usize) {
        merged.push(Measurement {
            index: group[0].index,
            outcome: group[0].outcome,
            ns: group.iter().map(|m| m.ns).sum::<u128>() / u128::from(args.repeat),
        });
    }
    (merged, elapsed)
}

#[cfg(test)]
#[path = "tests.rs"]
mod tests;
