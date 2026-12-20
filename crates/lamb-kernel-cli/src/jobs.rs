//! Host scheduling only. Each worker owns its arena, scratch IDs and outputs.
//! Inputs are immutable and the caller observes results in argument order.

mod strata;

use std::thread;
use std::time::Instant;

use lamb_kernel_core::ir::IrView;
use lamb_kernel_core::{
    check_ir_view_in_arena, CheckConfig, CheckOutcome, ErrorKind, MAX_MEMO_POW2,
};

use super::boundary::check_lkir_in_arena;
use super::prelude::valid_prelude;
use super::{load_to_lkir_bin, sha256_hex_str, Format, LoadedBatchItem};

pub(super) fn parse(value: Option<&String>) -> Result<usize, String> {
    match value.map(String::as_str) {
        Some("1") => Ok(1),
        Some("4") => Ok(4),
        Some("8") => Ok(8),
        Some(v) => Err(format!("invalid --jobs '{v}', expected 1|4|8")),
        None => Err("missing value for --jobs".into()),
    }
}

/// A successful spawn can still abort during TLS or alternate signal stack
/// initialization under RLIMIT_AS. Check the current virtual size *after*
/// reserving the arenas. On 64-bit glibc, aligning a fresh 64 MiB allocator
/// heap may transiently require a 128 MiB mapping per helper. Budget that
/// address space conservatively without allocating it.
#[cfg(target_os = "linux")]
fn thread_space(helpers: usize) -> bool {
    fn field<'a>(text: &'a str, name: &str) -> Option<&'a str> {
        text.lines()
            .find_map(|line| line.strip_prefix(name))?
            .split_whitespace()
            .next()
    }
    let Ok(limits) = std::fs::read_to_string("/proc/self/limits") else {
        return false;
    };
    let cap = field(&limits, "Max address space");
    if cap == Some("unlimited") {
        return true;
    }
    let Some(limit) = cap.and_then(|v| v.parse::<usize>().ok()) else {
        return false;
    };
    let used_kib = std::fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|s| field(&s, "VmSize:")?.parse::<usize>().ok());
    let Some(used) = used_kib else {
        return false;
    };
    let stack = std::env::var("RUST_MIN_STACK")
        .ok()
        .and_then(|value| value.parse::<usize>().ok())
        .unwrap_or(2 << 20);
    let extra = helpers.saturating_mul(stack.saturating_add(128 << 20));
    limit.saturating_sub(used.saturating_mul(1024)) >= extra
}

/// Count the caller as one worker. If the OS refuses another thread, finish
/// the remaining assignments locally after the scoped borrows have ended.
fn run_workers<T: Send>(workers: &mut [T], work: impl Fn(&mut T) + Sync) {
    let Some((first, rest)) = workers.split_first_mut() else {
        return;
    };
    if rest.is_empty() {
        return work(first);
    }
    #[cfg(target_os = "linux")]
    if !thread_space(rest.len()) {
        workers.iter_mut().for_each(work);
        return;
    }
    let mut spawned = 0;
    thread::scope(|scope| {
        for worker in &mut *rest {
            if thread::Builder::new()
                .spawn_scoped(scope, || work(worker))
                .is_err()
            {
                break;
            }
            spawned += 1;
        }
        work(first);
    });
    for worker in &mut rest[spawned..] {
        work(worker);
    }
}

/// Open and validate in argument order. This keeps the descriptor budget at
/// one file and avoids loading any input after the first error.
pub(super) fn preload(paths: Vec<String>, fmt: Format) -> Result<Vec<LoadedBatchItem>, String> {
    let mut entries = Vec::with_capacity(paths.len());
    for path in paths {
        let bin = load_to_lkir_bin(std::path::Path::new(&path), fmt)
            .map_err(|e| format!("{path}: {e}"))?;
        let n_decls = IrView::parse_header(&bin)
            .map(|h| h.n_decls as usize)
            .unwrap_or(0)
            .max(1);
        entries.push(LoadedBatchItem {
            path,
            bin,
            ir_sha256: String::new(),
            n_decls,
        });
    }
    Ok(entries)
}

/// Hash only after releasing the checker arenas. Use the effective width so
/// a serial fallback never starts another group of threads for reporting.
fn hash_inputs(entries: &mut [LoadedBatchItem], jobs: usize) {
    let chunk = entries.len().div_ceil(jobs).max(1);
    let mut chunks: Vec<_> = entries.chunks_mut(chunk).collect();
    run_workers(&mut chunks, |group| {
        for item in group.iter_mut() {
            item.ir_sha256 = sha256_hex_str(&item.bin);
        }
    });
}

pub(super) fn check(
    bin: &[u8],
    arena: &mut [u32],
    config: CheckConfig,
    axiom_ids: &mut [u32],
    jobs: usize,
) -> CheckOutcome {
    if jobs == 1 || config.memo_pow2 > MAX_MEMO_POW2 {
        return check_lkir_in_arena(bin, arena, config, axiom_ids);
    }
    let Ok(view) = IrView::validate(bin, arena) else {
        // Delegate invalid-input vs validation-scratch OOM precedence to the kernel.
        return check_lkir_in_arena(bin, arena, config, axiom_ids);
    };
    // The whole module must satisfy the same primitive guard as serial check.
    // A partial declaration list cannot establish the guard for the original.
    if !valid_prelude(&view) {
        return check_lkir_in_arena(bin, arena, config, axiom_ids);
    }
    if let Some(outcome) = strata::check(&view, arena, config, axiom_ids, jobs) {
        return outcome;
    }
    // Same validated-view path and scratch high-water mark as check_lkir_in_arena.
    let mut result = check_ir_view_in_arena(&view, arena, config, axiom_ids);
    result.arena_words_peak = result.arena_words_peak.max(view.n_exprs());
    result
}

struct File<'a> {
    item: &'a LoadedBatchItem,
    index: usize,
    warmup: u32,
    repeat: u32,
    last: CheckOutcome,
    elapsed_ns: u128,
}

#[derive(Default)]
struct Worker<'a> {
    bytes: u128,
    files: Vec<File<'a>>,
    arena: Vec<u32>,
    axiom_ids: Vec<u32>,
}

/// Split passes without allocating a record per repetition (repeat is a u32).
fn share(passes: u32, lane: u32, lanes: u32) -> u32 {
    passes / lanes + u32::from(lane < passes % lanes)
}

pub(super) fn batch(
    items: &mut [LoadedBatchItem],
    arena_words: u32,
    config: CheckConfig,
    jobs: usize,
    warmup: u32,
    repeat: u32,
) -> (Vec<CheckOutcome>, Vec<u128>, u128) {
    let initial = CheckOutcome::error(ErrorKind::Other, None, arena_words, 0, config.memo_pow2);
    let width = jobs.min(items.len().saturating_mul(repeat as usize));
    let mut workers: Vec<_> = (0..width).map(|_| Worker::default()).collect();
    let mut order: Vec<_> = items.iter().enumerate().collect();
    // Spread repeats of a large input across lanes. Give the biggest inputs
    // first pick of the least busy workers. Preserve serial traversal at jobs=1.
    if width > 1 {
        order.sort_by_key(|(_, item)| std::cmp::Reverse(item.bin.len()));
    }
    let lanes = repeat.min(width as u32);
    for (index, item) in order {
        workers.sort_by_key(|w| w.bytes);
        for (lane, w) in workers.iter_mut().take(lanes as usize).enumerate() {
            let repeat = share(repeat, lane as u32, lanes);
            w.bytes += (item.bin.len() as u128) * (repeat as u128);
            w.files.push(File {
                item,
                index,
                warmup: share(warmup, lane as u32, lanes),
                repeat,
                last: initial,
                elapsed_ns: 0,
            });
        }
    }
    // The first arena is the same demand-zero allocation as in serial check.
    // Reserve all additional storage before launching any checks. Failure to
    // acquire a helper must not turn a serial success into a process abort.
    for (i, worker) in workers.iter_mut().enumerate() {
        let max_decls = worker
            .files
            .iter()
            .map(|f| f.item.n_decls)
            .max()
            .unwrap_or(1);
        if i == 0 {
            worker.arena = vec![0; arena_words as usize];
        } else if worker
            .arena
            .try_reserve_exact(arena_words as usize)
            .is_err()
            || worker.axiom_ids.try_reserve_exact(max_decls).is_err()
        {
            drop(workers);
            return batch(items, arena_words, config, 1, warmup, repeat);
        }
        worker.axiom_ids.resize(max_decls, 0);
    }
    // A single, non-repeated file can use the same declaration split as check.
    // For multiple files/passes the outer workers already own the job budget.
    let inner_jobs = if width == 1 { jobs } else { 1 };
    if warmup != 0 {
        run_workers(&mut workers, |w| {
            w.arena.resize(arena_words as usize, 0);
            for pass in 0..warmup.div_ceil(lanes) {
                for f in &w.files {
                    if pass < f.warmup {
                        check(
                            &f.item.bin,
                            &mut w.arena,
                            config,
                            &mut w.axiom_ids[..f.item.n_decls],
                            inner_jobs,
                        );
                    }
                }
            }
        });
    }
    // Wall time includes thread startup and the host-side prelude guard.
    // The core reuses its private flat arena on every pass.
    let start = Instant::now();
    run_workers(&mut workers, |w| {
        w.arena.resize(arena_words as usize, 0);
        for pass in 0..repeat.div_ceil(lanes) {
            for f in &mut w.files {
                if pass < f.repeat {
                    let t = Instant::now();
                    f.last = check(
                        &f.item.bin,
                        &mut w.arena,
                        config,
                        &mut w.axiom_ids[..f.item.n_decls],
                        inner_jobs,
                    );
                    f.elapsed_ns += t.elapsed().as_nanos();
                }
            }
        }
    });
    let elapsed = start.elapsed().as_nanos();
    let mut outcomes = vec![initial; items.len()];
    let mut per_file_ns = vec![0; items.len()];
    for w in workers {
        for f in w.files {
            outcomes[f.index] = f.last;
            per_file_ns[f.index] += f.elapsed_ns;
        }
    }
    hash_inputs(items, width);
    (outcomes, per_file_ns, elapsed)
}

#[cfg(test)]
mod tests;
