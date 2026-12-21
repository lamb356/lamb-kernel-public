#![forbid(unsafe_code)]
//! Parallel std host for the frozen LKIR wire format and scalar checker.

mod args;
#[path = "../../lamb-kernel-cli/src/boundary.rs"]
mod boundary;
mod cert;
mod decl_cache;
mod jobs;
#[path = "../../lamb-kernel-cli/src/json.rs"]
mod json;
#[path = "../../lamb-kernel-cli/src/prelude.rs"]
mod prelude;
mod report;
mod serve;

use args::Args;
use boundary::check_lkir_in_arena;
use jobs::{CacheStore, CachedRecord, Measurement, Worker};
use json::json_bytes_to_lkir_bin;
use lamb_kernel_core::{ir::IrView, CheckConfig, MAX_MEMO_POW2};
use lamb_olean_adapter::{export_module, ExportMode};
use report::{error, format_ir_name, line, KERNEL};
use serde_json::json;
use std::{
    env, fs,
    path::{Path, PathBuf},
    process::ExitCode,
    thread,
    time::Instant,
};

fn write(args: &Args<'_>, flag: &str, path: &str, data: &[u8], sha: &str) -> Result<(), u8> {
    fs::write(path, data).map_err(|e| {
        error(
            args,
            "io_error",
            &format!("failed to write {flag} '{path}': {e}"),
            sha,
        )
    })
}

fn check(args: &Args<'_>) -> Result<u8, u8> {
    let malformed = |e: String| error(args, "malformed_ir", &e, "");
    let cache = match args.cache_dir {
        Some(dir) => Some(CacheStore::open(dir).map_err(|e| error(args, "io_error", &e, ""))?),
        None => None,
    };
    if let Some(dcache_dir) = args.decl_cache_dir {
        let mut worker = Worker::new(args.jobs);
        let start = Instant::now();
        // Fast CLI path (no cert emission): overlap `exe_sha` with single-pass read + tree_sha256!
        if args.emit_cert.is_none() && args.emit_cert_v2.is_none() && args.emit_cert_v3.is_none() {
            let (store_res, prehash) = if args.jobs > 1 {
                thread::scope(|s| {
                    let h = s.spawn(|| decl_cache::DeclCacheStore::open(dcache_dir));
                    let p = decl_cache::DeclCacheStore::prehash_file(
                        args.paths[0],
                        args.format,
                        (args.jobs - 1).max(1),
                    );
                    (h.join().unwrap(), p)
                })
            } else {
                (decl_cache::DeclCacheStore::open(dcache_dir), Ok(None))
            };
            let mut store = store_res.map_err(|e| error(args, "io_error", &e, ""))?;
            let prehashed = prehash.map_err(|e| error(args, "malformed_ir", &e, ""))?;
            let (oc, axioms, sha, first_err, mut stats) = store
                .check_file_with_prehash(args.paths[0], args.format, args, &mut worker, prehashed)
                .map_err(|e| error(args, "malformed_ir", &e, ""))?;
            let elapsed = start.elapsed().as_nanos();
            stats.phases.exe_sha_ns = store.open_exe_sha_ns();
            if let Some(path) = args.perf {
                let mut perf = report::check_perf(&oc, elapsed, sha.as_deref());
                perf["decl_cache_total_decls"] = json!(stats.total_decls);
                perf["decl_cache_hits"] = json!(stats.hits);
                perf["decl_cache_hit_decls"] = json!(stats.hits);
                perf["decl_cache_misses"] = json!(stats.misses);
                perf["decl_cache_rechecked_decls"] = json!(stats.rechecked_decls);
                perf["decl_cache_cone_decls"] = json!(stats.cone_decls);
                perf["decl_cache_slice_decls_checked"] = json!(stats.slice_decls_checked);
                perf["decl_cache_manifest_hit"] = json!(stats.manifest_hit);
                perf["decl_cache_delta_reused_decls"] = json!(stats.delta_reused_decls);
                perf["decl_cache_full_fallback"] = json!(stats.full_fallback);
                perf["hash_mode"] = json!(stats.hash_mode.unwrap_or("tree"));
                if let Some(ref tsha) = stats.tree_sha256 {
                    perf["tree_sha256"] = json!(tsha);
                }
                perf["decl_cache_phases_ns"] = stats.phases.to_json();
                if args.compat.is_lean4() {
                    perf["compat"] = json!("lean4");
                }
                write(args, "--perf-out", path, line(&perf).as_bytes(), sha.as_deref().unwrap_or(""))?;
            }
            let mut out = report::fields(&oc, sha.as_deref());
            out["used_axioms"] = json!(axioms);
            out["first_error_decl"] = json!(first_err);
            out["hash_mode"] = json!(stats.hash_mode.unwrap_or("tree"));
            if let Some(ref tsha) = stats.tree_sha256 {
                out["tree_sha256"] = json!(tsha);
            }
            if args.compat.is_lean4() {
                out["compat"] = json!("lean4");
            }
            print!("{}", line(&out));
            return Ok(report::exit(&oc));
        }
        let t_read = Instant::now();
        let bin = jobs::read(args.paths[0], args.format).map_err(malformed)?;
        let file_read_ns = t_read.elapsed().as_nanos() as u64;
        let store =
            decl_cache::DeclCacheStore::open(dcache_dir).map_err(|e| error(args, "io_error", &e, ""))?;
        let t_sha = Instant::now();
        let sha = (!args.no_hash).then(|| jobs::digest(&bin));
        let file_sha_ns = t_sha.elapsed().as_nanos() as u64;
        let err_sha = sha.as_deref().unwrap_or("");
        let t_val = Instant::now();
        let view = jobs::validate(&bin).map_err(malformed)?;
        let validate_ns = t_val.elapsed().as_nanos() as u64;
        let (oc, axioms, mut stats) = store
            .check(&view, args, &mut worker)
            .map_err(|e| error(args, "io_error", &e, err_sha))?;
        let elapsed = start.elapsed().as_nanos();
        stats.phases.exe_sha_ns = store.open_exe_sha_ns();
        stats.phases.file_read_ns = file_read_ns;
        stats.phases.file_sha_ns = file_sha_ns;
        stats.phases.validate_ns = validate_ns;
        if let Some(cert_path) = args.emit_cert {
            if oc.accepted {
                let (cert_text, _) = cert::emit_cert(&view, sha.as_deref(), args.compat.is_lean4());
                write(args, "--emit-cert", cert_path, cert_text.as_bytes(), err_sha)?;
            }
        }
        if let Some(cert_path) = args.emit_cert_v2 {
            if oc.accepted {
                let (cert_text, _) = cert::emit_cert_v2(&view, sha.as_deref(), args.compat.is_lean4());
                write(args, "--emit-cert-v2", cert_path, cert_text.as_bytes(), err_sha)?;
            }
        }
        if let Some(cert_path) = args.emit_cert_v3 {
            if oc.accepted {
                let (cert_text, _) = cert::emit_cert_v3(&view, sha.as_deref(), args.compat.is_lean4());
                write(args, "--emit-cert-v3", cert_path, cert_text.as_bytes(), err_sha)?;
            }
        }
        if let Some(path) = args.perf {
            let mut perf = report::check_perf(&oc, elapsed, sha.as_deref());
            perf["decl_cache_total_decls"] = json!(stats.total_decls);
            perf["decl_cache_hits"] = json!(stats.hits);
            perf["decl_cache_hit_decls"] = json!(stats.hits);
            perf["decl_cache_misses"] = json!(stats.misses);
            perf["decl_cache_rechecked_decls"] = json!(stats.rechecked_decls);
            perf["decl_cache_cone_decls"] = json!(stats.cone_decls);
            perf["decl_cache_slice_decls_checked"] = json!(stats.slice_decls_checked);
            perf["decl_cache_manifest_hit"] = json!(stats.manifest_hit);
            perf["decl_cache_delta_reused_decls"] = json!(stats.delta_reused_decls);
            perf["decl_cache_full_fallback"] = json!(stats.full_fallback);
            perf["decl_cache_phases_ns"] = stats.phases.to_json();
            if args.compat.is_lean4() {
                perf["compat"] = json!("lean4");
            }
            write(args, "--perf-out", path, line(&perf).as_bytes(), err_sha)?;
        }
        let mut out = report::fields(&oc, sha.as_deref());
        out["used_axioms"] = json!(axioms);
        out["first_error_decl"] = json!(oc
            .first_error_name_idx
            .filter(|&n| n != 0)
            .map(|n| format_ir_name(&view, n)));
        if args.compat.is_lean4() {
            out["compat"] = json!("lean4");
        }
        print!("{}", line(&out));
        return Ok(report::exit(&oc));
    }
    let bin = jobs::read(args.paths[0], args.format).map_err(malformed)?;
    if let Some(store) = cache.as_ref() {
        let sha = jobs::digest(&bin);
        let key = store.key("check", args, &sha);
        let start = Instant::now();
        if let Some(rec) = store.get(&key, "check", args, &sha) {
            let elapsed = start.elapsed().as_nanos();
            let out_sha = (!args.no_hash).then_some(sha.as_str());
            if let Some(path) = args.perf {
                let oc = rec.to_outcome();
                let mut perf = report::check_perf(&oc, elapsed, out_sha);
                if args.compat.is_lean4() {
                    perf["compat"] = json!("lean4");
                }
                write(args, "--perf-out", path, line(&perf).as_bytes(), &sha)?;
            }
            let out = report::cached_check(&rec, out_sha, args.compat.is_lean4());
            print!("{}", line(&out));
            return Ok(report::exit(&rec.to_outcome()));
        }
        let view = jobs::validate(&bin).map_err(malformed)?;
        let mut worker = Worker::new(args.jobs);
        let start = Instant::now();
        let oc = worker.check(&view, args);
        let elapsed = start.elapsed().as_nanos();
        let mut out = report::check(&view, &oc, &worker.ids, Some(&sha));
        if args.compat.is_lean4() {
            out["compat"] = json!("lean4");
        }
        let rec = CachedRecord {
            key,
            mode: "check".into(),
            compat: args.compat.as_str().into(),
            ir_sha256: sha.clone(),
            accepted: oc.accepted,
            arena_words_budget: oc.arena_words_budget,
            arena_words_peak: oc.arena_words_peak,
            decls_checked: oc.decls_checked,
            error_kind: out["error_kind"].as_str().map(String::from),
            error_detail: out["error_detail"].as_str().map(String::from),
            exprs_visited: oc.exprs_visited,
            first_error_decl: out["first_error_decl"].as_str().map(String::from),
            has_sorry_ax: oc.has_sorry_ax,
            memo_evictions: oc.memo_evictions,
            memo_hits: oc.memo_hits,
            memo_misses: oc.memo_misses,
            memo_pow2: oc.memo_pow2,
            used_axioms: out["used_axioms"]
                .as_array()
                .map(|a| {
                    a.iter()
                        .filter_map(|v| v.as_str().map(String::from))
                        .collect()
                })
                .unwrap_or_default(),
            used_axioms_count: oc.used_axioms_count,
        };
        store.put(&rec).map_err(|e| error(args, "io_error", &e, &sha))?;
        let out_sha = (!args.no_hash).then_some(sha.as_str());
        if let Some(cert_path) = args.emit_cert {
            if oc.accepted {
                let (cert_text, _) = cert::emit_cert(&view, out_sha, args.compat.is_lean4());
                write(args, "--emit-cert", cert_path, cert_text.as_bytes(), &sha)?;
            }
        }
        if let Some(cert_path) = args.emit_cert_v2 {
            if oc.accepted {
                let (cert_text, _) = cert::emit_cert_v2(&view, out_sha, args.compat.is_lean4());
                write(args, "--emit-cert-v2", cert_path, cert_text.as_bytes(), &sha)?;
            }
        }
        if let Some(cert_path) = args.emit_cert_v3 {
            if oc.accepted {
                let (cert_text, _) = cert::emit_cert_v3(&view, out_sha, args.compat.is_lean4());
                write(args, "--emit-cert-v3", cert_path, cert_text.as_bytes(), &sha)?;
            }
        }
        if args.no_hash {
            out["ir_sha256"] = serde_json::Value::Null;
        }
        if let Some(path) = args.perf {
            let mut perf = report::check_perf(&oc, elapsed, out_sha);
            if args.compat.is_lean4() {
                perf["compat"] = json!("lean4");
            }
            write(args, "--perf-out", path, line(&perf).as_bytes(), &sha)?;
        }
        print!("{}", line(&out));
        return Ok(report::exit(&oc));
    }
    let view = jobs::validate(&bin).map_err(malformed)?;
    let (oc, ids, elapsed, sha, tree_sha) = if args.no_hash {
        let mut worker = Worker::new(args.jobs);
        let start = Instant::now();
        let oc = worker.check(&view, args);
        let elapsed = start.elapsed().as_nanos();
        (oc, worker.ids, elapsed, None, None)
    } else if args.hash_mode == args::HashMode::Tree {
        let mut worker = Worker::new(args.jobs);
        let start = Instant::now();
        let oc = worker.check(&view, args);
        let elapsed = start.elapsed().as_nanos();
        let (t, _lin) = decl_cache::compute_tree_sha_bytes(&bin, args.jobs);
        let thex = String::from_utf8(lamb_kernel_core::ir::sha256_hex(&t).to_vec()).unwrap();
        (oc, worker.ids, elapsed, None, Some(thex))
    } else {
        thread::scope(|scope| {
            let hash = if args.jobs > 1 && bin.len() >= 65_536 {
                thread::Builder::new()
                    .spawn_scoped(scope, || jobs::digest(&bin))
                    .ok()
            } else {
                None
            };
            // A concurrent digest uses one of the caller's requested jobs.
            let mut worker = Worker::new(args.jobs - usize::from(hash.is_some()));
            let start = Instant::now();
            let oc = worker.check(&view, args);
            let elapsed = start.elapsed().as_nanos();
            let sha = hash.map_or_else(|| jobs::digest(&bin), |h| h.join().unwrap());
            (oc, worker.ids, elapsed, Some(sha), None)
        })
    };
    let err_sha = sha.as_deref().unwrap_or("");
    if let Some(path) = args.perf {
        let mut perf = report::check_perf(&oc, elapsed, sha.as_deref());
        if let Some(ref tsha) = tree_sha {
            perf["tree_sha256"] = json!(tsha);
            perf["hash_mode"] = json!("tree");
        }
        if args.compat.is_lean4() {
            perf["compat"] = json!("lean4");
        }
        write(args, "--perf-out", path, line(&perf).as_bytes(), err_sha)?;
    }
    let err_sha = sha.as_deref().unwrap_or("");
    if let Some(cert_path) = args.emit_cert {
        if oc.accepted {
            let (cert_text, _) = cert::emit_cert(&view, sha.as_deref(), args.compat.is_lean4());
            write(args, "--emit-cert", cert_path, cert_text.as_bytes(), err_sha)?;
        }
    }
    if let Some(cert_path) = args.emit_cert_v2 {
        if oc.accepted {
            let (cert_text, _) = cert::emit_cert_v2(&view, sha.as_deref(), args.compat.is_lean4());
            write(args, "--emit-cert-v2", cert_path, cert_text.as_bytes(), err_sha)?;
        }
    }
    if let Some(cert_path) = args.emit_cert_v3 {
        if oc.accepted {
            let (cert_text, _) = cert::emit_cert_v3(&view, sha.as_deref(), args.compat.is_lean4());
            write(args, "--emit-cert-v3", cert_path, cert_text.as_bytes(), err_sha)?;
        }
    }
    let mut out = report::check(&view, &oc, &ids, sha.as_deref());
    if let Some(ref tsha) = tree_sha {
        out["tree_sha256"] = json!(tsha);
        out["hash_mode"] = json!("tree");
    }
    if args.compat.is_lean4() {
        out["compat"] = json!("lean4");
    }
    print!("{}", line(&out));
    Ok(report::exit(&oc))
}

fn batch(args: &Args<'_>) -> Result<u8, u8> {
    if let Some(dcache_dir) = args.decl_cache_dir {
        let store =
            decl_cache::DeclCacheStore::open(dcache_dir).map_err(|e| error(args, "io_error", &e, ""))?;
        let start = Instant::now();
        let mut worker = Worker::new(args.jobs);
        let mut shas = Vec::with_capacity(args.paths.len());
        let mut results = Vec::with_capacity(args.paths.len());
        for (index, &path) in args.paths.iter().enumerate() {
            let bin = jobs::read(path, args.format)
                .map_err(|e| error(args, "malformed_ir", &format!("{path}: {e}"), ""))?;
            let sha = if args.no_hash {
                String::new()
            } else {
                jobs::digest(&bin)
            };
            let view = jobs::validate(&bin)
                .map_err(|e| error(args, "malformed_ir", &format!("{path}: {e}"), &sha))?;
            let t = Instant::now();
            let (outcome, _axioms, _stats) = store
                .check(&view, args, &mut worker)
                .map_err(|e| error(args, "io_error", &e, &sha))?;
            let ns = t.elapsed().as_nanos();
            shas.push(sha);
            results.push(Measurement { index, outcome, ns });
        }
        let elapsed = start.elapsed().as_nanos();
        if let Some(path) = args.perf {
            let avg = elapsed / u128::from(args.repeat);
            let files: Vec<_> = args
                .paths
                .iter()
                .zip(&shas)
                .zip(&results)
                .map(|((&p, s), m)| {
                    let oc = &m.outcome;
                    json!({
                        "arena_words_peak": oc.arena_words_peak,
                        "decls_checked": oc.decls_checked,
                        "elapsed_ns": m.ns,
                        "exprs_visited": oc.exprs_visited,
                        "ir_sha256": (!args.no_hash).then_some(s.as_str()),
                        "path": p,
                    })
                })
                .collect();
            let mut perf = json!({
                "avg_pass_elapsed_ns": avg,
                "elapsed_ns": elapsed,
                "files": files,
                "kernel": KERNEL,
                "repeat": args.repeat,
                "schema": "lamb_kernel_batch_perf_v1",
                "warmup": args.warmup,
            });
            if args.compat.is_lean4() {
                perf["compat"] = json!("lean4");
            }
            write(args, "--out-perf", path, line(&perf).as_bytes(), "")?;
        }
        let (summary, code) = report::batch_summary(args, &args.paths, &shas, &results);
        print!("{}", line(&summary));
        return Ok(code);
    }
    if let Some(dir) = args.cache_dir {
        let store = CacheStore::open(dir).map_err(|e| error(args, "io_error", &e, ""))?;
        let start = Instant::now();
        let n = args.paths.len();
        let mut shas = vec![String::new(); n];
        let mut keys = vec![String::new(); n];
        let mut cached: Vec<Option<CachedRecord>> = vec![None; n];
        let mut miss_indices = Vec::new();
        let mut miss_paths = Vec::new();
        let bins: Vec<_> = (0..n).map(|_| jobs::File::new()).collect();
        for (i, &path) in args.paths.iter().enumerate() {
            let bytes = bins[i]
                .get_or_init(|| jobs::read(path, args.format))
                .as_deref()
                .map_err(|e| error(args, "malformed_ir", &format!("{path}: {e}"), ""))?;
            let sha = jobs::digest(bytes);
            let key = store.key("batch", args, &sha);
            if let Some(rec) = store.get(&key, "batch", args, &sha) {
                cached[i] = Some(rec);
            } else {
                miss_indices.push(i);
                miss_paths.push(path);
            }
            shas[i] = sha;
            keys[i] = key;
        }
        let mut results: Vec<Option<Measurement>> = (0..n).map(|_| None).collect();
        let mut dedup_stats = None;
        let mut miss_perf_ns = vec![0u128; n];
        if !miss_indices.is_empty() {
            let sub_args = Args {
                paths: miss_paths,
                format: args.format,
                budget: args.budget,
                config: args.config,
                jobs: args.jobs,
                perf: None,
                warmup: args.warmup,
                repeat: args.repeat,
                module: None,
                search: Vec::new(),
                sysroot: None,
                mode: args.mode,
                out_lkir: None,
                out_json: None,
                check: false,
                no_hash: true,
                hash_mode: args.hash_mode,
                dedup: args.dedup,
                cache_dir: None,
                decl_cache_dir: None,
                emit_cert: None,
                emit_cert_v2: None,
                emit_cert_v3: None,
                socket: None,
                stdio: false,
                preload_modules: Vec::new(),
                compat: args.compat,
            };
            let sub_bins: Vec<_> = miss_indices
                .iter()
                .map(|&idx| {
                    let f = jobs::File::new();
                    let _ = f.set(bins[idx].get().unwrap().clone());
                    f
                })
                .collect();
            let pass = jobs::process(&sub_bins, &sub_args)
                .map_err(|e| error(args, "malformed_ir", &e, ""))?;
            dedup_stats = pass.dedup_stats;
            for (local_i, m) in pass.results.into_iter().enumerate() {
                let orig = miss_indices[local_i];
                let oc = &m.outcome;
                let rec = CachedRecord {
                    key: keys[orig].clone(),
                    mode: "batch".into(),
                    compat: args.compat.as_str().into(),
                    ir_sha256: shas[orig].clone(),
                    accepted: oc.accepted,
                    arena_words_budget: oc.arena_words_budget,
                    arena_words_peak: oc.arena_words_peak,
                    decls_checked: oc.decls_checked,
                    error_kind: oc.error_kind.map(|k| k.as_str().into()),
                    error_detail: oc.ir_error.map(|e| e.to_string()).or_else(|| oc.error_kind.map(|k| k.as_str().into())),
                    exprs_visited: oc.exprs_visited,
                    first_error_decl: None,
                    has_sorry_ax: oc.has_sorry_ax,
                    memo_evictions: oc.memo_evictions,
                    memo_hits: oc.memo_hits,
                    memo_misses: oc.memo_misses,
                    memo_pow2: oc.memo_pow2,
                    used_axioms: Vec::new(),
                    used_axioms_count: oc.used_axioms_count,
                };
                store.put(&rec).map_err(|e| error(args, "io_error", &e, ""))?;
                miss_perf_ns[orig] = m.ns;
                results[orig] = Some(Measurement {
                    index: orig,
                    outcome: m.outcome,
                    ns: m.ns,
                });
            }
        }
        for i in 0..n {
            if results[i].is_none() {
                let rec = cached[i].take().unwrap();
                results[i] = Some(Measurement {
                    index: i,
                    outcome: rec.to_outcome(),
                    ns: miss_perf_ns[i],
                });
            }
        }
        let elapsed = start.elapsed().as_nanos();
        let final_results: Vec<_> = results.into_iter().map(Option::unwrap).collect();
        if let Some(path) = args.perf {
            let avg = elapsed / u128::from(args.repeat);
            let files: Vec<_> = args
                .paths
                .iter()
                .zip(&shas)
                .zip(&final_results)
                .map(|((&p, s), m)| {
                    let oc = &m.outcome;
                    json!({
                        "arena_words_peak": oc.arena_words_peak,
                        "decls_checked": oc.decls_checked,
                        "elapsed_ns": m.ns,
                        "exprs_visited": oc.exprs_visited,
                        "ir_sha256": (!args.no_hash).then_some(s.as_str()),
                        "path": p,
                    })
                })
                .collect();
            let mut perf = json!({
                "avg_pass_elapsed_ns": avg,
                "elapsed_ns": elapsed,
                "files": files,
                "kernel": KERNEL,
                "repeat": args.repeat,
                "schema": "lamb_kernel_batch_perf_v1",
                "warmup": args.warmup,
            });
            if args.compat.is_lean4() {
                perf["compat"] = json!("lean4");
            }
            if let Some(ds) = dedup_stats {
                perf["dedup_decls_checked"] = json!(ds.decls_checked);
                perf["dedup_decls_reused"] = json!(ds.decls_reused);
                perf["dedup_exprs_skipped"] = json!(ds.exprs_skipped);
            }
            write(args, "--out-perf", path, line(&perf).as_bytes(), "")?;
        }
        let (summary, code) = report::batch_summary(args, &args.paths, &shas, &final_results);
        print!("{}", line(&summary));
        return Ok(code);
    }
    let bins:Vec<_>=args.paths.iter().map(|_|jobs::File::new()).collect();
    let jobs::Pass{inputs,results,elapsed,dedup_stats}=jobs::process(&bins,args)
        .map_err(|e|error(args,"malformed_ir",&e,""))?;
    if let Some(path) = args.perf {
        let perf = report::batch_perf_with_dedup(args, &inputs, &results, elapsed, dedup_stats);
        write(args, "--out-perf", path, line(&perf).as_bytes(), "")?;
    }
    Ok(report::batch(args, &inputs, &results))
}

fn olean(args: &Args<'_>) -> Result<u8, u8> {
    let module = args.module.unwrap();
    let mode = if args.mode == "slice" {
        ExportMode::Slice
    } else {
        ExportMode::Full
    };
    let mut search: Vec<_> = args.search.iter().map(PathBuf::from).collect();
    if let Some(root) = args.sysroot {
        let lib = Path::new(root).join("lib/lean");
        search.push(if lib.is_dir() {
            lib
        } else {
            PathBuf::from(root)
        });
    }
    let refs: Vec<_> = search.iter().map(PathBuf::as_path).collect();
    // Export requests still use the canonical encoder. Pure checks use
    // the typed DAG directly and stream the digest without a wire buffer.
    if args.check && args.out_lkir.is_none() && args.out_json.is_none() && args.emit_cert_v2.is_none() && args.emit_cert_v3.is_none() {
        let direct = lamb_olean_fast::check_module_parallel_opts(
            module,
            &refs,
            mode,
            args.budget,
            args.config,
            args.jobs,
            !args.no_hash,
        )
        .map_err(|e| error(args, "olean_error", &e.to_string(), ""))?;
        let sha_opt = (!args.no_hash).then_some(direct.ir_sha256.as_str());
        let sha_err = sha_opt.unwrap_or("");
        let oc = direct.outcome;
        let mut checked = report::fields(&oc, sha_opt);
        checked["used_axioms"] = json!(direct.used_axioms);
        checked["first_error_decl"] = json!(direct.first_error_decl);
        let mut out = json!({
            "decls_exported": direct.decls_exported,
            "ir_sha256": sha_opt,
            "lean_version": direct.lean_version,
            "lkir_bytes": direct.lkir_bytes,
            "mode": args.mode,
            "module": module,
            "modules_loaded": direct.modules_loaded,
            "schema": "lamb_kernel_olean_v1",
            "check": checked
        });
        if args.compat.is_lean4() {
            out["compat"] = json!("lean4");
        }
        if let Some(path) = args.perf {
            let mut perf = report::olean_perf(
                Some((&oc, direct.kernel_check_ns)),
                direct.mmap_export_ns,
                module,
                sha_err,
            );
            if args.no_hash {
                perf["ir_sha256"] = serde_json::Value::Null;
            }
            if args.compat.is_lean4() {
                perf["compat"] = json!("lean4");
            }
            write(args, "--perf-out", path, line(&perf).as_bytes(), sha_err)?;
        }
        print!("{}", line(&out));
        return Ok(report::exit(&oc));
    }
    let start = Instant::now();
    let exp = export_module(module, &refs, mode, args.out_json.is_some())
        .map_err(|e| error(args, "olean_error", &e.to_string(), ""))?;
    let export_ns = start.elapsed().as_nanos();
    let sha = &exp.ir_sha256;
    if let Some(path) = args.out_lkir {
        write(args, "--out-lkir", path, &exp.lkir_bytes, sha)?;
    }
    if let (Some(path), Some(doc)) = (args.out_json, &exp.canon_json) {
        write(args, "--out-json", path, doc.as_bytes(), sha)?;
    }
    let mut out = json!({
        "decls_exported": exp.decls_exported,
        "ir_sha256": sha,
        "lean_version": exp.lean_version,
        "lkir_bytes": exp.lkir_bytes.len(),
        "mode": args.mode,
        "module": module,
        "modules_loaded": exp.modules_loaded,
        "schema": "lamb_kernel_olean_v1",
    });
    let checked = if args.check {
        let view =
            jobs::validate(&exp.lkir_bytes).map_err(|e| error(args, "malformed_ir", &e, sha))?;
        let mut worker = Worker::new(args.jobs);
        let start = Instant::now();
        let oc = worker.check(&view, args);
        let ns = start.elapsed().as_nanos();
        let out_sha = (!args.no_hash).then_some(sha.as_str());
        if let Some(cert_path) = args.emit_cert_v2 {
            if oc.accepted {
                let (cert_text, _) = cert::emit_cert_v2(&view, out_sha, args.compat.is_lean4());
                write(args, "--emit-cert-v2", cert_path, cert_text.as_bytes(), sha)?;
            }
        }
        if let Some(cert_path) = args.emit_cert_v3 {
            if oc.accepted {
                let (cert_text, _) = cert::emit_cert_v3(&view, out_sha, args.compat.is_lean4());
                write(args, "--emit-cert-v3", cert_path, cert_text.as_bytes(), sha)?;
            }
        }
        out["check"] = report::check(&view, &oc, &worker.ids, out_sha);
        if args.no_hash {
            out["ir_sha256"] = serde_json::Value::Null;
        }
        Some((oc, ns))
    } else {
        None
    };
    if args.compat.is_lean4() {
        out["compat"] = json!("lean4");
    }
    if let Some(path) = args.perf {
        let mut perf = report::olean_perf(
            checked.as_ref().map(|(oc, ns)| (oc, *ns)),
            export_ns,
            module,
            sha,
        );
        if args.compat.is_lean4() {
            perf["compat"] = json!("lean4");
        }
        write(args, "--perf-out", path, line(&perf).as_bytes(), sha)?;
    }
    print!("{}", line(&out));
    Ok(checked.map_or(0, |(oc, _)| report::exit(&oc)))
}

fn run_internal_selftest() -> Result<u32, String> {
    let mut passed = 0u32;

    // 1. Strict JSON -> .lkir packing and IrView validation
    let green_json = r#"{"schema":"lamb_lean_ir_v1","names":[{"k":"anon"},{"k":"str","p":0,"s":"P"}],"levels":[{"k":"zero"}],"exprs":[{"k":"sort","l":0}],"decls":[{"k":"axiom","name":1,"lparams":[],"ty":0,"unsafe":false}]}"#;
    let bin = json_bytes_to_lkir_bin(green_json.as_bytes())?;
    let hdr = IrView::parse_header(&bin).map_err(|e| e.to_string())?;
    let mut scratch = vec![0u32; hdr.n_exprs as usize];
    let view = IrView::validate(&bin, &mut scratch).map_err(|e| e.to_string())?;
    if format_ir_name(&view, 1) != "P" {
        return Err("format_ir_name mismatch".into());
    }
    passed += 1;

    // 2. Malformed JSON rejection suite (floats, -0, duplicate keys, volatile keys, non-ASCII, bad schema, extra keys)
    let bad_jsons: &[&[u8]] = &[
        b"{\"schema\":\"lamb_lean_ir_v1\",\"names\":[{\"k\":\"anon\"}],\"levels\":[{\"k\":\"zero\"}],\"exprs\":[],\"decls\":[],\"extra\":1}",
        b"{\"schema\":\"wrong\",\"names\":[{\"k\":\"anon\"}],\"levels\":[{\"k\":\"zero\"}],\"exprs\":[],\"decls\":[]}",
        b"{\"schema\":\"lamb_lean_ir_v1\",\"names\":[{\"k\":\"anon\"}],\"levels\":[{\"k\":\"zero\"}],\"exprs\":[{\"k\":\"bvar\",\"i\":1.5}],\"decls\":[]}",
        b"{\"schema\":\"lamb_lean_ir_v1\",\"names\":[{\"k\":\"anon\"}],\"levels\":[{\"k\":\"zero\"}],\"exprs\":[{\"k\":\"bvar\",\"i\":-0}],\"decls\":[]}",
        b"{\"schema\":\"lamb_lean_ir_v1\",\"names\":[{\"k\":\"anon\"}],\"names\":[{\"k\":\"anon\"}],\"levels\":[{\"k\":\"zero\"}],\"exprs\":[],\"decls\":[]}",
        b"{\"schema\":\"lamb_lean_ir_v1\",\"timestamp\":1,\"names\":[{\"k\":\"anon\"}],\"levels\":[{\"k\":\"zero\"}],\"exprs\":[],\"decls\":[]}",
        "{\"schema\":\"lamb_lean_ir_v1\",\"names\":[{\"k\":\"anon\"},{\"k\":\"str\",\"p\":0,\"s\":\"\u{03b1}\"}],\"levels\":[{\"k\":\"zero\"}],\"exprs\":[],\"decls\":[]}".as_bytes(),
    ];
    for (idx, raw) in bad_jsons.iter().enumerate() {
        if json_bytes_to_lkir_bin(raw).is_ok() {
            return Err(format!("malformed json #{} was mistakenly accepted", idx));
        }
    }
    passed += 1;

    // 3. Invalid memo_pow2 and truncated binary rejection through lamb_kernel_core
    let mut arena = vec![0u32; 64];
    let mut ax = vec![0u32; 4];
    let oc_bad_memo = check_lkir_in_arena(
        &bin,
        &mut arena,
        CheckConfig {
            memo_pow2: MAX_MEMO_POW2 + 1,
        },
        &mut ax,
    );
    if oc_bad_memo.error_kind != Some(lamb_kernel_core::ErrorKind::InvalidMemoPow2) {
        return Err("expected InvalidMemoPow2".into());
    }
    let oc_trunc = check_lkir_in_arena(&bin[..16], &mut arena, CheckConfig::default(), &mut ax);
    if oc_trunc.error_kind != Some(lamb_kernel_core::ErrorKind::MalformedIr) {
        return Err("expected MalformedIr on truncated .lkir".into());
    }
    passed += 1;

    // 4. Adapter header validation rejects truncated/corrupt .olean bytes
    if lamb_olean_adapter::validate_olean_bytes(b"not_an_olean").is_ok() {
        return Err("adapter accepted corrupt .olean header".into());
    }
    passed += 1;

    Ok(passed)
}

fn run() -> u8 {
    let argv: Vec<_> = env::args().skip(1).collect();
    let Some((command, params)) = argv.split_first() else {
        eprintln!("usage: lamb-kernel <check|batch|olean|selftest> [args...]");
        return 2;
    };
    let mut args = Args::default();
    let cmd = command.as_str();
    match cmd {
        "--version" | "-V" => {
            println!("lamb-kernel-v2 {}", env!("CARGO_PKG_VERSION"));
            return 0;
        }
        "--help" | "-h" | "help" => {
            println!("lamb-kernel-v2 {}\n\n  lamb-kernel-v2 check FILE [--format auto|bin|json] [--jobs 1|4|8|12|16|auto] [--no-hash] [--hash tree|linear] [--cache-dir PATH] [--decl-cache-dir PATH] [--emit-cert PATH] [--emit-cert-v2 PATH] [--emit-cert-v3 PATH] [--compat v1|lean4]\n  lamb-kernel-v2 batch FILE... [--jobs 1|4|8|12|16|auto] [--no-hash] [--hash tree|linear] [--dedup] [--cache-dir PATH] [--decl-cache-dir PATH] [--compat v1|lean4] [--warmup N] [--repeat N]\n  lamb-kernel-v2 olean --module NAME [--search-path DIRS] [--check] [--no-hash] [--emit-cert-v2 PATH] [--emit-cert-v3 PATH] [--jobs 1|4|8|12|16|auto] [--compat v1|lean4]\n  lamb-kernel-v2 serve (--socket PATH | --stdio) [--preload-module NAME]... [--sysroot DIR] [--search-path DIRS] [--decl-cache-dir PATH] [--hash tree|linear] [--compat v1|lean4] [--jobs N]\n  lamb-kernel-v2 selftest\n\nChecks take --arena-words N, --memo-pow2 K and --perf-out PATH. --no-hash skips ir_sha256 (emits null). The default is --jobs 1.", env!("CARGO_PKG_VERSION"));
            return 0;
        }
        "selftest" => {
            let result = run_internal_selftest();
            let v = match &result {
                Ok(n) => {
                    json!({"checks_passed":n,"kernel":KERNEL,"ok":true,"schema":"lamb_kernel_selftest_v1"})
                }
                Err(e) => {
                    json!({"error":e,"kernel":KERNEL,"ok":false,"schema":"lamb_kernel_selftest_v1"})
                }
            };
            print!("{}", line(&v));
            return u8::from(result.is_err());
        }
        "check" | "batch" | "olean" | "serve" => {}
        other => {
            return error(
                &args,
                "cli_error",
                &format!("unknown subcommand '{other}'"),
                "",
            )
        }
    }
    if let Err((kind, detail)) = args.parse(cmd, params) {
        return error(&args, kind, &detail, "");
    }
    args.jobs = jobs::available(args.jobs, args.budget);
    match cmd {
        "check" => check(&args),
        "batch" => batch(&args),
        "serve" => {
            let res = if args.stdio {
                serve::run_stdio(&args)
            } else {
                #[cfg(unix)]
                {
                    serve::run_socket(Path::new(args.socket.unwrap()), &args)
                }
                #[cfg(not(unix))]
                {
                    Err("--socket is only supported on Unix platforms".into())
                }
            };
            res.map_err(|e| error(&args, "io_error", &e, ""))
        }
        _ => olean(&args),
    }
    .unwrap_or_else(|code| code)
}

fn main() -> ExitCode {
    ExitCode::from(run())
}
