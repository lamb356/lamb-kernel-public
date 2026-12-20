//! Preserve the canonical v1 JSON, including ASCII escaping and key order.
//! Timing is emitted only in a separate performance report.
use crate::{
    jobs::{CachedRecord, Input, Measurement},
    json::write_json_string,
    Args,
};
use lamb_kernel_core::{
    ir::{DeclRef, IrView, NameRef},
    CheckOutcome, ErrorKind,
};
use lamb_kernel_fast::DedupStats;
use serde_json::{json, Value};
use std::{collections::BTreeSet, fmt::Write};

pub const KERNEL: &str = "lamb-kernel";

pub fn line(value: &Value) -> String {
    fn append(out: &mut String, v: &Value) {
        match v {
            Value::String(s) => write_json_string(out, s),
            Value::Array(items) => {
                out.push('[');
                for (i, item) in items.iter().enumerate() {
                    if i != 0 {
                        out.push(',');
                    }
                    append(out, item);
                }
                out.push(']');
            }
            Value::Object(map) => {
                out.push('{');
                for (i, (key, item)) in map.iter().enumerate() {
                    if i != 0 {
                        out.push(',');
                    }
                    write_json_string(out, key);
                    out.push(':');
                    append(out, item);
                }
                out.push('}');
            }
            _ => write!(out, "{v}").unwrap(),
        }
    }
    let mut out = String::new();
    append(&mut out, value);
    out.push('\n');
    out
}

pub fn exit(oc: &CheckOutcome) -> u8 {
    if oc.accepted {
        0
    } else if oc.error_kind.is_some_and(ErrorKind::is_input_or_oom) {
        2
    } else {
        1
    }
}

pub fn format_ir_name(view: &IrView<'_>, mut name_idx: u32) -> String {
    let mut segs: Vec<String> = Vec::new();
    while name_idx != 0 {
        match view.name(name_idx) {
            Some(NameRef::Anon) | None => break,
            Some(NameRef::Str { parent, seg }) => {
                segs.push(seg.to_string());
                name_idx = parent;
            }
            Some(NameRef::Num { parent, num }) => {
                segs.push(num.to_string());
                name_idx = parent;
            }
        }
    }
    segs.reverse();
    segs.join(".")
}

fn decl_primary_name(view: &IrView<'_>, decl_idx: u32) -> Option<String> {
    match view.decl(decl_idx)? {
        DeclRef::Axiom { name, .. }
        | DeclRef::Def { name, .. }
        | DeclRef::Thm { name, .. }
        | DeclRef::Opaque { name, .. } => Some(format_ir_name(view, name)),
        DeclRef::Quot => Some(String::from("Quot")),
        DeclRef::Induct {
            ind_type_start,
            ind_type_len,
            ..
        } => {
            if ind_type_len > 0 {
                let it = view.ind_type(ind_type_start)?;
                Some(format_ir_name(view, it.name))
            } else {
                None
            }
        }
        DeclRef::MutualDef {
            mut_def_start,
            mut_def_len,
        } => {
            if mut_def_len > 0 {
                let md = view.mut_def(mut_def_start)?;
                Some(format_ir_name(view, md.name))
            } else {
                None
            }
        }
    }
}

pub(super) fn fields(oc: &CheckOutcome, sha: Option<&str>) -> Value {
    let kind = oc.error_kind.map(ErrorKind::as_str);
    json!({
        "accepted": oc.accepted,
        "arena_words_budget": oc.arena_words_budget,
        "arena_words_peak": oc.arena_words_peak,
        "decls_checked": oc.decls_checked,
        "error_detail": oc.ir_error.map(|e| e.to_string()).or_else(|| kind.map(String::from)),
        "error_kind": kind,
        "exprs_visited": oc.exprs_visited,
        "first_error_decl": null,
        "has_sorry_ax": oc.has_sorry_ax,
        "ir_sha256": sha,
        "kernel": KERNEL,
        "memo_evictions": oc.memo_evictions,
        "memo_hits": oc.memo_hits,
        "memo_misses": oc.memo_misses,
        "memo_pow2": oc.memo_pow2,
        "schema": "lkc_kernel_check_v1",
        "used_axioms": [],
    })
}

pub fn error(args: &Args<'_>, kind: &str, detail: &str, sha: &str) -> u8 {
    let oc = CheckOutcome::error(
        ErrorKind::Other,
        None,
        args.budget,
        0,
        args.config.memo_pow2,
    );
    let mut value = fields(&oc, Some(sha));
    value["error_kind"] = json!(kind);
    value["error_detail"] = json!(detail);
    print!("{}", line(&value));
    2
}

pub fn check(view: &IrView<'_>, oc: &CheckOutcome, ids: &[u32], sha: Option<&str>) -> Value {
    let first = oc
        .first_error_name_idx
        .filter(|&n| n != 0)
        .map(|n| format_ir_name(view, n))
        .or_else(|| {
            oc.first_error_decl_idx
                .and_then(|d| decl_primary_name(view, d))
        });
    let axioms: BTreeSet<_> = ids
        .iter()
        .take(oc.used_axioms_count as usize)
        .filter(|&&n| n != 0)
        .map(|&n| format_ir_name(view, n))
        .collect();
    let mut v = fields(oc, sha);
    v["first_error_decl"] = json!(first);
    v["used_axioms"] = json!(axioms);
    v
}

pub fn cached_check(rec: &CachedRecord, sha: Option<&str>, compat_lean4: bool) -> Value {
    let oc = rec.to_outcome();
    let mut v = fields(&oc, sha);
    v["error_detail"] = json!(rec.error_detail);
    v["error_kind"] = json!(rec.error_kind);
    v["first_error_decl"] = json!(rec.first_error_decl);
    v["used_axioms"] = json!(rec.used_axioms);
    if compat_lean4 {
        v["compat"] = json!("lean4");
    }
    v
}

fn stats<'a>(items: impl Iterator<Item = &'a CheckOutcome> + Clone, ns: u128) -> Value {
    macro_rules! sum {
        ($field:ident) => {
            items.clone().map(|oc| u64::from(oc.$field)).sum::<u64>()
        };
    }
    let decls = sum!(decls_checked);
    let exprs = sum!(exprs_visited);
    json!({
        "arena_words_peak": items.clone().map(|oc| oc.arena_words_peak).max().unwrap_or_default(),
        "decls_checked": decls,
        "exprs_visited": exprs,
        "infer_evictions": sum!(infer_evictions), "infer_hits": sum!(infer_hits), "infer_misses": sum!(infer_misses),
        "memo_evictions": sum!(memo_evictions), "memo_hits": sum!(memo_hits), "memo_misses": sum!(memo_misses),
        "ns_per_expr": ns / u128::from(exprs.max(1)),
        "us_per_decl": ns / 1000 / u128::from(decls.max(1)),
        "whnf_evictions": sum!(whnf_evictions), "whnf_hits": sum!(whnf_hits), "whnf_misses": sum!(whnf_misses),
    })
}

fn file_perf(oc: &CheckOutcome, ns: u128, sha: Option<&str>) -> Value {
    let mut v = stats(std::iter::once(oc), ns);
    v["ir_sha256"] = json!(sha);
    v
}

pub fn check_perf(oc: &CheckOutcome, ns: u128, sha: Option<&str>) -> Value {
    let mut v = file_perf(oc, ns, sha);
    v["elapsed_ns"] = json!(ns);
    v["kernel"] = json!(KERNEL);
    v["schema"] = json!("lkc_kernel_perf_v1");
    v
}

pub fn olean_perf(
    checked: Option<(&CheckOutcome, u128)>,
    ns: u128,
    module: &str,
    sha: &str,
) -> Value {
    let mut v = match checked {
        Some((oc, elapsed)) => file_perf(oc, elapsed, Some(sha)),
        None => json!({ "ir_sha256": sha }),
    };
    v["kernel"] = json!(KERNEL);
    v["kernel_check_ns"] = json!(checked.map(|(_, elapsed)| elapsed));
    v["mmap_export_ns"] = json!(ns);
    v["module"] = json!(module);
    v["schema"] = json!("lamb_kernel_olean_perf_v1");
    v
}

#[cfg(test)]
pub fn batch_perf(
    args: &Args<'_>,
    inputs: &[Input<'_>],
    results: &[Measurement],
    elapsed: u128,
) -> Value {
    batch_perf_with_dedup(args, inputs, results, elapsed, None)
}

pub fn batch_perf_with_dedup(
    args: &Args<'_>,
    inputs: &[Input<'_>],
    results: &[Measurement],
    elapsed: u128,
    dedup_stats: Option<DedupStats>,
) -> Value {
    let avg = elapsed / u128::from(args.repeat);
    let mut v = stats(results.iter().map(|m| &m.outcome), avg);
    v["avg_pass_elapsed_ns"] = json!(avg);
    v["elapsed_ns"] = json!(elapsed);
    v["files"] = inputs
        .iter()
        .zip(results)
        .map(|(input, m)| {
            let sha = (!args.no_hash).then_some(input.sha.as_str());
            let mut f = file_perf(&m.outcome, m.ns, sha);
            f["elapsed_ns"] = json!(m.ns);
            f["path"] = json!(input.path);
            f
        })
        .collect();
    v["kernel"] = json!(KERNEL);
    v["repeat"] = json!(args.repeat);
    v["schema"] = json!("lamb_kernel_batch_perf_v1");
    v["warmup"] = json!(args.warmup);
    if args.compat.is_lean4() {
        v["compat"] = json!("lean4");
    }
    if let Some(ds) = dedup_stats {
        v["dedup_decls_checked"] = json!(ds.decls_checked);
        v["dedup_decls_reused"] = json!(ds.decls_reused);
        v["dedup_exprs_skipped"] = json!(ds.exprs_skipped);
    }
    v
}

pub fn batch_summary(
    args: &Args<'_>,
    paths: &[&str],
    shas: &[String],
    results: &[Measurement],
) -> (Value, u8) {
    let code = results
        .iter()
        .map(|m| exit(&m.outcome))
        .max()
        .unwrap_or_default();
    let files: Vec<_> = paths
        .iter()
        .zip(shas)
        .zip(results)
        .map(|((&path, sha), m)| {
            let oc = &m.outcome;
            json!({
                "accepted": oc.accepted,
                "arena_words_peak": oc.arena_words_peak,
                "decls_checked": oc.decls_checked,
                "error_kind": oc.error_kind.map(ErrorKind::as_str),
                "exprs_visited": oc.exprs_visited,
                "has_sorry_ax": oc.has_sorry_ax,
                "ir_sha256": (!args.no_hash).then_some(sha.as_str()),
                "path": path,
                "used_axioms_count": oc.used_axioms_count,
            })
        })
        .collect();
    let mut v = json!({
        "accepted": code == 0,
        "arena_words_budget": args.budget,
        "arena_words_peak": results.iter().map(|m| m.outcome.arena_words_peak).max().unwrap_or_default(),
        "decls_checked": results.iter().map(|m| u64::from(m.outcome.decls_checked)).sum::<u64>(),
        "exprs_visited": results.iter().map(|m| m.outcome.exprs_visited).sum::<u64>(),
        "files": files,
        "files_count": files.len(),
        "kernel": KERNEL,
        "memo_pow2": args.config.memo_pow2,
        "repeat": args.repeat,
        "schema": "lamb_kernel_batch_v1",
        "warmup": args.warmup,
    });
    if args.compat.is_lean4() {
        v["compat"] = json!("lean4");
    }
    (v, code)
}

pub fn batch(args: &Args<'_>, inputs: &[Input<'_>], results: &[Measurement]) -> u8 {
    let paths: Vec<_> = inputs.iter().map(|i| i.path).collect();
    let shas: Vec<_> = inputs.iter().map(|i| i.sha.clone()).collect();
    let (v, code) = batch_summary(args, &paths, &shas, results);
    print!("{}", line(&v));
    code
}
