//! Whole checks preserve the v1 CLI schema. A delta has its own schema and
//! explicit base, changed-declaration and transmitted-set identities.
use crate::protocol::{object, Json, Object};
use lamb_kernel_core::CheckOutcome;
use lamb_olean_fast::{DeltaCheck, ModuleCheck};

fn strings(xs: &[String]) -> Json {
    Json::Array(xs.iter().cloned().map(Json::from).collect())
}

fn strings_owned(xs: Vec<String>) -> Json {
    Json::Array(xs.into_iter().map(Json::from).collect())
}

fn counters(c: &CheckOutcome, axioms: &[String]) -> Object {
    object([
        ("accepted", c.accepted.into()),
        ("arena_words_budget", u64::from(c.arena_words_budget).into()),
        ("arena_words_peak", u64::from(c.arena_words_peak).into()),
        ("decls_checked", u64::from(c.decls_checked).into()),
        (
            "error_kind",
            c.error_kind.map_or(Json::Null, |e| e.as_str().into()),
        ),
        (
            "error_detail",
            c.ir_error
                .map(|e| e.to_string())
                .or_else(|| c.error_kind.map(|e| e.as_str().to_string()))
                .map_or(Json::Null, Json::from),
        ),
        ("exprs_visited", c.exprs_visited.into()),
        ("has_sorry_ax", c.has_sorry_ax.into()),
        ("kernel", "lamb-kernel".into()),
        ("memo_evictions", c.memo_evictions.into()),
        ("memo_hits", c.memo_hits.into()),
        ("memo_misses", c.memo_misses.into()),
        ("memo_pow2", u64::from(c.memo_pow2).into()),
        ("used_axioms", strings(axioms)),
    ])
}

pub fn whole(module: &str, r: ModuleCheck) -> Object {
    let mut check = counters(&r.outcome, &r.used_axioms);
    check.insert(
        "first_error_decl".into(),
        r.first_error_decl.map_or(Json::Null, Json::from),
    );
    check.insert("ir_sha256".into(), r.ir_sha256.clone().into());
    check.insert("schema".into(), "lkc_kernel_check_v1".into());
    object([
        ("check", Json::Object(check)),
        ("decls_exported", (r.decls_exported as u64).into()),
        ("ir_sha256", r.ir_sha256.into()),
        ("lean_version", r.lean_version.into()),
        ("lkir_bytes", (r.lkir_bytes as u64).into()),
        ("mode", "slice".into()),
        ("module", module.into()),
        ("modules_loaded", (r.modules_loaded as u64).into()),
        ("schema", "lamb_kernel_olean_v1".into()),
    ])
}

pub fn delta(
    module: &str,
    version: &str,
    base_ir_sha256: &str,
    used_axioms: &[String],
    r: DeltaCheck,
) -> Object {
    let mut check = counters(&r.outcome, used_axioms);
    check.insert("first_error_decl".into(), Json::Null);
    check.insert("schema".into(), "lamb_kernel_delta_check_v2".into());
    object([
        ("check", Json::Object(check)),
        ("module", module.into()),
        ("lean_version", version.into()),
        ("mode", "delta".into()),
        ("schema", "lamb_kernel_delta_v2".into()),
        ("base_ir_sha256", base_ir_sha256.into()),
        ("changed", r.changed.into()),
        ("changed_ir_sha256", r.changed_ir_sha256.into()),
        ("delta_ir_sha256", r.delta_ir_sha256.into()),
        ("delta_bytes", (r.delta_bytes as u64).into()),
        ("new_imports", strings_owned(r.new_imports)),
        ("rechecked", strings_owned(r.rechecked)),
        ("reused_decls", (r.reused_decls as u64).into()),
        ("kernel_check_ns", (r.kernel_check_ns as u64).into()),
    ])
}
