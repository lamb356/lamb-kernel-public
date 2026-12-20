#![forbid(unsafe_code)]

//! Thin safe-Rust CLI (`lamb-kernel`) wrapping `lamb-kernel-core` (`#![no_std]`)
//! and `lamb-olean-adapter` (zero-copy `mmap` `.olean` adapter).
//!
//! Implements the `lkc_kernel_check_v1` JSON CLI contract
//! plus `batch`, `olean`, and `selftest` subcommands.

mod boundary;
mod jobs;
mod json;
mod prelude;

use boundary::check_lkir_in_arena;

use std::collections::BTreeSet;
use std::env;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Instant;

use lamb_kernel_core::ir::{sha256, sha256_hex, DeclRef, IrView, NameRef, IR_MAGIC};
use lamb_kernel_core::{
    CheckConfig, CheckOutcome, DEFAULT_ARENA_WORDS, DEFAULT_MEMO_POW2, MAX_MEMO_POW2,
};
use lamb_olean_adapter::{export_module, ExportMode};

use crate::json::{json_bytes_to_lkir_bin, write_json_string};

const KERNEL_NAME: &str = "lamb-kernel";

#[derive(Clone, Copy, PartialEq, Eq)]
enum Format {
    Auto,
    Bin,
    Json,
}

fn sha256_hex_str(bytes: &[u8]) -> String {
    let d = sha256(bytes);
    let h = sha256_hex(&d);
    String::from_utf8(h.to_vec()).unwrap_or_default()
}

fn read_regular_file(path: &Path) -> Result<Vec<u8>, String> {
    let meta = fs::symlink_metadata(path)
        .map_err(|e| format!("failed to stat '{}': {}", path.display(), e))?;
    if meta.file_type().is_symlink() || !meta.is_file() {
        return Err(format!(
            "file is symlink or not regular: '{}'",
            path.display()
        ));
    }
    fs::read(path).map_err(|e| format!("failed to read '{}': {}", path.display(), e))
}

fn detect_format(path: &Path, raw: &[u8], fmt: Format) -> Format {
    match fmt {
        Format::Bin => Format::Bin,
        Format::Json => Format::Json,
        Format::Auto => {
            if raw.starts_with(&IR_MAGIC)
                || path.extension().and_then(|s| s.to_str()) == Some("lkir")
            {
                Format::Bin
            } else {
                Format::Json
            }
        }
    }
}

fn load_to_lkir_bin(path: &Path, fmt: Format) -> Result<Vec<u8>, String> {
    let raw = read_regular_file(path)?;
    match detect_format(path, &raw, fmt) {
        Format::Bin => {
            let hdr = IrView::parse_header(&raw).map_err(|e| e.to_string())?;
            // The kernel reports truncation or trailing bytes before using
            // scratch. A partial export needs no expression-sized allocation.
            let words = if hdr.total_bytes().map_err(|e| e.to_string())? == raw.len() {
                hdr.n_exprs as usize
            } else {
                0
            };
            let mut scratch = vec![0u32; words];
            let _ = IrView::validate(&raw, &mut scratch).map_err(|e| e.to_string())?;
            Ok(raw)
        }
        Format::Json | Format::Auto => json_bytes_to_lkir_bin(&raw),
    }
}

fn format_ir_name(view: &IrView<'_>, mut name_idx: u32) -> String {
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

fn reconstruct_outcome_strings(
    bin: &[u8],
    outcome: &CheckOutcome,
    axiom_ids: &[u32],
) -> (Option<String>, Vec<String>, Option<String>) {
    let error_detail = if let Some(ir_err) = outcome.ir_error {
        Some(ir_err.to_string())
    } else {
        outcome.error_kind.map(|k| k.as_str().to_string())
    };

    let Ok(hdr) = IrView::parse_header(bin) else {
        return (None, Vec::new(), error_detail);
    };
    let mut scratch = vec![0u32; hdr.n_exprs as usize];
    let Ok(view) = IrView::validate(bin, &mut scratch) else {
        return (None, Vec::new(), error_detail);
    };

    let first_error_decl = if let Some(nidx) = outcome.first_error_name_idx {
        if nidx != 0 {
            Some(format_ir_name(&view, nidx))
        } else {
            outcome
                .first_error_decl_idx
                .and_then(|di| decl_primary_name(&view, di))
        }
    } else {
        outcome
            .first_error_decl_idx
            .and_then(|di| decl_primary_name(&view, di))
    };

    let count = (outcome.used_axioms_count as usize).min(axiom_ids.len());
    let mut set: BTreeSet<String> = BTreeSet::new();
    for &ni in &axiom_ids[..count] {
        if ni != 0 {
            set.insert(format_ir_name(&view, ni));
        }
    }
    let used_axioms: Vec<String> = set.into_iter().collect();
    (first_error_decl, used_axioms, error_detail)
}

fn format_opt_str(out: &mut String, opt: &Option<String>) {
    match opt {
        None => out.push_str("null"),
        Some(s) => write_json_string(out, s),
    }
}

struct CheckJsonFields {
    accepted: bool,
    arena_words_budget: u32,
    arena_words_peak: u32,
    decls_checked: u32,
    error_detail: Option<String>,
    error_kind: Option<String>,
    exprs_visited: u64,
    first_error_decl: Option<String>,
    has_sorry_ax: bool,
    ir_sha256: String,
    memo_evictions: u64,
    memo_hits: u64,
    memo_misses: u64,
    memo_pow2: u32,
    used_axioms: Vec<String>,
}

fn format_check_json(f: &CheckJsonFields) -> String {
    let mut out = String::new();
    out.push_str("{\"accepted\":");
    out.push_str(if f.accepted { "true" } else { "false" });
    let _ = write!(
        out,
        ",\"arena_words_budget\":{},\"arena_words_peak\":{},\"decls_checked\":{},\"error_detail\":",
        f.arena_words_budget, f.arena_words_peak, f.decls_checked
    );
    format_opt_str(&mut out, &f.error_detail);
    out.push_str(",\"error_kind\":");
    format_opt_str(&mut out, &f.error_kind);
    let _ = write!(
        out,
        ",\"exprs_visited\":{},\"first_error_decl\":",
        f.exprs_visited
    );
    format_opt_str(&mut out, &f.first_error_decl);
    out.push_str(",\"has_sorry_ax\":");
    out.push_str(if f.has_sorry_ax { "true" } else { "false" });
    out.push_str(",\"ir_sha256\":");
    write_json_string(&mut out, &f.ir_sha256);
    let _ = write!(
        out,
        ",\"kernel\":\"{}\",\"memo_evictions\":{},\"memo_hits\":{},\"memo_misses\":{},\"memo_pow2\":{},\"schema\":\"lkc_kernel_check_v1\",\"used_axioms\":[",
        KERNEL_NAME, f.memo_evictions, f.memo_hits, f.memo_misses, f.memo_pow2
    );
    for (i, ax) in f.used_axioms.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        write_json_string(&mut out, ax);
    }
    out.push_str("]}");
    out
}

fn format_perf_json(outcome: &CheckOutcome, elapsed_ns: u128, ir_sha256: &str) -> String {
    let decls = (outcome.decls_checked as u128).max(1);
    let exprs = (outcome.exprs_visited as u128).max(1);
    let us_per_decl = (elapsed_ns / 1000) / decls;
    let ns_per_expr = elapsed_ns / exprs;
    let mut out = String::new();
    let _ = write!(
        out,
        "{{\"arena_words_peak\":{},\"decls_checked\":{},\"elapsed_ns\":{},\"exprs_visited\":{},\"infer_evictions\":{},\"infer_hits\":{},\"infer_misses\":{},\"ir_sha256\":",
        outcome.arena_words_peak,
        outcome.decls_checked,
        elapsed_ns,
        outcome.exprs_visited,
        outcome.infer_evictions,
        outcome.infer_hits,
        outcome.infer_misses
    );
    write_json_string(&mut out, ir_sha256);
    let _ = writeln!(
        out,
        ",\"kernel\":\"{}\",\"memo_evictions\":{},\"memo_hits\":{},\"memo_misses\":{},\"ns_per_expr\":{},\"schema\":\"lkc_kernel_perf_v1\",\"us_per_decl\":{},\"whnf_evictions\":{},\"whnf_hits\":{},\"whnf_misses\":{}}}",
        KERNEL_NAME,
        outcome.memo_evictions,
        outcome.memo_hits,
        outcome.memo_misses,
        ns_per_expr,
        us_per_decl,
        outcome.whnf_evictions,
        outcome.whnf_hits,
        outcome.whnf_misses
    );
    out
}

fn emit_cli_or_ir_error(
    kind: &str,
    detail: &str,
    arena_words: u32,
    memo_pow2: u32,
    ir_sha256: &str,
) -> u8 {
    let fields = CheckJsonFields {
        accepted: false,
        arena_words_budget: arena_words,
        arena_words_peak: 0,
        decls_checked: 0,
        error_detail: Some(detail.to_string()),
        error_kind: Some(kind.to_string()),
        exprs_visited: 0,
        first_error_decl: None,
        has_sorry_ax: false,
        ir_sha256: ir_sha256.to_string(),
        memo_evictions: 0,
        memo_hits: 0,
        memo_misses: 0,
        memo_pow2,
        used_axioms: Vec::new(),
    };
    println!("{}", format_check_json(&fields));
    2
}

fn exit_code_for_outcome(outcome: &CheckOutcome) -> u8 {
    if outcome.accepted {
        0
    } else if outcome
        .error_kind
        .map(|k| k.is_input_or_oom())
        .unwrap_or(false)
    {
        2
    } else {
        1
    }
}

fn build_check_fields(
    bin: &[u8],
    ir_sha256: &str,
    outcome: &CheckOutcome,
    axiom_ids: &[u32],
) -> CheckJsonFields {
    let (first_error_decl, used_axioms, error_detail) =
        reconstruct_outcome_strings(bin, outcome, axiom_ids);
    CheckJsonFields {
        accepted: outcome.accepted,
        arena_words_budget: outcome.arena_words_budget,
        arena_words_peak: outcome.arena_words_peak,
        decls_checked: outcome.decls_checked,
        error_detail,
        error_kind: outcome.error_kind.map(|k| k.as_str().to_string()),
        exprs_visited: outcome.exprs_visited,
        first_error_decl,
        has_sorry_ax: outcome.has_sorry_ax,
        ir_sha256: ir_sha256.to_string(),
        memo_evictions: outcome.memo_evictions,
        memo_hits: outcome.memo_hits,
        memo_misses: outcome.memo_misses,
        memo_pow2: outcome.memo_pow2,
        used_axioms,
    }
}

fn cmd_check(args: &[String]) -> u8 {
    let mut path: Option<String> = None;
    let mut fmt = Format::Auto;
    let mut arena_words: u32 = DEFAULT_ARENA_WORDS;
    let mut memo_pow2: u32 = DEFAULT_MEMO_POW2;
    let mut perf_out: Option<String> = None;
    let mut jobs = 1;

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--jobs" => {
                jobs = match jobs::parse(args.get(i + 1)) {
                    Ok(j) => j,
                    Err(e) => {
                        return emit_cli_or_ir_error("cli_error", &e, arena_words, memo_pow2, "")
                    }
                };
                i += 2;
            }
            "--format" => {
                if i + 1 >= args.len() {
                    return emit_cli_or_ir_error(
                        "cli_error",
                        "missing value for --format",
                        arena_words,
                        memo_pow2,
                        "",
                    );
                }
                fmt = match args[i + 1].as_str() {
                    "auto" => Format::Auto,
                    "bin" => Format::Bin,
                    "json" => Format::Json,
                    other => {
                        return emit_cli_or_ir_error(
                            "cli_error",
                            &format!("invalid --format '{}', expected auto|bin|json", other),
                            arena_words,
                            memo_pow2,
                            "",
                        );
                    }
                };
                i += 2;
            }
            "--arena-words" => {
                if i + 1 >= args.len() {
                    return emit_cli_or_ir_error(
                        "cli_error",
                        "missing value for --arena-words",
                        arena_words,
                        memo_pow2,
                        "",
                    );
                }
                match args[i + 1].parse::<u32>() {
                    Ok(n) if n > 0 => arena_words = n,
                    _ => {
                        return emit_cli_or_ir_error(
                            "cli_error",
                            &format!("invalid --arena-words '{}'", args[i + 1]),
                            arena_words,
                            memo_pow2,
                            "",
                        );
                    }
                }
                i += 2;
            }
            "--memo-pow2" => {
                if i + 1 >= args.len() {
                    return emit_cli_or_ir_error(
                        "cli_error",
                        "missing value for --memo-pow2",
                        arena_words,
                        memo_pow2,
                        "",
                    );
                }
                match args[i + 1].parse::<u32>() {
                    Ok(k) if k <= MAX_MEMO_POW2 => memo_pow2 = k,
                    _ => {
                        return emit_cli_or_ir_error(
                            "invalid_memo_pow2",
                            &format!(
                                "invalid --memo-pow2 '{}', expected 0..={}",
                                args[i + 1],
                                MAX_MEMO_POW2
                            ),
                            arena_words,
                            memo_pow2,
                            "",
                        );
                    }
                }
                i += 2;
            }
            "--preset" => {
                if i + 1 >= args.len() {
                    return emit_cli_or_ir_error(
                        "cli_error",
                        "missing value for --preset",
                        arena_words,
                        memo_pow2,
                        "",
                    );
                }
                match args[i + 1].as_str() {
                    "sound_strict" | "default" => {}
                    other => {
                        return emit_cli_or_ir_error(
                            "cli_error",
                            &format!(
                                "unsupported --preset '{}' (lamb-kernel supports sound_strict only)",
                                other
                            ),
                            arena_words,
                            memo_pow2,
                            "",
                        );
                    }
                }
                i += 2;
            }
            "--knob" => {
                if i + 1 >= args.len() {
                    return emit_cli_or_ir_error(
                        "cli_error",
                        "missing value for --knob",
                        arena_words,
                        memo_pow2,
                        "",
                    );
                }
                let kv = &args[i + 1];
                let Some((k, v)) = kv.split_once('=') else {
                    return emit_cli_or_ir_error(
                        "cli_error",
                        &format!("invalid --knob '{}', expected KEY=VAL", kv),
                        arena_words,
                        memo_pow2,
                        "",
                    );
                };
                match (k, v) {
                    ("memo_pow2", val) => match val.parse::<u32>() {
                        Ok(p) if p <= MAX_MEMO_POW2 => memo_pow2 = p,
                        _ => {
                            return emit_cli_or_ir_error(
                                "invalid_memo_pow2",
                                &format!("invalid memo_pow2 knob '{}'", val),
                                arena_words,
                                memo_pow2,
                                "",
                            );
                        }
                    },
                    (_, "false") | (_, "0") => {}
                    _ => {
                        return emit_cli_or_ir_error(
                            "cli_error",
                            &format!("unsupported soundness knob '{}'", kv),
                            arena_words,
                            memo_pow2,
                            "",
                        );
                    }
                }
                i += 2;
            }
            "--perf-out" => {
                if i + 1 >= args.len() {
                    return emit_cli_or_ir_error(
                        "cli_error",
                        "missing value for --perf-out",
                        arena_words,
                        memo_pow2,
                        "",
                    );
                }
                perf_out = Some(args[i + 1].clone());
                i += 2;
            }
            s if s.starts_with('-') => {
                return emit_cli_or_ir_error(
                    "cli_error",
                    &format!("unknown option '{}'", s),
                    arena_words,
                    memo_pow2,
                    "",
                );
            }
            s => {
                if path.is_some() {
                    return emit_cli_or_ir_error(
                        "cli_error",
                        "unexpected extra positional argument",
                        arena_words,
                        memo_pow2,
                        "",
                    );
                }
                path = Some(s.to_string());
                i += 1;
            }
        }
    }

    let Some(ir_path) = path else {
        return emit_cli_or_ir_error(
            "cli_error",
            "usage: lamb-kernel check <ir_path> [--format auto|bin|json] [--arena-words N] [--memo-pow2 K] [--preset NAME] [--knob K=V] [--perf-out PATH] [--jobs 1|4|8]",
            arena_words,
            memo_pow2,
            "",
        );
    };

    let bin = match load_to_lkir_bin(Path::new(&ir_path), fmt) {
        Ok(b) => b,
        Err(e) => return emit_cli_or_ir_error("malformed_ir", &e, arena_words, memo_pow2, ""),
    };
    let ir_sha = sha256_hex_str(&bin);
    let n_decls = IrView::parse_header(&bin)
        .map(|h| h.n_decls as usize)
        .unwrap_or(0)
        .max(1);

    let mut arena = vec![0u32; arena_words as usize];
    let mut axiom_ids = vec![0u32; n_decls];
    let config = CheckConfig { memo_pow2 };

    // Time prelude validation and checking, excluding I/O, JSON and hashing.
    let t0 = Instant::now();
    let outcome = jobs::check(&bin, &mut arena, config, &mut axiom_ids, jobs);
    let elapsed_ns = t0.elapsed().as_nanos();

    if let Some(pout) = perf_out {
        let perf_json = format_perf_json(&outcome, elapsed_ns, &ir_sha);
        if let Err(e) = fs::write(&pout, perf_json.as_bytes()) {
            return emit_cli_or_ir_error(
                "io_error",
                &format!("failed to write --perf-out '{}': {}", pout, e),
                arena_words,
                memo_pow2,
                &ir_sha,
            );
        }
    }

    let fields = build_check_fields(&bin, &ir_sha, &outcome, &axiom_ids);
    println!("{}", format_check_json(&fields));
    exit_code_for_outcome(&outcome)
}

struct LoadedBatchItem {
    path: String,
    bin: Vec<u8>,
    ir_sha256: String,
    n_decls: usize,
}

fn cmd_batch(args: &[String]) -> u8 {
    let mut paths: Vec<String> = Vec::new();
    let mut fmt = Format::Auto;
    let mut arena_words: u32 = DEFAULT_ARENA_WORDS;
    let mut memo_pow2: u32 = DEFAULT_MEMO_POW2;
    let mut repeat: u32 = 1;
    let mut warmup: u32 = 0;
    let mut out_perf: Option<String> = None;
    let mut jobs = 1;

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--jobs" => {
                jobs = match jobs::parse(args.get(i + 1)) {
                    Ok(j) => j,
                    Err(e) => {
                        return emit_cli_or_ir_error("cli_error", &e, arena_words, memo_pow2, "")
                    }
                };
                i += 2;
            }
            "--format" => {
                if i + 1 >= args.len() {
                    return emit_cli_or_ir_error(
                        "cli_error",
                        "missing value for --format",
                        arena_words,
                        memo_pow2,
                        "",
                    );
                }
                fmt = match args[i + 1].as_str() {
                    "auto" => Format::Auto,
                    "bin" => Format::Bin,
                    "json" => Format::Json,
                    other => {
                        return emit_cli_or_ir_error(
                            "cli_error",
                            &format!("invalid --format '{}'", other),
                            arena_words,
                            memo_pow2,
                            "",
                        );
                    }
                };
                i += 2;
            }
            "--arena-words" => {
                if i + 1 >= args.len() {
                    return emit_cli_or_ir_error(
                        "cli_error",
                        "missing value for --arena-words",
                        arena_words,
                        memo_pow2,
                        "",
                    );
                }
                match args[i + 1].parse::<u32>() {
                    Ok(n) if n > 0 => arena_words = n,
                    _ => {
                        return emit_cli_or_ir_error(
                            "cli_error",
                            &format!("invalid --arena-words '{}'", args[i + 1]),
                            arena_words,
                            memo_pow2,
                            "",
                        )
                    }
                }
                i += 2;
            }
            "--memo-pow2" => {
                if i + 1 >= args.len() {
                    return emit_cli_or_ir_error(
                        "cli_error",
                        "missing value for --memo-pow2",
                        arena_words,
                        memo_pow2,
                        "",
                    );
                }
                match args[i + 1].parse::<u32>() {
                    Ok(k) if k <= MAX_MEMO_POW2 => memo_pow2 = k,
                    _ => {
                        return emit_cli_or_ir_error(
                            "invalid_memo_pow2",
                            &format!("invalid --memo-pow2 '{}'", args[i + 1]),
                            arena_words,
                            memo_pow2,
                            "",
                        )
                    }
                }
                i += 2;
            }
            "--repeat" => {
                if i + 1 >= args.len() {
                    return emit_cli_or_ir_error(
                        "cli_error",
                        "missing value for --repeat",
                        arena_words,
                        memo_pow2,
                        "",
                    );
                }
                match args[i + 1].parse::<u32>() {
                    Ok(r) if r > 0 => repeat = r,
                    _ => {
                        return emit_cli_or_ir_error(
                            "cli_error",
                            &format!("invalid --repeat '{}'", args[i + 1]),
                            arena_words,
                            memo_pow2,
                            "",
                        )
                    }
                }
                i += 2;
            }
            "--warmup" => {
                if i + 1 >= args.len() {
                    return emit_cli_or_ir_error(
                        "cli_error",
                        "missing value for --warmup",
                        arena_words,
                        memo_pow2,
                        "",
                    );
                }
                match args[i + 1].parse::<u32>() {
                    Ok(w) => warmup = w,
                    _ => {
                        return emit_cli_or_ir_error(
                            "cli_error",
                            &format!("invalid --warmup '{}'", args[i + 1]),
                            arena_words,
                            memo_pow2,
                            "",
                        )
                    }
                }
                i += 2;
            }
            "--out-perf" | "--perf-out" => {
                if i + 1 >= args.len() {
                    return emit_cli_or_ir_error(
                        "cli_error",
                        "missing value for --out-perf",
                        arena_words,
                        memo_pow2,
                        "",
                    );
                }
                out_perf = Some(args[i + 1].clone());
                i += 2;
            }
            s if s.starts_with('-') => {
                return emit_cli_or_ir_error(
                    "cli_error",
                    &format!("unknown option '{}'", s),
                    arena_words,
                    memo_pow2,
                    "",
                );
            }
            s => {
                paths.push(s.to_string());
                i += 1;
            }
        }
    }

    if paths.is_empty() {
        return emit_cli_or_ir_error(
            "cli_error",
            "usage: lamb-kernel batch <ir_path>... [--format auto|bin|json] [--arena-words N] [--memo-pow2 K] [--repeat N] [--warmup N] [--out-perf PATH] [--jobs 1|4|8]",
            arena_words,
            memo_pow2,
            "",
        );
    }

    let mut items = match jobs::preload(paths, fmt) {
        Ok(items) => items,
        Err(e) => return emit_cli_or_ir_error("malformed_ir", &e, arena_words, memo_pow2, ""),
    };

    let (last_outcomes, per_file_ns, total_elapsed_ns) = jobs::batch(
        &mut items,
        arena_words,
        CheckConfig { memo_pow2 },
        jobs,
        warmup,
        repeat,
    );

    let mut all_accepted = true;
    let mut any_input_or_oom = false;
    let mut total_decls_checked: u64 = 0;
    let mut total_exprs_visited: u64 = 0;
    let mut max_arena_words_peak: u32 = 0;
    let mut tot_memo_hits: u64 = 0;
    let mut tot_memo_misses: u64 = 0;
    let mut tot_memo_evictions: u64 = 0;
    let mut tot_whnf_hits: u64 = 0;
    let mut tot_whnf_misses: u64 = 0;
    let mut tot_whnf_evictions: u64 = 0;
    let mut tot_infer_hits: u64 = 0;
    let mut tot_infer_misses: u64 = 0;
    let mut tot_infer_evictions: u64 = 0;

    for oc in &last_outcomes {
        if !oc.accepted {
            all_accepted = false;
            if oc.error_kind.map(|k| k.is_input_or_oom()).unwrap_or(false) {
                any_input_or_oom = true;
            }
        }
        total_decls_checked += oc.decls_checked as u64;
        total_exprs_visited += oc.exprs_visited;
        if oc.arena_words_peak > max_arena_words_peak {
            max_arena_words_peak = oc.arena_words_peak;
        }
        tot_memo_hits += oc.memo_hits;
        tot_memo_misses += oc.memo_misses;
        tot_memo_evictions += oc.memo_evictions;
        tot_whnf_hits += oc.whnf_hits;
        tot_whnf_misses += oc.whnf_misses;
        tot_whnf_evictions += oc.whnf_evictions;
        tot_infer_hits += oc.infer_hits;
        tot_infer_misses += oc.infer_misses;
        tot_infer_evictions += oc.infer_evictions;
    }

    // Write optional steady-state perf sidecar JSON.
    if let Some(pout) = out_perf {
        let rep_u128 = repeat as u128;
        let avg_total_ns = total_elapsed_ns / rep_u128;
        let decls_div = (total_decls_checked as u128).max(1);
        let exprs_div = (total_exprs_visited as u128).max(1);
        let us_per_decl = (avg_total_ns / 1000) / decls_div;
        let ns_per_expr = avg_total_ns / exprs_div;

        let mut pjson = String::new();
        let _ = write!(
            pjson,
            "{{\"arena_words_peak\":{},\"avg_pass_elapsed_ns\":{},\"decls_checked\":{},\"elapsed_ns\":{},\"exprs_visited\":{},\"files\":[",
            max_arena_words_peak,
            avg_total_ns,
            total_decls_checked,
            total_elapsed_ns,
            total_exprs_visited
        );
        for (idx, (item, oc)) in items.iter().zip(last_outcomes.iter()).enumerate() {
            if idx > 0 {
                pjson.push(',');
            }
            let f_avg_ns = per_file_ns[idx] / rep_u128;
            let f_decls = (oc.decls_checked as u128).max(1);
            let f_exprs = (oc.exprs_visited as u128).max(1);
            let _ = write!(
                pjson,
                "{{\"arena_words_peak\":{},\"decls_checked\":{},\"elapsed_ns\":{},\"exprs_visited\":{},\"infer_evictions\":{},\"infer_hits\":{},\"infer_misses\":{},\"ir_sha256\":",
                oc.arena_words_peak,
                oc.decls_checked,
                f_avg_ns,
                oc.exprs_visited,
                oc.infer_evictions,
                oc.infer_hits,
                oc.infer_misses
            );
            write_json_string(&mut pjson, &item.ir_sha256);
            let _ = write!(
                pjson,
                ",\"memo_evictions\":{},\"memo_hits\":{},\"memo_misses\":{},\"ns_per_expr\":{},\"path\":",
                oc.memo_evictions,
                oc.memo_hits,
                oc.memo_misses,
                f_avg_ns / f_exprs
            );
            write_json_string(&mut pjson, &item.path);
            let _ = write!(
                pjson,
                ",\"us_per_decl\":{},\"whnf_evictions\":{},\"whnf_hits\":{},\"whnf_misses\":{}}}",
                (f_avg_ns / 1000) / f_decls,
                oc.whnf_evictions,
                oc.whnf_hits,
                oc.whnf_misses
            );
        }
        let _ = writeln!(
            pjson,
            "],\"infer_evictions\":{},\"infer_hits\":{},\"infer_misses\":{},\"kernel\":\"{}\",\"memo_evictions\":{},\"memo_hits\":{},\"memo_misses\":{},\"ns_per_expr\":{},\"repeat\":{},\"schema\":\"lamb_kernel_batch_perf_v1\",\"us_per_decl\":{},\"warmup\":{},\"whnf_evictions\":{},\"whnf_hits\":{},\"whnf_misses\":{}}}",
            tot_infer_evictions,
            tot_infer_hits,
            tot_infer_misses,
            KERNEL_NAME,
            tot_memo_evictions,
            tot_memo_hits,
            tot_memo_misses,
            ns_per_expr,
            repeat,
            us_per_decl,
            warmup,
            tot_whnf_evictions,
            tot_whnf_hits,
            tot_whnf_misses
        );
        if let Err(e) = fs::write(&pout, pjson.as_bytes()) {
            return emit_cli_or_ir_error(
                "io_error",
                &format!("failed to write --out-perf '{}': {}", pout, e),
                arena_words,
                memo_pow2,
                "",
            );
        }
    }

    // Deterministic stdout summary JSON (zero volatile timing keys!).
    let mut out = String::new();
    let _ = write!(
        out,
        "{{\"accepted\":{},\"arena_words_budget\":{},\"arena_words_peak\":{},\"decls_checked\":{},\"exprs_visited\":{},\"files\":[",
        all_accepted,
        arena_words,
        max_arena_words_peak,
        total_decls_checked,
        total_exprs_visited
    );
    for (idx, (item, oc)) in items.iter().zip(last_outcomes.iter()).enumerate() {
        if idx > 0 {
            out.push(',');
        }
        let ek = oc.error_kind.map(|k| k.as_str().to_string());
        let _ = write!(
            out,
            "{{\"accepted\":{},\"arena_words_peak\":{},\"decls_checked\":{},\"error_kind\":",
            oc.accepted, oc.arena_words_peak, oc.decls_checked
        );
        format_opt_str(&mut out, &ek);
        let _ = write!(
            out,
            ",\"exprs_visited\":{},\"has_sorry_ax\":{},\"ir_sha256\":",
            oc.exprs_visited, oc.has_sorry_ax
        );
        write_json_string(&mut out, &item.ir_sha256);
        out.push_str(",\"path\":");
        write_json_string(&mut out, &item.path);
        let _ = write!(out, ",\"used_axioms_count\":{}}}", oc.used_axioms_count);
    }
    let _ = write!(
        out,
        "],\"files_count\":{},\"kernel\":\"{}\",\"memo_pow2\":{},\"repeat\":{},\"schema\":\"lamb_kernel_batch_v1\",\"warmup\":{}}}",
        items.len(),
        KERNEL_NAME,
        memo_pow2,
        repeat,
        warmup
    );
    println!("{}", out);

    if all_accepted {
        0
    } else if any_input_or_oom {
        2
    } else {
        1
    }
}

fn cmd_olean(args: &[String]) -> u8 {
    let mut module_name: Option<String> = None;
    let mut search_path_str = String::new();
    let mut sysroot: Option<String> = None;
    let mut mode = ExportMode::Slice;
    let mut mode_str = "slice";
    let mut out_lkir: Option<String> = None;
    let mut out_json: Option<String> = None;
    let mut do_check = false;
    let mut arena_words: u32 = DEFAULT_ARENA_WORDS;
    let mut memo_pow2: u32 = DEFAULT_MEMO_POW2;
    let mut perf_out: Option<String> = None;
    let mut jobs = 1;

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--jobs" => {
                jobs = match jobs::parse(args.get(i + 1)) {
                    Ok(j) => j,
                    Err(e) => {
                        return emit_cli_or_ir_error("cli_error", &e, arena_words, memo_pow2, "")
                    }
                };
                i += 2;
            }
            "--module" => {
                if i + 1 >= args.len() {
                    return emit_cli_or_ir_error(
                        "cli_error",
                        "missing value for --module",
                        arena_words,
                        memo_pow2,
                        "",
                    );
                }
                module_name = Some(args[i + 1].clone());
                i += 2;
            }
            "--search-path" => {
                if i + 1 >= args.len() {
                    return emit_cli_or_ir_error(
                        "cli_error",
                        "missing value for --search-path",
                        arena_words,
                        memo_pow2,
                        "",
                    );
                }
                if !search_path_str.is_empty() {
                    search_path_str.push(':');
                }
                search_path_str.push_str(&args[i + 1]);
                i += 2;
            }
            "--sysroot" => {
                if i + 1 >= args.len() {
                    return emit_cli_or_ir_error(
                        "cli_error",
                        "missing value for --sysroot",
                        arena_words,
                        memo_pow2,
                        "",
                    );
                }
                sysroot = Some(args[i + 1].clone());
                i += 2;
            }
            "--mode" => {
                if i + 1 >= args.len() {
                    return emit_cli_or_ir_error(
                        "cli_error",
                        "missing value for --mode",
                        arena_words,
                        memo_pow2,
                        "",
                    );
                }
                match args[i + 1].as_str() {
                    "slice" => {
                        mode = ExportMode::Slice;
                        mode_str = "slice";
                    }
                    "full" => {
                        mode = ExportMode::Full;
                        mode_str = "full";
                    }
                    other => {
                        return emit_cli_or_ir_error(
                            "cli_error",
                            &format!("invalid --mode '{}', expected slice|full", other),
                            arena_words,
                            memo_pow2,
                            "",
                        );
                    }
                }
                i += 2;
            }
            "--out-lkir" => {
                if i + 1 >= args.len() {
                    return emit_cli_or_ir_error(
                        "cli_error",
                        "missing value for --out-lkir",
                        arena_words,
                        memo_pow2,
                        "",
                    );
                }
                out_lkir = Some(args[i + 1].clone());
                i += 2;
            }
            "--out-json" => {
                if i + 1 >= args.len() {
                    return emit_cli_or_ir_error(
                        "cli_error",
                        "missing value for --out-json",
                        arena_words,
                        memo_pow2,
                        "",
                    );
                }
                out_json = Some(args[i + 1].clone());
                i += 2;
            }
            "--check" => {
                do_check = true;
                i += 1;
            }
            "--arena-words" => {
                if i + 1 >= args.len() {
                    return emit_cli_or_ir_error(
                        "cli_error",
                        "missing value for --arena-words",
                        arena_words,
                        memo_pow2,
                        "",
                    );
                }
                match args[i + 1].parse::<u32>() {
                    Ok(n) if n > 0 => arena_words = n,
                    _ => {
                        return emit_cli_or_ir_error(
                            "cli_error",
                            &format!("invalid --arena-words '{}'", args[i + 1]),
                            arena_words,
                            memo_pow2,
                            "",
                        )
                    }
                }
                i += 2;
            }
            "--memo-pow2" => {
                if i + 1 >= args.len() {
                    return emit_cli_or_ir_error(
                        "cli_error",
                        "missing value for --memo-pow2",
                        arena_words,
                        memo_pow2,
                        "",
                    );
                }
                match args[i + 1].parse::<u32>() {
                    Ok(k) if k <= MAX_MEMO_POW2 => memo_pow2 = k,
                    _ => {
                        return emit_cli_or_ir_error(
                            "invalid_memo_pow2",
                            &format!("invalid --memo-pow2 '{}'", args[i + 1]),
                            arena_words,
                            memo_pow2,
                            "",
                        )
                    }
                }
                i += 2;
            }
            "--perf-out" | "--out-perf" => {
                if i + 1 >= args.len() {
                    return emit_cli_or_ir_error(
                        "cli_error",
                        "missing value for --perf-out",
                        arena_words,
                        memo_pow2,
                        "",
                    );
                }
                perf_out = Some(args[i + 1].clone());
                i += 2;
            }
            other => {
                return emit_cli_or_ir_error(
                    "cli_error",
                    &format!("unknown option '{}'", other),
                    arena_words,
                    memo_pow2,
                    "",
                );
            }
        }
    }

    let Some(mod_name) = module_name else {
        return emit_cli_or_ir_error(
            "cli_error",
            "usage: lamb-kernel olean --module <MOD> [--search-path <P1:P2>] [--sysroot <DIR>] [--mode slice|full] [--out-lkir PATH] [--out-json PATH] [--check] [--arena-words N] [--memo-pow2 K] [--perf-out PATH] [--jobs 1|4|8]",
            arena_words,
            memo_pow2,
            "",
        );
    };

    let mut search_bufs: Vec<PathBuf> = Vec::new();
    for part in search_path_str.split(':') {
        if !part.is_empty() {
            search_bufs.push(PathBuf::from(part));
        }
    }
    if let Some(sr) = sysroot {
        let sr_path = PathBuf::from(&sr);
        let lib_lean = sr_path.join("lib").join("lean");
        if lib_lean.is_dir() {
            search_bufs.push(lib_lean);
        } else {
            search_bufs.push(sr_path);
        }
    }
    let search_refs: Vec<&Path> = search_bufs.iter().map(|p| p.as_path()).collect();

    let want_json = out_json.is_some();
    let t_exp = Instant::now();
    let exp = match export_module(&mod_name, &search_refs, mode, want_json) {
        Ok(r) => r,
        Err(e) => {
            return emit_cli_or_ir_error("olean_error", &e.to_string(), arena_words, memo_pow2, "");
        }
    };
    let mmap_export_ns = t_exp.elapsed().as_nanos();

    if let Some(ref p) = out_lkir {
        if let Err(e) = fs::write(p, &exp.lkir_bytes) {
            return emit_cli_or_ir_error(
                "io_error",
                &format!("failed to write --out-lkir '{}': {}", p, e),
                arena_words,
                memo_pow2,
                &exp.ir_sha256,
            );
        }
    }
    if let Some(ref p) = out_json {
        if let Some(ref j) = exp.canon_json {
            if let Err(e) = fs::write(p, j.as_bytes()) {
                return emit_cli_or_ir_error(
                    "io_error",
                    &format!("failed to write --out-json '{}': {}", p, e),
                    arena_words,
                    memo_pow2,
                    &exp.ir_sha256,
                );
            }
        }
    }

    let mut check_pair: Option<(CheckOutcome, Vec<u32>, u128)> = None;
    if do_check {
        let mut arena = vec![0u32; arena_words as usize];
        let mut axiom_ids = vec![0u32; exp.decls_exported.max(1)];
        let config = CheckConfig { memo_pow2 };
        let t_chk = Instant::now();
        let outcome = jobs::check(&exp.lkir_bytes, &mut arena, config, &mut axiom_ids, jobs);
        let kernel_check_ns = t_chk.elapsed().as_nanos();
        check_pair = Some((outcome, axiom_ids, kernel_check_ns));
    }

    if let Some(pout) = perf_out {
        let mut pjson = String::new();
        pjson.push('{');
        if let Some((ref oc, _, chk_ns)) = check_pair {
            let decls = (oc.decls_checked as u128).max(1);
            let exprs = (oc.exprs_visited as u128).max(1);
            let _ = write!(
                pjson,
                "\"arena_words_peak\":{},\"decls_checked\":{},\"exprs_visited\":{},\"infer_evictions\":{},\"infer_hits\":{},\"infer_misses\":{},\"ir_sha256\":",
                oc.arena_words_peak,
                oc.decls_checked,
                oc.exprs_visited,
                oc.infer_evictions,
                oc.infer_hits,
                oc.infer_misses
            );
            write_json_string(&mut pjson, &exp.ir_sha256);
            let _ = write!(
                pjson,
                ",\"kernel\":\"{}\",\"kernel_check_ns\":{},\"memo_evictions\":{},\"memo_hits\":{},\"memo_misses\":{},\"mmap_export_ns\":{},\"module\":",
                KERNEL_NAME,
                chk_ns,
                oc.memo_evictions,
                oc.memo_hits,
                oc.memo_misses,
                mmap_export_ns
            );
            write_json_string(&mut pjson, &mod_name);
            let _ = writeln!(
                pjson,
                ",\"ns_per_expr\":{},\"schema\":\"lamb_kernel_olean_perf_v1\",\"us_per_decl\":{},\"whnf_evictions\":{},\"whnf_hits\":{},\"whnf_misses\":{}}}",
                chk_ns / exprs,
                (chk_ns / 1000) / decls,
                oc.whnf_evictions,
                oc.whnf_hits,
                oc.whnf_misses
            );
        } else {
            pjson.push_str("\"ir_sha256\":");
            write_json_string(&mut pjson, &exp.ir_sha256);
            let _ = write!(
                pjson,
                ",\"kernel\":\"{}\",\"kernel_check_ns\":null,\"mmap_export_ns\":{},\"module\":",
                KERNEL_NAME, mmap_export_ns
            );
            write_json_string(&mut pjson, &mod_name);
            pjson.push_str(",\"schema\":\"lamb_kernel_olean_perf_v1\"}\n");
        }
        if let Err(e) = fs::write(&pout, pjson.as_bytes()) {
            return emit_cli_or_ir_error(
                "io_error",
                &format!("failed to write --perf-out '{}': {}", pout, e),
                arena_words,
                memo_pow2,
                &exp.ir_sha256,
            );
        }
    }

    // Deterministic stdout JSON (no volatile timing keys!).
    let mut out = String::new();
    out.push('{');
    if let Some((ref oc, ref ax_ids, _)) = check_pair {
        let fields = build_check_fields(&exp.lkir_bytes, &exp.ir_sha256, oc, ax_ids);
        out.push_str("\"check\":");
        out.push_str(&format_check_json(&fields));
        out.push(',');
    }
    let _ = write!(
        out,
        "\"decls_exported\":{},\"ir_sha256\":",
        exp.decls_exported
    );
    write_json_string(&mut out, &exp.ir_sha256);
    out.push_str(",\"lean_version\":");
    write_json_string(&mut out, &exp.lean_version);
    let _ = write!(
        out,
        ",\"lkir_bytes\":{},\"mode\":\"{}\",\"module\":",
        exp.lkir_bytes.len(),
        mode_str
    );
    write_json_string(&mut out, &mod_name);
    let _ = write!(
        out,
        ",\"modules_loaded\":{},\"schema\":\"lamb_kernel_olean_v1\"}}",
        exp.modules_loaded
    );
    println!("{}", out);

    if let Some((ref oc, _, _)) = check_pair {
        exit_code_for_outcome(oc)
    } else {
        0
    }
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
        "{\"schema\":\"lamb_lean_ir_v1\",\"names\":[{\"k\":\"anon\"},{\"k\":\"str\",\"p\":0,\"s\":\"α\"}],\"levels\":[{\"k\":\"zero\"}],\"exprs\":[],\"decls\":[]}".as_bytes(),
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

fn cmd_selftest() -> u8 {
    match run_internal_selftest() {
        Ok(passed) => {
            println!(
                "{{\"checks_passed\":{},\"kernel\":\"{}\",\"ok\":true,\"schema\":\"lamb_kernel_selftest_v1\"}}",
                passed, KERNEL_NAME
            );
            0
        }
        Err(e) => {
            let mut out = String::from("{\"error\":");
            write_json_string(&mut out, &e);
            out.push_str(&format!(
                ",\"kernel\":\"{}\",\"ok\":false,\"schema\":\"lamb_kernel_selftest_v1\"}}",
                KERNEL_NAME
            ));
            println!("{}", out);
            1
        }
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        eprintln!("usage: lamb-kernel <check|batch|olean|selftest> [args...]");
        return ExitCode::from(2);
    }
    let code = match args[1].as_str() {
        "--version" | "-V" => {
            println!("lamb-kernel {}", env!("CARGO_PKG_VERSION"));
            0
        }
        "--help" | "-h" | "help" => {
            println!("lamb-kernel {}\n\n  lamb-kernel check FILE [--format auto|bin|json] [--jobs 1|4|8]\n  lamb-kernel batch FILE... [--jobs 1|4|8] [--warmup N] [--repeat N]\n  lamb-kernel olean --module NAME [--search-path DIRS] [--check] [--jobs 1|4|8]\n  lamb-kernel selftest\n\nChecks take --arena-words N and --memo-pow2 K. The default is --jobs 1.", env!("CARGO_PKG_VERSION"));
            0
        }
        "check" => cmd_check(&args[2..]),
        "batch" => cmd_batch(&args[2..]),
        "olean" => cmd_olean(&args[2..]),
        "selftest" => cmd_selftest(),
        other => emit_cli_or_ir_error(
            "cli_error",
            &format!("unknown subcommand '{}'", other),
            DEFAULT_ARENA_WORDS,
            DEFAULT_MEMO_POW2,
            "",
        ),
    };
    ExitCode::from(code)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_cli_selftest_passes() {
        let n = run_internal_selftest().expect("selftest must pass");
        assert_eq!(n, 4);
    }

    #[test]
    fn test_format_ir_name_nested_and_numeric() {
        let ir = r#"{"schema":"lamb_lean_ir_v1","names":[{"k":"anon"},{"k":"str","p":0,"s":"Foo"},{"k":"str","p":1,"s":"Bar"},{"k":"num","p":2,"n":7}],"levels":[{"k":"zero"}],"exprs":[],"decls":[]}"#;
        let bin = json_bytes_to_lkir_bin(ir.as_bytes()).unwrap();
        let mut scratch = vec![];
        let view = IrView::validate(&bin, &mut scratch).unwrap();
        assert_eq!(format_ir_name(&view, 0), "");
        assert_eq!(format_ir_name(&view, 1), "Foo");
        assert_eq!(format_ir_name(&view, 2), "Foo.Bar");
        assert_eq!(format_ir_name(&view, 3), "Foo.Bar.7");
    }

    #[test]
    fn test_check_json_fields_sorted_and_no_volatile_keys() {
        let fields = CheckJsonFields {
            accepted: true,
            arena_words_budget: 4096,
            arena_words_peak: 128,
            decls_checked: 2,
            error_detail: None,
            error_kind: None,
            exprs_visited: 10,
            first_error_decl: None,
            has_sorry_ax: false,
            ir_sha256: "a".repeat(64),
            memo_evictions: 0,
            memo_hits: 1,
            memo_misses: 2,
            memo_pow2: 14,
            used_axioms: vec!["A".into(), "B".into()],
        };
        let s = format_check_json(&fields);
        assert!(s.contains("\"kernel\":\"lamb-kernel\""));
        assert!(s.contains("\"schema\":\"lkc_kernel_check_v1\""));
        assert!(!s.contains("elapsed_ns"));
        // Must parse cleanly under strict JSON rules (no volatile keys, pure ASCII).
        let parsed = crate::json::parse_strict_json(s.as_bytes()).expect("valid strict json");
        assert!(matches!(parsed, crate::json::JsonValue::Object(_)));
    }
}
