# Security Policy

## Reporting a Vulnerability

Please report soundness bugs, memory-safety issues, parser/validator bypasses, or daemon isolation defects privately using **GitHub Security Advisories** (Private Vulnerability Reporting) on the repository's **Security** tab — do not open a public issue with a working exploit.

Include:
- The commit or release tag (`v1.0-lamb-kernel`, `v2.0-lamb-kernel`, or SHA).
- A minimal reproducing `.lkir`, JSON, or `.lean` input (plus exact CLI flags such as `--compat v1|lean4`, `--dedup`, `--jobs`, or `--kernel`).
- Expected vs. actual exit code, `accepted`, `error_kind`, `used_axioms`, or `has_sorry_ax` output.

## Supported Versions & Trust Boundaries

| Component | Formal / Security Status |
| --- | --- |
| `lamb-kernel` / `lamb-kernel-v2-pgo` (`crates/lamb-kernel-host`, `crates/lamb-kernel-cli`) | **Use the guarded CLI for untrusted `.lkir` inputs.** Enforces header/DAG validation, primitive declaration policy, and refuses all 12 weakened Gray presets. |
| `crates/lamb-kernel-core` | `#![no_std]`, `#![forbid(unsafe_code)]`, zero `alloc`, zero external dependencies. Covered by `lean/` (`v4.34.0`) model soundness proofs and `x86_verify/` (`v4.33.1`) selected-procedure proofs. |
| `crates/lamb-kernel-fast` | `#![forbid(unsafe_code)]`. Covered differentially against `v1.0` and S2, plus `lean_v2/` (`v4.34.0`) abstract + packed invariant proofs (`rustc`/ELF codegen remains outside the formal proof). |
| `crates/lamb-kernel-abi` | Research freestanding C boundary. **Omits the CLI primitive declaration policy** (accepted 37 synthetic prelude probes rejected by the CLI). Direct callers must enforce prelude policy themselves. |
| `crates/lamb-olean-adapter`, `crates/lamb-olean-fast` | Untrusted read-only `mmap` `.olean` adapters outside the formal TCB. Treat malformed `.olean` files from untrusted sources with standard OS sandboxing. |
| `crates/lamb-daemon`, `crates/lamb-daemon-fast`, `Worker.lean` | **Trusted local projects only.** Lean executes module initializers, tactics, and metaprograms during elaboration. Bind sockets in mode-`0700` private directories with mode-`0600` socket permissions (the default). |
