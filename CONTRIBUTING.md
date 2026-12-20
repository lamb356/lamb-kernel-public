# Contributing to `lamb-kernel`

Thanks for helping improve `lamb-kernel`!

## Repository Layout

| Path | Purpose |
| --- | --- |
| `crates/lamb-kernel-core` | `#![no_std]`, `#![forbid(unsafe_code)]`, zero-`alloc`, zero-dep flat-arena Lean 4 kernel (`v1.0`) |
| `crates/lamb-kernel-cli` | Thin `v1.0` CLI (`lamb-kernel`) |
| `crates/lamb-olean-adapter` | Read-only `mmap` `.olean` adapter (`v4.32.2`, `v4.34.0`, `v4.35.0`) |
| `crates/lamb-kernel-abi` | Freestanding C ABI boundary for `lamb-kernel-core` |
| `crates/lamb-daemon` | `v1.0` persistent incremental Lean edit daemon |
| `crates/lamb-kernel-fast` | `v2.0` `#![forbid(unsafe_code)]` delayed-substitution closure kernel + parallel `SharedEnv` evaluator |
| `crates/lamb-kernel-host` | `v2.0` parallel host CLI (`lamb-kernel-v2`) |
| `crates/lamb-olean-fast` | `v2.0` direct `.olean` -> `SharedEnv` loader & resident delta replay |
| `crates/lamb-daemon-fast` | `v2.0` native-worker incremental Lean daemon (`lamb-daemon-v2`) |
| `lean/` | Lean `v4.34.0` soundness/consistency proofs for `v1.0` (zero Mathlib) |
| `x86_verify/` | Lean `v4.33.1` x86-64 proofs for selected `v1.0` scalar procedures (zero Mathlib) |
| `lean_v2/` | Lean `v4.34.0` closure/cache/parallel proofs, packed layout invariants, and `lamb_v2_ref` (zero Mathlib) |
| `examples/` | Self-contained sample `.lkir` files |
| `scripts/` | Portable installers & tooling (`install_v2.sh`, `lamb-check`, `build_pgo.sh`, `build_worker.sh`) |

## Building & Testing Locally

```sh
# 1. Core workspace tests
cargo test --workspace

# 2. v2.0 standalone crate tests
cargo test --manifest-path crates/lamb-kernel-fast/Cargo.toml
cargo test --manifest-path crates/lamb-kernel-host/Cargo.toml
cargo test --manifest-path crates/lamb-olean-fast/Cargo.toml
cargo test --manifest-path crates/lamb-daemon-fast/Cargo.toml
cargo test --manifest-path crates/lamb-daemon/Cargo.toml
cargo test --manifest-path crates/lamb-kernel-abi/Cargo.toml

# 3. Smoke-check the checked-in examples
cargo build --release --manifest-path crates/lamb-kernel-host/Cargo.toml
./crates/lamb-kernel-host/target/release/lamb-kernel-v2 check examples/green_let_zeta_dep.lkir
# Expected exit 0, "accepted": true
./crates/lamb-kernel-host/target/release/lamb-kernel-v2 check examples/red_env_dup_const.lkir
# Expected exit 1, "error_kind": "already_declared"

# 4. Lean v2 proofs & executable reference checker (Lean v4.34.0)
cd lean_v2 && lake build LambKernelV2 lamb_v2_ref
```

## Pull Request Rules

1. Preserve `#![forbid(unsafe_code)]` in `crates/lamb-kernel-core` and `crates/lamb-kernel-fast`, and `#![no_std]` + zero `alloc` in `crates/lamb-kernel-core`.
2. Never add `sorry`, `admit`, `axiom`, `native_decide`, or `Lean.trustCompiler` in `lean/` or `lean_v2/`. Keep the `Specs/` vs. `Proofs/` import firewall intact.
3. Never introduce weakened kernel presets in production builds (all 12 Gray presets must stay refused).
4. Any change affecting soundness, caching, conversion, or `--dedup` must keep `--compat v1` and `--compat lean4` tested with regression cases.
5. Check `git diff` for local absolute paths, secrets, or generated build artifacts before opening a PR.
