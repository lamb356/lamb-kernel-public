# lamb-kernel

Fast, memory-safe Lean 4 (`4.32`--`4.35`) type-checking kernels written in Rust, with companion zero-Mathlib Lean 4 soundness proofs and an incremental elaboration daemon.

- **`lamb-kernel-v2`** (`crates/lamb-kernel-fast` + `crates/lamb-kernel-host`): `#![forbid(unsafe_code)]`, delayed-substitution closure evaluator, immutable `SharedEnv` with work-stealing parallelism (`--jobs 1|4|8|12|16|auto`), `--no-hash`, cross-file `--dedup`, persistent `--cache-dir`, and `--compat v1|lean4`.
- **`lamb-daemon-v2`** (`crates/lamb-daemon-fast`): persistent native Lean `4.32.2` / `4.34.0` / `4.35.0` edit workers with fail-closed type-mismatch fast paths and optional `--kernel` delta rechecking.
- **`lamb-kernel` v1 core** (`crates/lamb-kernel-core`): `#![no_std]`, `#![forbid(unsafe_code)]`, zero-`alloc`, zero-dependency flat `&mut [u32]` arena kernel.
- **Zero-Mathlib proofs**: `lean/` (`v4.34.0`), `lean_v2/` (`v4.34.0`, closure/cache/parallel soundness, packed layout invariants, and computable `lamb_v2_ref`), and `x86_verify/` (`v4.33.1`, selected freestanding scalar procedures).

## Install

### Option 1: Download Prebuilt Binaries (Linux x86-64)
Grab `lamb-kernel-v2.0.0-linux-x86_64.tar.gz` (and `SHA256SUMS`) from the **Releases** page, verify the checksum, extract into `~/.local/bin`, and run `lamb-kernel-v2 selftest`.

### Option 2: Build from Source (Linux & macOS)
Requires Rust (stable) and Python 3.11+ (optional: `elan` with Lean `4.32.2` / `4.34.0` / `4.35.0` for `.olean` modules, native daemon workers, and Lean proofs).

```sh
./scripts/install_v2.sh
# Optional flags: --with-pgo  --with-workers  --with-v1  --no-default-symlink
```

Or run directly with Cargo:

```sh
cargo build --release --manifest-path crates/lamb-kernel-host/Cargo.toml
./crates/lamb-kernel-host/target/release/lamb-kernel-v2 selftest
```

## Quickstart

```sh
# Self-contained examples (no Lean install required)
lamb-kernel-v2 check examples/green_let_zeta_dep.lkir   # exit 0, "accepted": true
lamb-kernel-v2 check examples/red_env_dup_const.lkir    # exit 1, "error_kind": "already_declared"

# Check an installed Lean .olean module (4.32.2 / 4.34.0 / 4.35.0)
python3 scripts/lamb-check --sysroot "$HOME/.elan/toolchains/leanprover--lean4---v4.34.0" Init.Classical

# Batch check LKIR files with cross-file dedup, persistent cache, and Lean 4.34 compat
python3 scripts/lamb-check --dedup --cache-dir /tmp/lamb-cache --compat lean4 a.lkir b.lkir

# Direct batch CLI
lamb-kernel-v2 batch --jobs 8 --dedup --no-hash --arena-words 16777216 --format bin *.lkir
```

Exit codes: `0` accepted, `1` checked rejection (including all 12 refused Gray weakening presets), `2` input, configuration, or resource error. `--compat v1` is the default; `--compat lean4` matches stock Lean `4.34.0` on all 26 tested conversion-boundary probes.

### Optional Profile-Guided Build (PGO)

```sh
./scripts/build_pgo.sh path/to/your_modules/*.lkir
```

Requires LLVM `llvm-profdata` matching `rustc` (`rustup component add llvm-tools-preview`).

## Incremental Edit Daemon (`lamb-daemon-v2`)

Use **trusted local projects only** — Lean may execute module initializers, tactics, and metaprograms during elaboration.

```sh
export LAMB_DAEMON_SOCKET="$(mktemp -d /tmp/lamb-edit.XXXXXXXX)/lean.sock"
lamb-daemon-v2 serve --root "$PWD" --lake --lean-version 4.34.0

# In another shell:
lamb-daemon-v2 warm MyProject/Example.lean
lamb-daemon-v2 check-edit MyProject/Example.lean --stdin --kernel < /tmp/replacement.lean
lamb-daemon-v2 status
lamb-daemon-v2 stop
```

Keep sibling `lamb-worker-v2-{4.32.2,4.34.0,4.35.0}` next to `lamb-daemon-v2` (built with `./scripts/install_v2.sh --with-workers`). See [crates/lamb-daemon/README.md](crates/lamb-daemon/README.md) for the JSONL protocol and invalidation rules.

## Measured Performance (i9-9900K, 8C/16T, Linux)

- **20-module real Lean suite (`7.6k` decls, `batch --jobs 8`):** ~`26–30 ms` (**~73×** vs cold Lean `4.34.0`, **~17×** vs [`zksecurity/leap`](https://github.com/zksecurity/leap) 4t, **~18.5×** vs 1t).
- **26-module [`rust-soundness`](https://github.com/lamb356/rust-soundness-public) Lean suite (`35.2k` decls, `batch --jobs 8`):** ~`422–439 ms` (**~42×** vs cold Lean `4.34.0`, **~10.4×** vs `zksecurity/leap` 4t, **~20.4×** vs 1t; ~`170–173 ms` with warm `--cache-dir`).
- **Incremental daemon (54 edits across 3 Lean projects × 3 Lean versions):** **~123×** plain (`9/9` version×project cells ≥100×), **~116×** with `--kernel` (`0` disagreements).

*(Measured in 2× cold `H1==H2` runs on Linux with page cache warm and host load `4.7–7.7`; comparisons are speed-only — `zksecurity/leap` extracts its Rust kernel via Charon/Aeneas, while `lamb-kernel-v2` proves abstract + packed layout invariants in `lean_v2/` plus differential parity.)*

## Building the Lean Proofs

```sh
cd lean_v2 && lake build LambKernelV2 lamb_v2_ref
cd ../lean && lake build LambKernel lamb-kernel-lean-check
```

## Verification & Trust Boundaries

- **Use the guarded CLI** (`lamb-kernel-v2` / `lamb-kernel`) for untrusted `.lkir` inputs. The raw research C boundary (`crates/lamb-kernel-abi`) omits the CLI primitive declaration policy.
- `lean/` (`v4.34.0`) and `x86_verify/` (`v4.33.1`) cover the `v1.0` executable LKIR soundness model and selected procedures of the pinned scalar freestanding ELF (`IrView::validate` and `check_ir_view_in_arena` remain explicit contracts).
- `lean_v2/` (`v4.34.0`, zero Mathlib) proves abstract closure/cache/parallel soundness, packed `Term { code, ctx }` + `cache.rs` invariants, and soundness of the computable `lamb_v2_ref` checker (`0` `sorryAx`, strictly `propext`/`Quot.sound`/`Classical.choice`). End-to-end `rustc`/LLVM-to-ELF equivalence for `lamb-kernel-v2` remains out of scope.
- The `.olean` adapters, `lamb-daemon-v2`, and `Worker.lean` sit outside the formal proof boundary and are verified differentially against stock Lean `4.32.2` / `4.34.0` / `4.35.0`.

## License & Security

Licensed under the [Apache License 2.0](LICENSE). See [CONTRIBUTING.md](CONTRIBUTING.md) and [SECURITY.md](SECURITY.md).
