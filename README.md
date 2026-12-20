# lamb-kernel

Fast, memory-safe Lean 4 (`4.32`--`4.35`) type-checking kernels written in Rust, with companion zero-Mathlib Lean 4 soundness proofs and an incremental elaboration daemon.

- **`lamb-kernel-v2`** (`crates/lamb-kernel-fast` + `crates/lamb-kernel-host`): `#![forbid(unsafe_code)]`, delayed-substitution closure evaluator, fused 32 B `NodeMeta`, 4-way shape templates, immutable `SharedEnv` with work-stealing parallelism (`--jobs 1|4|8|12|16|auto`), `--no-hash`, cross-file `--dedup`, persistent `--cache-dir`, Merkle declaration-level `--decl-cache-dir`, resident `serve` mode, `--emit-cert` proof-carrying certificates, and `--compat v1|lean4`.
- **`lamb-daemon-v2`** (`crates/lamb-daemon-fast`): persistent native Lean `4.32.2` / `4.34.0` / `4.35.0` edit workers with persistent `client` mode (JSONL and `--binary` framing), fail-closed type-mismatch fast paths, and optional `--kernel` delta rechecking.
- **`lamb-kernel` v1 core** (`crates/lamb-kernel-core`): `#![no_std]`, `#![forbid(unsafe_code)]`, zero-`alloc`, zero-dependency flat `&mut [u32]` arena kernel.
- **Zero-Mathlib proofs & certificate verifier**: `lean/` (`v4.34.0`), `lean_v2/` (`v4.34.0`, closure/cache/parallel/Merkle/arena-iso/work-stealing soundness, packed layout invariants, computable `lamb_v2_ref`, and standalone `lamb_cert_check` verifier with `~340` exec LOC TCB), and `x86_verify/` (`v4.33.1`, selected freestanding scalar procedures).

## Install

### Option 1: Download Prebuilt Binaries (Linux x86-64)
Grab `lamb-kernel-v3.0.0-linux-x86_64.tar.gz` (and `SHA256SUMS`) from the **Releases** page, verify the checksum, extract into `~/.local/bin`, and run `lamb-kernel-v2 selftest`.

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

# Incremental Merkle declaration cache & resident server
lamb-kernel-v2 check --decl-cache-dir /tmp/lamb-dcache examples/green_let_zeta_dep.lkir
lamb-kernel-v2 serve --stdio --decl-cache-dir /tmp/lamb-dcache

# Emit a proof-carrying certificate and check it independently in Lean v4.34.0
lamb-kernel-v2 check --emit-cert /tmp/out.lambcert examples/green_let_zeta_dep.lkir
./lean_v2/.lake/build/bin/lamb_cert_check --allow-prim /tmp/out.lambcert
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

- **20-module real Lean suite (`7.6k` decls, `batch --jobs 8`):** **`27.98 ms`** (**`54.89×`** vs cold Lean `4.34.0`, **`12.82×`** vs [`zksecurity/leap`](https://github.com/zksecurity/leap) 4t, **`1.84×`** vs `v1`; `-9.4%` vs `v2.0.0` interleaved).
- **26-module [`rust-soundness`](https://github.com/lamb356/rust-soundness-public) Lean suite (`35.2k` decls, `batch --jobs 8`):** **`260.76 ms`** (**`62.81×`** vs cold Lean `4.34.0`, **`11.18×`** vs `zksecurity/leap` 4t, **`3.41×`** vs `v1`; `-15.2%` vs `v2.0.0` interleaved; `~171 ms` with warm `--cache-dir`).
- **5-module memo suite (`batch --jobs 8`):** **`3.55 ms`** (**`59.92×`** vs cold Lean `4.34.0`, **`10.66×`** vs `zksecurity/leap` 4t, **`4.74×`** vs `v1`).
- **Merkle declaration cache (`--decl-cache-dir` + `serve`):** `Init.Classical` (`80 KB`, `151` decls) **`0.27 ms`** warm / **`0.95 ms`** 1-leaf edit in `serve`; `MiniRustTy_Poset` (`312 KB`) **`0.77 ms`** warm / **`1.52 ms`** 1-leaf; `MiniRustTy_Checker_SoundCore` (`10.96 MB`, `2,395` decls) **`10.29 ms`** CLI warm / **`7.09 ms`** `serve` warm / **`15.20 ms`** `serve` 1-leaf (`--no-hash`, full 4-thread `tree_sha256`).
- **Incremental daemon (54 edits across 3 Lean projects × 3 Lean versions):** **`417.52×`** plain (`direct-bin`, `0.246 ms/edit` non-worker overhead), **`369.82×`** plain (`client-jsonl`), **`338.00×`** with `--kernel` (`client-jsonl`; **`0`** disagreements).

*(Measured in 2× cold `H1==H2` runs on Linux with page cache warm and host load `4.8–5.0`; comparisons are speed-only — `zksecurity/leap` extracts its Rust kernel via Charon/Aeneas, while `lamb-kernel-v2` proves abstract, packed layout, Merkle-cache, arena-isomorphism, and work-stealing invariants in `lean_v2/`, plus the standalone `lamb_cert_check` certificate verifier and differential parity.)*

## Building the Lean Proofs

```sh
cd lean_v2 && lake build LambKernelV2 lamb_v2_ref lamb_cert_check
cd ../lean && lake build LambKernel lamb-kernel-lean-check
```

## Verification & Trust Boundaries

- **Zero `unsafe` across all 5 Rust crates** (`core`, `fast`, `host`, `olean-fast`, `daemon-fast`), verified with Miri Tree Borrows (`core` `32/32`, `fast` `28/28`, `0` UB).
- **Use the guarded CLI** (`lamb-kernel-v2` / `lamb-kernel`) for untrusted `.lkir` inputs. The raw research C boundary (`crates/lamb-kernel-abi`) omits the CLI primitive declaration policy.
- **Pure CIC certified path (`--emit-cert` + `lamb_cert_check --standard-only`):** soundness rests solely on Lean `v4.34.0` checking `Cert.checkCert_sound` (`[propext, Quot.sound]`, `~340` exec LOC TCB) — independent of `rustc`, LLVM, PGO, caches, and threads. Declarations using primitive rules (`Induct`/`Ctor`/`Rec`/`Quot`/`Proj`/`Nat`/`Str`/mutual defs) are tagged explicitly, fail closed under `--standard-only`, and report `OUTSIDE_STANDARD_ONLY_SOUNDNESS` under `--allow-prim`.
- `lean/` (`v4.34.0`) and `x86_verify/` (`v4.33.1`) cover the `v1.0` executable LKIR soundness model and selected procedures of the pinned scalar freestanding ELF (`IrView::validate` and `check_ir_view_in_arena` remain explicit contracts).
- `lean_v2/` (`v4.34.0`, zero Mathlib, `0` `sorryAx`) proves closure/cache/parallel soundness, packed `Term { code, ctx }` + `cache.rs` invariants, Merkle cache soundness, arena-relabeling isomorphism, work-stealing determinism, `subst0` reconciliation (without mutating frozen `Specs/Spec.lean`), and `lamb_v2_ref` soundness. End-to-end `rustc`/LLVM-to-ELF equivalence for the uncertified fast path remains out of scope.
- The `.olean` loader, `lamb-daemon-v2`, and `Worker.lean` sit outside the formal proof boundary and are verified differentially against stock Lean `4.32.2` / `4.34.0` / `4.35.0`.

## License & Security

Licensed under the [Apache License 2.0](LICENSE). See [CONTRIBUTING.md](CONTRIBUTING.md) and [SECURITY.md](SECURITY.md).
