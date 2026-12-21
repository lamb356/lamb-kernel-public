# lamb-kernel

Fast, memory-safe Lean 4 (`4.32`--`4.35`) type-checking kernels written in Rust, with companion zero-Mathlib Lean 4 soundness proofs and an incremental elaboration daemon.

- **`lamb-kernel-v2`** (`crates/lamb-kernel-fast` + `crates/lamb-kernel-host`): `#![forbid(unsafe_code)]`, delayed-substitution closure evaluator, L1i/L2-tuned `EvalScratch` + fused 32 B `NodeMeta` + 4-way shape templates, static `Prelude.table`, parallel `.olean` loading (`crates/lamb-olean-fast`), work-stealing parallelism (`--jobs 1|4|8|12|16|auto`), `--no-hash`, cross-file `--dedup`, persistent `--cache-dir`, prefix-validated 8-thread `tree_sha256` Merkle `--decl-cache-dir`, resident `serve` mode, proof-carrying certificates (`--emit-cert` / `--emit-cert-v2` / `--emit-cert-v3`), and `--compat v1|lean4`.
- **`lamb-daemon-v2`** (`crates/lamb-daemon-fast`): persistent native Lean `4.32.2` / `4.34.0` / `4.35.0` edit workers with persistent `client` mode (JSONL and `--binary` framing), fail-closed type-mismatch fast paths, and optional `--kernel` delta rechecking.
- **`lamb-kernel` v1 core** (`crates/lamb-kernel-core`): `#![no_std]`, `#![forbid(unsafe_code)]`, zero-`alloc`, zero-dependency flat `&mut [u32]` arena kernel.
- **Zero-Mathlib proofs & certificate verifiers**: `lean/` (`v4.34.0`), `lean_v2/` (`v4.34.0`, closure/cache/parallel/Merkle/arena-iso/work-stealing soundness, packed layout invariants, computable `lamb_v2_ref`, and standalone verified certificate checkers `lamb_cert_check` / `lamb_cert_check_v2` / `lamb_cert_check_v3` covering `CIC + Ind + Quot + Proj + Nat/Str literals + mutual/nested inductives`), and `x86_verify/` (`v4.33.1`, selected freestanding scalar procedures).

## Install

### Option 1: Download Prebuilt Binaries (Linux x86-64)
Grab `lamb-kernel-v4.0.0-linux-x86_64.tar.gz` (and `SHA256SUMS`) from the **Releases** page, verify the checksum, extract into `~/.local/bin`, and run `lamb-kernel-v2 selftest`.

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

# Emit a LAMBCERT3 proof-carrying certificate and verify it independently in Lean v4.34.0
lamb-kernel-v2 olean --sysroot "$HOME/.elan/toolchains/leanprover--lean4---v4.34.0" --module Init.Classical --check --emit-cert-v3 /tmp/init_classical.lambcert3
./lean_v2/.lake/build/bin/lamb_cert_check_v3 --standard-ciq3 /tmp/init_classical.lambcert3
```

See [examples/ci-workflow.yml](examples/ci-workflow.yml) for a drop-in GitHub Actions workflow using `--decl-cache-dir` and certificate verification.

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

- **Real Mathlib4 + `Batteries` + `Aesop` + `Std` + `Qq` sweep (Lean `4.32.2`):** **`1,372 / 1,372` (`100.0%`)** dependency-complete modules accepted (**`2,363,063` declarations**, **`0`** rejections; `serve` cold median `180.0 ms`, warm median `125.2 ms`, peak `7,308.6 decls/s`). On a real `11,116`-decl Mathlib file (`Mathlib.Tactic.SuppressCompilation`, `9.14 MB`), `--decl-cache-dir` 1-leaf edit drops **`980.2 → 15.0 ms` (`65.2×`)** (`rechecked=1`, `reused=11,116`).
- **20-module real Lean suite (`7.6k` decls, `batch --jobs 8`):** **`19.76 ms`** (**`73.17×`** vs cold Lean `4.34.0`, **`17.48×`** vs [`zksecurity/leap`](https://github.com/zksecurity/leap) 4t, **`2.43×`** vs `v1`; `-12.0%` vs `v3.0.0` interleaved).
- **26-module [`rust-soundness`](https://github.com/lamb356/rust-soundness-public) Lean suite (`35.2k` decls):** **`257.72 ms`** (`batch --jobs 8`, **`54.77×`** vs cold Lean `4.34.0`, **`10.51×`** vs `zksecurity/leap` 4t, **`19.25×`** vs 1t, **`3.36×`** vs `v1`); **`210.75 ms`** (`batch --jobs 12`, `-11.0%` vs `v3.0.0`, `L1i -30.8%`, `LLC -19.1%`); **`195.27 ms`** (`raw --no-hash --jobs 12`); **`196.72 ms`** (`--dedup --no-hash --jobs 12`).
- **5-module memo suite (`batch --jobs 8`):** **`3.98 ms`** (**`47.98×`** vs cold Lean `4.34.0`, **`8.25×`** vs `zksecurity/leap` 4t, **`2.94×`** vs `v1`).
- **Direct parallel `.olean` loading (`Init.Classical`, 53 transitive `.olean`s):** **`7.80 ms`** cold median (`7.55 ms` min at `--jobs 4`; down from `17.01 ms` in `v3.0.0`, exact `ir_sha256` match) and **`1.10 ms`** warm in `serve`.
- **Prefix-validated Merkle declaration cache (`--decl-cache-dir` + `serve`, full 8-thread 256-bit `tree_sha256`):** `Init.Classical` **`0.24 ms`** warm / **`1.18 ms`** 1-leaf; `MiniRustTy_Poset` **`0.70 ms`** warm / **`2.64 ms`** 1-leaf; `MiniRustTy_Checker_SoundCore` (`10.96 MB`, `2,395` decls) **`6.00 ms`** warm / **`6.71 ms`** 1-leaf (`4.33 ms` min, `4.38×` faster than `v3.0.0` linear hashing).
- **Incremental daemon (54 edits across 3 Lean projects × 3 Lean versions):** **`417.52×`** plain (`direct-bin`, `0.246 ms/edit` non-worker overhead), **`369.82×`** plain (`client-jsonl`), **`338.00×`** with `--kernel` (`client-jsonl`; **`0`** disagreements).

*(Measured in 2× cold `H1==H2` runs on Linux with page cache warm; core PGO/head-to-head numbers measured under quiet host load `3.1–4.3`. Comparisons are speed-only — `zksecurity/leap` extracts its Rust kernel via Charon/Aeneas, while `lamb-kernel-v2` proves abstract, packed layout, Merkle-cache, arena-isomorphism, and work-stealing invariants in `lean_v2/`, plus standalone verified certificate checkers `lamb_cert_check` / `v2` / `v3` and differential parity.)*

## Building the Lean Proofs

```sh
cd lean_v2 && lake build LambKernelV2 lamb_v2_ref lamb_cert_check lamb_cert_check_v2 lamb_cert_check_v3
cd ../lean && lake build LambKernel lamb-kernel-lean-check
```

## Verification & Trust Boundaries

- **Zero `unsafe` across all 5 Rust crates** (`core`, `fast`, `host`, `olean-fast`, `daemon-fast`), verified with Miri Tree Borrows (`core` `32/32`, `fast` `35/35`, `0` UB), `154/154` Rust unit tests, `5,517/5,517` differential matrix (`0` mismatches), `12/12` Gray presets refused, and `111/111` multi-version (`4.32.2` / `4.34.0` / `4.35.0`) differential checks (`0` disagreements).
- **Use the guarded CLI** (`lamb-kernel-v2` / `lamb-kernel`) for untrusted `.lkir` inputs. The raw research C boundary (`crates/lamb-kernel-abi`) omits the CLI primitive declaration policy.
- **Proof-carrying certified paths (`--emit-cert` / `--emit-cert-v2` / `--emit-cert-v3` + `lamb_cert_check` / `v2` / `v3`):**
  - `lamb_cert_check --standard-only`: `PURE_CIC_VERIFIED` (`~340` exec LOC TCB, `[propext, Quot.sound]` only).
  - `lamb_cert_check_v2 --standard-ciq` & `lamb_cert_check_v3 --standard-ciq3`: independently certify real Lean `v4.34.0` modules (`Init.Classical` in `26.6 ms` as `CIC_IND_QUOT_VERIFIED`; `Init.PropLemmas` in `166.5 ms` and `Init.Coe` in `70.5 ms` as `CIC_IND_QUOT_LIT_VERIFIED`, all with `0` primitive steps/decls/eqs, `79/79` adversarial tampers rejected) via `CertCIQ2.checkCertV3_sound` (`[propext, Classical.choice, Quot.sound]`, zero Mathlib, `0` `sorryAx`, `0` `native_decide`) — independent of `rustc`, LLVM, PGO, `.olean` loader, caches, and threads.
  - Declarations using `partial`/`unsafe`/`_unsafe_rec`/`sorryAx` or unmodeled primitives fail closed under `--standard-ciq3` and report `OUTSIDE_VERIFIED_SOUNDNESS` under `--allow-prim` (e.g., `Init.ByCases`, `MiniRustTy_Poset`, `MiniRustTy_TraitSystem`, `MiniRustTy_SpecAudit`; very large `30+ MB` certs can exceed default Lean checker time limits).
- `lean/` (`v4.34.0`) and `x86_verify/` (`v4.33.1`) cover the `v1.0` executable LKIR soundness model and selected procedures of the pinned scalar freestanding ELF (`IrView::validate` and `check_ir_view_in_arena` remain explicit contracts).
- `lean_v2/` (`v4.34.0`, zero Mathlib, `0` `sorryAx`) proves closure/cache/parallel soundness, packed `Term { code, ctx }` + `cache.rs` invariants, Merkle cache soundness, arena-relabeling isomorphism, work-stealing determinism, `subst0` reconciliation (without mutating frozen `Specs/Spec.lean`), and `lamb_v2_ref` + `lamb_cert_check{,_v2,_v3}` soundness. End-to-end `rustc`/LLVM-to-ELF equivalence for the uncertified fast path remains out of scope.
- The `.olean` loader, `lamb-daemon-v2`, and `Worker.lean` sit outside the formal proof boundary and are verified differentially against stock Lean `4.32.2` / `4.34.0` / `4.35.0`.

## License & Security

Licensed under the [Apache License 2.0](LICENSE). See [CONTRIBUTING.md](CONTRIBUTING.md) and [SECURITY.md](SECURITY.md).
