# `lamb-kernel` Examples

These tiny self-contained `lamb_lean_ir_v1` binary `.lkir` fixtures require no external corpus, Lean installation, or tooling beyond `lamb-kernel-v2` (or `lamb-kernel`).

| File | Size | Expected Result |
| --- | ---: | --- |
| `green_let_zeta_dep.lkir` | 1,122 B | Exit `0`, `"accepted": true`, `"has_sorry_ax": false` |
| `red_env_dup_const.lkir` | 197 B | Exit `1`, `"accepted": false`, `"error_kind": "already_declared"` |

```sh
# Build (or use ./scripts/install_v2.sh)
cargo build --release --manifest-path crates/lamb-kernel-host/Cargo.toml

# Accepted example (exit 0)
./crates/lamb-kernel-host/target/release/lamb-kernel-v2 check examples/green_let_zeta_dep.lkir

# Rejected duplicate-constant example (exit 1)
./crates/lamb-kernel-host/target/release/lamb-kernel-v2 check examples/red_env_dup_const.lkir

# Batch check both with cross-file dedup enabled
./crates/lamb-kernel-host/target/release/lamb-kernel-v2 batch --jobs 4 --dedup examples/green_let_zeta_dep.lkir examples/red_env_dup_const.lkir
```
