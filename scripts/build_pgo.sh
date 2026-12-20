#!/usr/bin/env bash
# Profile-guided release build for lamb-kernel-v2.
# Pass any list of valid .lkir training files as arguments; with no arguments,
# trains on the checked-in examples/green_let_zeta_dep.lkir fixture.
# Set PGO_JOBS=16 to train wider, LLVM_PROFDATA to specify a custom
# llvm-profdata binary, and PGO_OUT to override the output path.
set -euo pipefail

root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
manifest="$root/crates/lamb-kernel-host/Cargo.toml"
if [[ -z ${CARGO_TARGET_DIR:-} ]]; then
    if [[ -d /dev/shm && -w /dev/shm ]]; then
        export CARGO_TARGET_DIR=/dev/shm/lamb-kernel-target
    else
        export CARGO_TARGET_DIR="$root/target"
    fi
fi
export CARGO_BUILD_JOBS="${CARGO_BUILD_JOBS:-4}" OMP_NUM_THREADS=1 CARGO_INCREMENTAL=0
export CARGO_PROFILE_RELEASE_LTO=fat CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1
export RUSTC_WRAPPER=
mkdir -p -- "$CARGO_TARGET_DIR"
work=$(mktemp -d "$(cd "$CARGO_TARGET_DIR" && pwd)/lamb-pgo.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT

low_priority() {
    if command -v ionice >/dev/null 2>&1 && command -v nice >/dev/null 2>&1; then
        ionice -c 3 nice -n 15 "$@"
    elif command -v nice >/dev/null 2>&1; then
        nice -n 15 "$@"
    else
        "$@"
    fi
}

pgo_jobs="${PGO_JOBS:-8}"
training=("$@")
if (( ${#training[@]} == 0 )); then
    training=("$root/examples/green_let_zeta_dep.lkir")
fi
for input in "${training[@]}"; do
    [[ -f $input && ! -L $input ]] || { echo "Invalid training input: $input" >&2; exit 2; }
done

host=$(rustc -vV | awk '/^host:/ {print $2}')
llvm=$(rustc -vV | awk -F'[ .]' '/^LLVM version:/ {print $3}')
sysroot=$(rustc --print sysroot)

profdata="${LLVM_PROFDATA:-}"
if [[ -z $profdata ]]; then
    for cand in \
        "$sysroot/lib/rustlib/$host/bin/llvm-profdata" \
        "$(command -v llvm-profdata 2>/dev/null || true)"; do
        if [[ -n $cand && -x $cand ]]; then
            profdata="$cand"
            break
        fi
    done
fi
if [[ -z $profdata ]] || ! "$profdata" --version | grep -q "LLVM version $llvm\."; then
    echo "Need LLVM $llvm llvm-profdata. Install: rustup component add llvm-tools-preview (or set LLVM_PROFDATA)." >&2
    exit 2
fi

mkdir "$work/raw"

run_workloads() {
    local bin="$1" mode="$2"
    low_priority "$bin" batch --jobs "$pgo_jobs" --arena-words 16777216 --format bin "${training[@]}" >"$work/batch.$mode.json"
    low_priority "$bin" check --jobs 4 --arena-words 16777216 --format bin "${training[0]}" >"$work/check.$mode.json"
}

build_host() {
    RUSTFLAGS="-Ctarget-cpu=native -C$1" low_priority cargo build --locked --release \
        --manifest-path "$manifest" --bin lamb-kernel-v2 --target "$host"
}

bin="$CARGO_TARGET_DIR/$host/release/lamb-kernel-v2"
build_host "profile-generate=$work/raw"
export LLVM_PROFILE_FILE="$work/raw/%m-%p.profraw"
low_priority "$bin" selftest >/dev/null
run_workloads "$bin" ref
unset LLVM_PROFILE_FILE
"$profdata" merge -o "$work/merged.profdata" "$work"/raw/*.profraw
build_host "profile-use=$work/merged.profdata"
run_workloads "$bin" pgo
for ref in "$work"/*.ref.json; do
    pgo="${ref%.ref.json}.pgo.json"
    cmp -s -- "$ref" "$pgo" || { echo "PGO output mismatch for $(basename "$ref")" >&2; exit 1; }
done
low_priority "$bin" selftest >/dev/null
out=${PGO_OUT:-"$CARGO_TARGET_DIR/release/lamb-kernel-v2-pgo"}
mkdir -p -- "$(dirname -- "$out")"
install -m 755 -- "$bin" "$out"
sha256sum -- "$out"
