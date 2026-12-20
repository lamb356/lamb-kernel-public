#!/usr/bin/env bash
# Portable installer for lamb-kernel v2.0 (works online by default on Linux & macOS).
# Tests staged binaries outside the checkout against examples/*.lkir before atomic rename.
set -euo pipefail

root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
prefix="${PREFIX:-$HOME/.local}"
dest="$prefix/bin"
with_pgo=0
with_workers=0
with_v1=0
default_symlink=1

while (($#)); do
    case "$1" in
        --with-pgo) with_pgo=1; shift ;;
        --with-workers) with_workers=1; shift ;;
        --with-v1) with_v1=1; shift ;;
        --no-default-symlink) default_symlink=0; shift ;;
        -h|--help)
            cat <<'EOF'
Usage: [PREFIX=~/.local] ./scripts/install_v2.sh [options]

Options:
  --with-pgo            Build PGO-optimized lamb-kernel-v2-pgo via scripts/build_pgo.sh
  --with-workers        Build native lamb-worker-v2-{4.32.2,4.34.0,4.35.0} (requires elan)
  --with-v1             Also build & install frozen v1.0 lamb-kernel-v1 and lamb-daemon-v1
  --no-default-symlink  Do not symlink PREFIX/bin/lamb-kernel -> lamb-kernel-v2
EOF
            exit 0 ;;
        *) echo "unknown option: $1" >&2; exit 2 ;;
    esac
done

if [[ -z ${CARGO_TARGET_DIR:-} ]]; then
    if [[ -d /dev/shm && -w /dev/shm ]]; then
        export CARGO_TARGET_DIR=/dev/shm/lamb-kernel-target
    else
        export CARGO_TARGET_DIR="$root/target"
    fi
fi
export CARGO_BUILD_JOBS="${CARGO_BUILD_JOBS:-4}" OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1

low_priority() {
    if command -v ionice >/dev/null 2>&1 && command -v nice >/dev/null 2>&1; then
        ionice -c 3 nice -n 15 "$@"
    elif command -v nice >/dev/null 2>&1; then
        nice -n 15 "$@"
    else
        "$@"
    fi
}

mkdir -p -- "$dest"
dest=$(cd -- "$dest" && pwd)
stage=$(mktemp -d -- "$dest/.lamb-v2-install.XXXXXXXX")
trap 'rm -rf -- "$stage"' EXIT

echo "Building lamb-kernel-v2 (CARGO_TARGET_DIR=$CARGO_TARGET_DIR)..."
if (( with_pgo )); then
    PGO_OUT="$stage/lamb-kernel-v2" "$root/scripts/build_pgo.sh"
else
    low_priority cargo build --locked --release \
        --manifest-path "$root/crates/lamb-kernel-host/Cargo.toml" --bin lamb-kernel-v2
    install -m 0755 "$CARGO_TARGET_DIR/release/lamb-kernel-v2" "$stage/lamb-kernel-v2"
fi

echo "Building lamb-daemon-v2..."
low_priority cargo build --locked --release \
    --manifest-path "$root/crates/lamb-daemon-fast/Cargo.toml" --bin lamb-daemon-v2
install -m 0755 "$CARGO_TARGET_DIR/release/lamb-daemon-v2" "$stage/lamb-daemon-v2"
install -m 0755 "$root/scripts/lamb-check" "$stage/lamb-check"

if (( with_workers )); then
    "$root/scripts/build_worker.sh" --out-dir "$stage"
fi

if (( with_v1 )); then
    echo "Building frozen v1.0 lamb-kernel-v1 and lamb-daemon-v1..."
    low_priority cargo build --locked --release --manifest-path "$root/Cargo.toml" --bin lamb-kernel
    low_priority cargo build --locked --release --manifest-path "$root/crates/lamb-daemon/Cargo.toml" --bin lamb-daemon
    install -m 0755 "$CARGO_TARGET_DIR/release/lamb-kernel" "$stage/lamb-kernel-v1"
    install -m 0755 "$CARGO_TARGET_DIR/release/lamb-daemon" "$stage/lamb-daemon-v1"
fi

# Verify staged binaries from outside the repo checkout.
(
    cd /tmp
    "$stage/lamb-kernel-v2" selftest >/dev/null
    "$stage/lamb-kernel-v2" check "$root/examples/green_let_zeta_dep.lkir" >/dev/null
    set +e
    "$stage/lamb-kernel-v2" check "$root/examples/red_env_dup_const.lkir" >/dev/null
    rc=$?
    set -e
    if (( rc != 1 )); then
        echo "Expected exit 1 on red_env_dup_const.lkir, got $rc" >&2
        exit 1
    fi
    "$stage/lamb-daemon-v2" --version >/dev/null
)

for f in lamb-kernel-v2 lamb-daemon-v2 lamb-check; do
    mv -f -- "$stage/$f" "$dest/$f"
    printf 'Installed %s\n' "$dest/$f"
done
if (( with_workers )); then
    for ver in 4.32.2 4.34.0 4.35.0; do
        mv -f -- "$stage/lamb-worker-v2-$ver" "$dest/lamb-worker-v2-$ver"
        printf 'Installed %s\n' "$dest/lamb-worker-v2-$ver"
    done
fi
if (( with_v1 )); then
    for f in lamb-kernel-v1 lamb-daemon-v1; do
        mv -f -- "$stage/$f" "$dest/$f"
        printf 'Installed %s\n' "$dest/$f"
    done
fi
if (( default_symlink )); then
    ln -sfn "lamb-kernel-v2" "$dest/lamb-kernel.new"
    mv -f -- "$dest/lamb-kernel.new" "$dest/lamb-kernel"
    printf 'Linked %s -> lamb-kernel-v2\n' "$dest/lamb-kernel"
fi
