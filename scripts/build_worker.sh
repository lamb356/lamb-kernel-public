#!/usr/bin/env bash
# Build native, version-specific workers without writing into any Lean project.
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")"/.. && pwd)
src="$here/crates/lamb-daemon-fast/src/Worker.lean"
if [[ -n ${CARGO_TARGET_DIR:-} ]]; then
  default_out="$CARGO_TARGET_DIR/release"
elif [[ -d /dev/shm && -w /dev/shm ]]; then
  default_out="/dev/shm/lamb-kernel-target/release"
else
  default_out="$here/target/release"
fi
out="$default_out"
low_priority() {
  if command -v ionice >/dev/null 2>&1 && command -v nice >/dev/null 2>&1; then
    ionice -c 3 nice -n 15 "$@"
  elif command -v nice >/dev/null 2>&1; then
    nice -n 15 "$@"
  else
    "$@"
  fi
}
versions=()
while (($#)); do
  case "$1" in
    --out-dir) out=${2:?missing output directory}; shift 2 ;;
    --version) versions+=("${2#v}"); shift 2 ;;
    -h|--help)
      echo 'Usage: scripts/build_worker.sh [--out-dir DIR] [--version 4.32.2|4.34.0|4.35.0]...'
      exit 0 ;;
    *) echo "unknown option: $1" >&2; exit 2 ;;
  esac
done
if ((! ${#versions[@]})); then versions=(4.32.2 4.34.0 4.35.0); fi
mkdir -p -- "$out"
out=$(cd -- "$out" && pwd)
work=$(mktemp -d "${TMPDIR:-$out}/.worker.XXXXXXXX")
work=$(cd -- "$work" && pwd)
trap 'rm -rf -- "$work"' EXIT
export TMPDIR="$work" OMP_NUM_THREADS=1 LEAN_NUM_THREADS=2
unset LEAN_PATH LEAN_SYSROOT
cd "$work"
read -r source_hash _ < <(sha256sum -- "$src")
sed "s/__LAMB_WORKER_SOURCE_SHA256__/$source_hash/" "$src" > Worker.source
src="$work/Worker.source"
for version in "${versions[@]}"; do
  case "$version" in
    4.32.2|4.34.0|4.35.0) ;;
    *) echo "unsupported Lean version: $version" >&2; exit 2 ;;
  esac
  export ELAN_TOOLCHAIN="leanprover/lean4:v$version"
  prefix=$(lean --print-prefix)
  worker="lamb-worker-v2-$version"
  # Lean 4.32 predates the explicit kernel maxRecDepth argument.
  if [[ "$version" == 4.32.2 ]]; then
    sed 's/let depth :=/let _depth :=/;s/addDeclCore hb depth decl none/addDeclCore hb decl none/' "$src" > Worker.lean
  elif [[ "$version" == 4.35.0 ]]; then
    sed 's/^import Lean.Server.InfoUtils$/import Lean.Elab.InfoTree.Util/' "$src" > Worker.lean
  else
    cp -- "$src" Worker.lean
  fi
  low_priority "$prefix/bin/lean" -j2 -c Worker.c Worker.lean
  low_priority "$prefix/bin/leanc" -O2 -o "$worker" -leanshared Worker.c \
    -lleanshared -Wl,-rpath,"$prefix/lib/lean"
  greeting=$(LEAN_SYSROOT="$prefix" "./$worker" </dev/null)
  [[ "$greeting" == *\"lean_version\":\""$version"\"* ]] || { echo "$greeting" >&2; exit 1; }
  [[ "$greeting" == *\"worker_source\":\""$source_hash"\"* ]] || { echo "$greeting" >&2; exit 1; }
  mv -f -- "$worker" "$out/$worker"
  sha256sum -- "$out/$worker"
done
