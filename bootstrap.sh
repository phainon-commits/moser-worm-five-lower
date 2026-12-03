#!/usr/bin/env bash
set -euo pipefail
root="$(cd "$(dirname "$0")" && pwd)"
work="$(realpath -m "${1:-../cloud-work}")"
stage="$2"
shift 2
deps="$work/dependencies"
mkdir -p "$deps"
cp "$root/lean-toolchain" "$root/lakefile.toml" "$deps/"
export ELAN_HOME="$work/elan"
export PATH="$ELAN_HOME/bin:$PATH"
export PYTHONDONTWRITEBYTECODE=1
export MATHLIB_NO_CACHE_ON_UPDATE=1
export MATHLIB_CACHE_DIR="$work/mathlib-cache"
export TMPDIR="$work/tmp"
mkdir -p "$TMPDIR"
if ! command -v elan >/dev/null; then
  curl --fail --silent --show-error --location \
    https://github.com/leanprover/elan/releases/download/v4.1.2/elan-x86_64-unknown-linux-gnu.tar.gz \
    -o "$TMPDIR/elan-init.tar.gz"
  tar -xzf "$TMPDIR/elan-init.tar.gz" -C "$TMPDIR" elan-init
  "$TMPDIR/elan-init" -y --default-toolchain none --no-modify-path
fi
(
  cd "$deps"
  elan toolchain install "$(cat lean-toolchain)"
  lake --keep-toolchain update
  actual="$(git -C .lake/packages/mathlib rev-parse HEAD)"
  read -r expected < "$root/mathlib-rev"
  if [[ "$actual" != "$expected" ]] || ! cmp -s lean-toolchain .lake/packages/mathlib/lean-toolchain; then
    printf '%s\n' 'Mathlib checkout or Lean pin mismatch' >&2
    exit 1
  fi
  lean --version
  lake --version
  printf 'mathlib %s\n' "$actual"
  python3 -B "$root/replay.py" externals --root "$root" --manifest "$root/build-manifest.json" > "$work/externals.txt"
  # Request only the imported Mathlib modules. mathlib-cache resolves their dependencies.
  mapfile -t mathlib < <(grep -E '^Mathlib(\.|$)' "$work/externals.txt" || true)
  if (( ${#mathlib[@]} )); then
    lake exe cache get "${mathlib[@]}"
  fi
  # Core imports are in the toolchain. Lake builds remaining external direct imports if needed.
  while IFS= read -r ext; do
    case "$ext" in Lean|Lean.*|Init|Init.*|Std|Std.*|Lake|Lake.*|LeanChecker|LeanChecker.*|Mathlib|Mathlib.*) ;;
      *) lake build "+$ext:olean" ;;
    esac
  done < "$work/externals.txt"
  lake env python3 -B "$root/replay.py" --stage "$stage" --root "$root" \
    --manifest "$root/build-manifest.json" "$@"
)
