#!/usr/bin/env bash
# End-to-end replay script for M13 (Uniform-in-Degree & Explicit-Discriminant Number-Field
# Diophantine Laws, Lean v4.36.0).
#
# Required environment variables:
#   LEAN_PATH    Must include pinned Mathlib and built lsernau/abc-lean (Theorems.AbcNumberField,
#                Lib.Height.Absolute, Lib.Height.Combination).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d "${TMPDIR:-/tmp}/m13-uniform-number-field-replay.XXXXXXXX")
printf 'Writing .olean outputs to %s\n' "$out"
mkdir -p "$out/M13"

: "${LEAN_PATH:?Set LEAN_PATH with pinned Mathlib and built lsernau/abc-lean}"
export LEAN_PATH="$out:$LEAN_PATH"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lean --version

check_mod() {
  local mod="$1"
  printf 'Checking M13/%s.lean\n' "$mod"
  (cd "$here" && lean -j"$LEAN_NUM_THREADS" -R "$here" -o "$out/M13/$mod.olean" "M13/$mod.lean")
}

for unit in Statement NorthcottGap UniformDiophantine Audit; do
  check_mod "$unit"
done

printf 'Checking M13.lean\n'
(cd "$here" && lean -j"$LEAN_NUM_THREADS" -R "$here" -o "$out/M13.olean" "M13.lean")

printf '\nALL 4 M13 MODULES + ROOT + AXIOM AUDIT PASSED!\n'
