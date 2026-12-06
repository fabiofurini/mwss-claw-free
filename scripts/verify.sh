#!/usr/bin/env bash
# Re-verify every Lean proof of the companion formalization from scratch.
# Usage: ./scripts/verify.sh   (requires elan; see FORMALIZATION.md)
set -euo pipefail
cd "$(dirname "$0")/../lean"
if ! command -v lake >/dev/null 2>&1; then
  echo "lake not found. Install elan first (see FORMALIZATION.md)." >&2; exit 1
fi
echo "[1/4] Scanning the Lean sources for sorry, admit, axiom, native_decide, implemented_by, extern, unsafe, opaque, partial"
if grep -rnE '(^|[^[:alnum:]_])(sorry|admit|native_decide|implemented_by)([^[:alnum:]_]|$)|^[[:space:]]*axiom[[:space:]]|^[[:space:]]*(@\[[^]]*\][[:space:]]*)?((private|protected|noncomputable)[[:space:]]+)*(unsafe|opaque|partial)[[:space:]]|@\[extern' \
     --include='*.lean' --exclude-dir=.lake .; then
  echo "FAIL: forbidden construct found (see above)." >&2; exit 1
fi
echo "      none found"
echo "[2/4] Downloading precompiled mathlib (pinned in lake-manifest.json)"
lake exe cache get
echo "[3/4] Building all modules"
lake build
echo "[4/4] Auditing the axioms of every declaration"
out=$(lake env lean AxiomCheck.lean 2>&1)
echo "$out" | grep 'AXIOMCHECK' || { echo "$out" >&2; echo "FAIL: axiom audit did not run." >&2; exit 1; }
echo "$out" | grep -q 'bad_count=0' || { echo "FAIL: some declaration depends on a non-standard axiom." >&2; exit 1; }
echo
echo "OK: all modules build, and every declaration depends only on propext, Classical.choice and Quot.sound."
