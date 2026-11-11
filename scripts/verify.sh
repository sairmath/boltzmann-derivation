#!/usr/bin/env bash
# Repository gate.
#
# Usage: bash scripts/verify.sh [--source-only]
#
#   default        build every module with Lake, then run every check;
#   --source-only  run only the checks that need no build objects (the build,
#                  the axiom audit, the declaration registry and the examples
#                  are reported as skipped).
set -euo pipefail

SCRIPT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$SCRIPT_DIR/.."

SOURCE_ONLY=0
if [ "${1:-}" = "--source-only" ]; then
  SOURCE_ONLY=1
elif [ -n "${1:-}" ]; then
  echo "usage: bash scripts/verify.sh [--source-only]" >&2
  exit 2
fi

echo "[1/10] Full build"
if [ "$SOURCE_ONLY" = 1 ]; then
  echo "SKIP (--source-only)"
else
  lake build
fi

echo "[2/10] Generated umbrella imports"
python3 scripts/generate_imports.py --check

echo "[3/10] Incomplete-proof and trust audit"
python3 scripts/check_trust.py

echo "[4/10] Import DAG and layer boundaries"
python3 scripts/check_layers.py

echo "[5/10] Public theorem axiom audit"
if [ "$SOURCE_ONLY" = 1 ]; then
  echo "SKIP (--source-only)"
else
  python3 scripts/check_axioms.py
fi

echo "[6/10] English-only project documentation"
python3 scripts/check_english_docs.py

echo "[7/10] Documentation links and declaration deep links"
python3 scripts/check_doc_links.py

echo "[8/10] Blueprint declaration existence"
if [ "$SOURCE_ONLY" = 1 ]; then
  echo "SKIP (--source-only)"
else
  python3 scripts/check_decls.py
fi

echo "[9/10] Reader entry point and explicit trust-device compilation"
if [ "$SOURCE_ONLY" = 1 ]; then
  echo "SKIP (--source-only)"
else
  lake env lean Verify.lean > /dev/null
  echo "Verify.lean elaborates."
  if [ -f Boltzmann/Examples.lean ]; then
    lake env lean Boltzmann/Examples.lean
  else
    echo "No Boltzmann/Examples.lean yet; skipping the explicit examples target."
  fi
fi

echo "[10/10] Generated and dependency-file cleanliness"
if ! git diff --exit-code -- \
    lake-manifest.json Boltzmann.lean blueprint/lean_decls docs/PAPER_INDEX.md; then
  echo "A generated or dependency-lock file changed during verification."
  exit 1
fi

if [ "$SOURCE_ONLY" = 1 ]; then
  echo "All source checks passed (the build and the Lean checks were skipped)."
else
  echo "All local verification checks passed."
fi
