#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$SCRIPT_DIR/.."

echo "[1/10] Full build"
lake build

echo "[2/10] Generated umbrella imports"
python3 scripts/generate_imports.py --check

echo "[3/10] Incomplete-proof and trust audit"
python3 scripts/check_trust.py

echo "[4/10] Import DAG and layer boundaries"
python3 scripts/check_layers.py

echo "[5/10] Public theorem axiom audit"
python3 scripts/check_axioms.py

echo "[6/10] English-only project documentation"
python3 scripts/check_english_docs.py

echo "[7/10] Documentation links and declaration deep links"
python3 scripts/check_doc_links.py

echo "[8/10] Blueprint declaration existence (skipped on this branch)"
# The checkdecls dependency was dropped with the Lean v4.35.0-rc3 / module
# system port (no Boltzmann module imports it), and this Palomar branch is
# pruned to the Theorem 1 import closure, so blueprint/lean_decls still lists
# declarations from removed modules.  scripts/check_decls.py is kept unchanged
# for main; Palomar's Comparator run checks the submitted declarations.
echo "Skipped: checkdecls is not a dependency of the pruned Palomar branch."

echo "[9/10] Explicit trust-device compilation"
if [ -f Boltzmann/Examples.lean ]; then
  lake env lean Boltzmann/Examples.lean
else
  echo "No Boltzmann/Examples.lean yet; skipping the explicit examples target."
fi

echo "[10/10] Generated and dependency-file cleanliness"
if ! git diff --exit-code -- \
    lake-manifest.json Boltzmann.lean blueprint/lean_decls docs/PAPER_INDEX.md; then
  echo "A generated or dependency-lock file changed during verification."
  exit 1
fi

echo "All local verification checks passed."
