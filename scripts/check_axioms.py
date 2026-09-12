#!/usr/bin/env python3
"""Strictly compile the tracked audit and reject nonstandard theorem axioms."""

from pathlib import Path
import re
import subprocess
import sys
from typing import Dict, List, Set


ROOT = Path(__file__).resolve().parents[1]
AUDIT = ROOT / "scripts" / "AxiomAudit.lean"
PRINT_AXIOMS = re.compile(r"^\s*#print\s+axioms\s+(\S+)\s*$", re.MULTILINE)
RESULT = re.compile(
    # Lean identifiers may contain apostrophes (for example LayerBounds.ext').
    # Match the closing quote by its following status, not the first quote.
    r"'([^\r\n]+)'\s+depends on axioms:\s*\[([^\]]*)\]"
    r"|'([^\r\n]+)'\s+does not depend on any axioms",
    re.DOTALL,
)
ALLOWED_AXIOMS = {"Classical.choice", "Quot.sound", "propext"}


def main() -> int:
    audit_text = AUDIT.read_text(encoding="utf-8")
    expected = PRINT_AXIOMS.findall(audit_text)
    if not expected:
        print("ERROR: scripts/AxiomAudit.lean contains no #print axioms commands.")
        return 1

    process = subprocess.run(
        [
            "lake", "env", "lean", "--trust=0", "-DwarningAsError=true",
            "-DautoImplicit=false", str(AUDIT.relative_to(ROOT)),
        ],
        cwd=str(ROOT),
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        universal_newlines=True,
    )
    output = process.stdout
    if process.returncode != 0:
        print(output, end="" if output.endswith("\n") else "\n")
        print("ERROR: the tracked axiom audit did not compile.")
        return process.returncode

    results: Dict[str, Set[str]] = {}
    for match in RESULT.finditer(output):
        declaration = match.group(1) or match.group(3)
        raw_axioms = match.group(2)
        axioms: Set[str] = set()
        if raw_axioms is not None:
            axioms = {
                entry.strip()
                for entry in raw_axioms.replace("\n", " ").split(",")
                if entry.strip()
            }
        results[declaration] = axioms

    failures: List[str] = []
    for declaration in expected:
        if declaration not in results:
            failures.append("no #print axioms result for %s" % declaration)
            continue
        unexpected = sorted(results[declaration] - ALLOWED_AXIOMS)
        if unexpected:
            failures.append(
                "%s depends on forbidden axioms: %s"
                % (declaration, ", ".join(unexpected))
            )

    extra = sorted(set(results) - set(expected))
    if extra:
        failures.append("unexpected audit results: %s" % ", ".join(extra))

    if failures:
        print(output, end="" if output.endswith("\n") else "\n")
        for failure in failures:
            print("ERROR: " + failure)
        return 1

    used_axioms = sorted(set().union(*(results[name] for name in expected)))
    summary = ", ".join(used_axioms) if used_axioms else "none"
    print(
        "Axiom audit passed (%d declarations; permitted axioms used: %s)."
        % (len(expected), summary)
    )
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, UnicodeError) as error:
        print("ERROR: %s" % error)
        sys.exit(1)
