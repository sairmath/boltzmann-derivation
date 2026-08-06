#!/usr/bin/env python3
"""Run checkdecls on a normalized, nonempty declaration list."""

from pathlib import Path
import subprocess
import sys
import tempfile
from typing import List


ROOT = Path(__file__).resolve().parents[1]
DECLARATIONS = ROOT / "blueprint" / "lean_decls"


def main() -> int:
    raw_lines = DECLARATIONS.read_text(encoding="utf-8").splitlines()
    declarations: List[str] = [line.strip() for line in raw_lines if line.strip()]
    if not declarations:
        print("ERROR: blueprint/lean_decls contains no declarations.")
        return 1

    duplicates = sorted(
        declaration
        for declaration in set(declarations)
        if declarations.count(declaration) > 1
    )
    if duplicates:
        print("ERROR: duplicate blueprint declarations: %s" % ", ".join(duplicates))
        return 1

    with tempfile.TemporaryDirectory(prefix="boltzmann-checkdecls-") as directory:
        normalized = Path(directory) / "lean_decls"
        normalized.write_text("\n".join(declarations) + "\n", encoding="utf-8")
        process = subprocess.run(
            ["lake", "exe", "checkdecls", str(normalized)], cwd=str(ROOT)
        )
    if process.returncode != 0:
        return process.returncode

    print("Blueprint declaration check passed (%d declarations)." % len(declarations))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, UnicodeError) as error:
        print("ERROR: %s" % error)
        sys.exit(1)
