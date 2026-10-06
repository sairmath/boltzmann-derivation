#!/usr/bin/env python3
"""Generate or check the deterministic Boltzmann.lean umbrella module."""

import argparse
import difflib
from pathlib import Path
import sys
from typing import List


ROOT = Path(__file__).resolve().parents[1]
SOURCE_ROOT = ROOT / "Boltzmann"
OUTPUT = ROOT / "Boltzmann.lean"


def module_name(path: Path) -> str:
    return ".".join(path.relative_to(ROOT).with_suffix("").parts)


def source_modules() -> List[str]:
    return sorted(module_name(path) for path in SOURCE_ROOT.rglob("*.lean"))


MAX_LINES = 10000  # Palomar: every .lean file has at most 10,000 physical lines


def generated_text() -> str:
    """The umbrella in Lean's module system: `module`, then public imports."""
    modules = source_modules()
    if not modules:
        raise RuntimeError("no Lean modules found below %s" % SOURCE_ROOT)
    text = "module\n\n" + "".join("public import %s\n" % module for module in modules)
    if text.count("\n") > MAX_LINES:
        raise RuntimeError("umbrella would have %d lines (limit %d)" % (text.count("\n"), MAX_LINES))
    return text


def check(expected: str) -> int:
    actual = OUTPUT.read_text(encoding="utf-8") if OUTPUT.exists() else ""
    if actual == expected:
        print("Umbrella import check passed (%d modules)." % len(source_modules()))
        return 0

    print("ERROR: Boltzmann.lean is stale; run scripts/generate_imports.py.")
    diff = difflib.unified_diff(
        actual.splitlines(keepends=True),
        expected.splitlines(keepends=True),
        fromfile="Boltzmann.lean",
        tofile="Boltzmann.lean (generated)",
    )
    sys.stdout.writelines(diff)
    return 1


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--check",
        action="store_true",
        help="fail instead of writing when Boltzmann.lean is not up to date",
    )
    args = parser.parse_args()

    expected = generated_text()
    if args.check:
        return check(expected)

    OUTPUT.write_text(expected, encoding="utf-8")
    print("Wrote %s with %d imports." % (OUTPUT.relative_to(ROOT), len(source_modules())))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, RuntimeError) as error:
        print("ERROR: %s" % error)
        sys.exit(1)
