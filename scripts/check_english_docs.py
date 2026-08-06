#!/usr/bin/env python3
"""Reject CJK characters in project Markdown documentation."""

from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
CJK = re.compile(
    r"[\u3400-\u4dbf\u4e00-\u9fff\uf900-\ufaff"
    r"\u3040-\u30ff\uac00-\ud7af]"
)

paths = [ROOT / "README.md", ROOT / "BLUEPRINT.md"]
paths.extend(sorted((ROOT / "docs").rglob("*.md")))

failures: list[str] = []
for path in paths:
    for line_number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        if CJK.search(line):
            failures.append(f"{path.relative_to(ROOT)}:{line_number}:{line}")

if failures:
    print("CJK characters found in English-only documentation:")
    print("\n".join(failures))
    sys.exit(1)

print(f"English-documentation check passed ({len(paths)} files).")

