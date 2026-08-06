#!/usr/bin/env python3
"""Reject incomplete proofs and trust-expanding commands in project Lean code."""

from pathlib import Path
import re
import sys
from typing import List, Tuple


ROOT = Path(__file__).resolve().parents[1]
SOURCE_ROOT = ROOT / "Boltzmann"
FORBIDDEN = (
    "admit",
    "axiom",
    "implemented_by",
    "native_decide",
    "partial",
    "sorry",
    "unsafe",
)
FORBIDDEN_PATTERN = re.compile(
    r"\b(?:%s)\b" % "|".join(re.escape(word) for word in FORBIDDEN)
)


def lean_files() -> List[Path]:
    paths = sorted(SOURCE_ROOT.rglob("*.lean"))
    umbrella = ROOT / "Boltzmann.lean"
    if umbrella.exists():
        paths.append(umbrella)
    return paths


def strip_comments_and_strings(text: str) -> str:
    """Replace comments and strings with spaces while preserving newlines."""

    output: List[str] = []
    index = 0
    block_depth = 0
    in_line_comment = False
    in_string = False

    while index < len(text):
        current = text[index]
        following = text[index + 1] if index + 1 < len(text) else ""

        if in_line_comment:
            if current == "\n":
                in_line_comment = False
                output.append("\n")
            else:
                output.append(" ")
            index += 1
            continue

        if block_depth > 0:
            if current == "/" and following == "-":
                output.extend((" ", " "))
                block_depth += 1
                index += 2
            elif current == "-" and following == "/":
                output.extend((" ", " "))
                block_depth -= 1
                index += 2
            else:
                output.append("\n" if current == "\n" else " ")
                index += 1
            continue

        if in_string:
            if current == "\\" and following:
                output.extend((" ", "\n" if following == "\n" else " "))
                index += 2
            elif current == '"':
                output.append(" ")
                in_string = False
                index += 1
            else:
                output.append("\n" if current == "\n" else " ")
                index += 1
            continue

        if current == "-" and following == "-":
            output.extend((" ", " "))
            in_line_comment = True
            index += 2
        elif current == "/" and following == "-":
            output.extend((" ", " "))
            block_depth = 1
            index += 2
        elif current == '"':
            output.append(" ")
            in_string = True
            index += 1
        else:
            output.append(current)
            index += 1

    return "".join(output)


def violations(path: Path) -> List[Tuple[int, str]]:
    text = path.read_text(encoding="utf-8")
    stripped = strip_comments_and_strings(text)
    results: List[Tuple[int, str]] = []
    for match in FORBIDDEN_PATTERN.finditer(stripped):
        line_number = stripped.count("\n", 0, match.start()) + 1
        results.append((line_number, match.group(0)))
    return results


def main() -> int:
    paths = lean_files()
    failures: List[str] = []
    for path in paths:
        for line_number, token in violations(path):
            failures.append(
                "%s:%d: forbidden token `%s`"
                % (path.relative_to(ROOT), line_number, token)
            )

    if failures:
        for failure in failures:
            print("ERROR: " + failure)
        print("Trust audit failed with %d violation(s)." % len(failures))
        return 1

    print("Trust audit passed (%d Lean files)." % len(paths))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except OSError as error:
        print("ERROR: %s" % error)
        sys.exit(1)
