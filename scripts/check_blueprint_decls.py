#!/usr/bin/env python3
"""Check that every name cited by the web blueprint is declared in a tracked Lean file.

The web blueprint lives in ``website/blueprint/src``; plasTeX writes the names
it cites to ``website/blueprint/lean_decls``. (``blueprint/lean_decls`` is a
different file: the declaration registry that ``scripts/check_decls.py``
uses.) This is a source-level check that needs no Lean build: for each fully
qualified name it searches the tracked sources for the last name component
and resolves the enclosing namespaces with the parser of
``check_doc_links.py``.

It also checks that the blueprint source cites exactly the names listed in
``website/blueprint/lean_decls``.

Option: ``--emit-json FILE`` writes the map name -> ``path#Lline`` used by the
web blueprint's declaration links.
"""
from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_doc_links import ROOT, lean_declarations  # noqa: E402

BLUEPRINT = ROOT / "website" / "blueprint"
DECLS = BLUEPRINT / "lean_decls"
CHAPTERS = BLUEPRINT / "src" / "chapter"
LEAN_MACRO = re.compile(r"\\lean\{([^}]*)\}")


def blueprint_names() -> set[str]:
    names: set[str] = set()
    for tex in sorted(CHAPTERS.glob("*.tex")):
        for match in LEAN_MACRO.finditer(tex.read_text(encoding="utf-8")):
            names.update(n.strip() for n in match.group(1).split(",") if n.strip())
    return names


def candidates(short: str) -> list[Path]:
    result = subprocess.run(
        ["git", "grep", "-l", "-w", "-F", short, "--", "*.lean"],
        cwd=ROOT, capture_output=True, text=True,
    )
    return [ROOT / line for line in result.stdout.split()]


def declared(path: Path) -> dict[str, int]:
    """Map each declared name of ``path`` to its first line."""
    names: dict[str, int] = {}
    for line, name in sorted(lean_declarations(path).items()):
        names.setdefault(name, line)
    return names


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--emit-json", type=Path)
    args = parser.parse_args()
    sources: dict[str, str] = {}
    # plasTeX writes one line per citation, so a name cited by two nodes
    # appears twice; only the set of names matters here.
    listed = list(dict.fromkeys(
        line.strip() for line in DECLS.read_text(encoding="utf-8").splitlines() if line.strip()
    ))
    errors: list[str] = []
    cited = blueprint_names()
    for name in sorted(cited - set(listed)):
        errors.append(f"cited in the blueprint but missing from lean_decls: {name}")
    for name in sorted(set(listed) - cited):
        errors.append(f"listed in lean_decls but not cited in the blueprint: {name}")
    cache: dict[Path, dict[str, int]] = {}
    for name in listed:
        found = False
        for path in candidates(name.rsplit(".", 1)[-1]):
            declarations = cache.setdefault(path, declared(path))
            if name in declarations:
                found = True
                sources[name] = f"{path.relative_to(ROOT).as_posix()}#L{declarations[name]}"
                break
        if not found:
            errors.append(f"not declared in any tracked Lean file: {name}")
    if errors:
        for error in errors:
            print(f"ERROR: {error}")
        print(f"blueprint declarations: FAIL ({len(errors)} errors)")
        return 1
    if args.emit_json is not None:
        args.emit_json.parent.mkdir(parents=True, exist_ok=True)
        args.emit_json.write_text(json.dumps(sources, indent=1, sort_keys=True) + "\n")
    print(f"blueprint declarations: PASS ({len(listed)} names, all declared in tracked sources)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
