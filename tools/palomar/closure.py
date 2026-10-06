#!/usr/bin/env python3
"""Boltzmann import closure of a module, and the tracked Lean files outside it.

Usage::

    python3 tools/palomar/closure.py                      # Theorem 1 closure summary
    python3 tools/palomar/closure.py --module Boltzmann.X  # another root
    python3 tools/palomar/closure.py --list-closure        # closure in build order
    python3 tools/palomar/closure.py --list-outside        # tracked .lean files outside
    python3 tools/palomar/closure.py --json out.json       # everything, machine readable

Only ``Boltzmann``-rooted imports are followed; Mathlib and Lean core are
external.  Imports are read from the file header only (see leanheader.py).
"""

import argparse
import json
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from leanheader import (ROOT, closure, depths, import_graph, module_name,  # noqa: E402
                        topological_order)

DEFAULT_TARGET = "Boltzmann.Main.TheoremOneClassicalHolds"


def tracked_lean_files(root: Path):
    out = subprocess.run(["git", "ls-files", "-z", "--", "*.lean"], cwd=str(root),
                         check=True, capture_output=True).stdout.decode()
    return sorted(p for p in out.split("\0") if p)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--module", default=DEFAULT_TARGET)
    parser.add_argument("--list-closure", action="store_true",
                        help="print the closure in topological (build) order")
    parser.add_argument("--list-outside", action="store_true",
                        help="print tracked .lean files outside the closure")
    parser.add_argument("--json", type=Path, help="write a JSON summary here")
    args = parser.parse_args()

    graph = import_graph(ROOT)
    members = closure(graph, args.module)
    order = topological_order(graph, members)
    depth = depths(graph, order)
    member_files = {str(Path(*m.split(".")).with_suffix(".lean")) for m in members}
    tracked = tracked_lean_files(ROOT)
    outside = [path for path in tracked if path not in member_files]
    untracked_members = sorted(member_files - set(tracked))

    if args.list_closure:
        print("\n".join(order))
    elif args.list_outside:
        print("\n".join(outside))
    else:
        longest = max(depth.values())
        print("target: %s" % args.module)
        print("Boltzmann modules in closure: %d" % len(members))
        print("longest import chain (modules): %d" % longest)
        print("local modules in graph: %d" % len(graph))
        print("tracked .lean files: %d (outside closure: %d)" % (len(tracked), len(outside)))
        if untracked_members:
            print("WARNING: untracked closure members: %s" % untracked_members[:20])
        by_dir = {}
        for path in outside:
            top = "/".join(path.split("/")[:2]) if path.startswith("Boltzmann/") else path
            by_dir[top] = by_dir.get(top, 0) + 1
        print("outside closure by directory:")
        for key in sorted(by_dir):
            print("  %-40s %d" % (key, by_dir[key]))
    if args.json:
        args.json.write_text(json.dumps({
            "target": args.module,
            "closure_build_order": order,
            "depth": depth,
            "outside_tracked_files": outside,
        }, indent=1) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
