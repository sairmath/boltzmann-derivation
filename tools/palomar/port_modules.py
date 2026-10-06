#!/usr/bin/env python3
"""Mechanically port Boltzmann sources to Lean's module system.

For every ``.lean`` file below ``Boltzmann/`` and for ``Boltzmann.lean``:

1. insert ``module`` as the first non-comment line (ordinary leading comments
   stay in front of it);
2. turn every header ``import X`` into ``public import X`` (imports that already
   carry ``public``/``private``/``meta`` are left alone);
3. insert ``@[expose] public section`` after the imports and the leading module
   doc ``/-! ... -/`` when that doc directly follows the imports (only
   whitespace or ordinary comments in between), otherwise right after the last
   import.  Files with nothing after their imports (the umbrella) get no
   section.  Everything else is left untouched.

The transformation is idempotent: a file whose header already starts with
``module`` is skipped.  ``--dry-run`` (the default) prints a unified diff,
``--apply`` edits in place.  Anomalies (``prelude``, a command such as
``set_option`` before the imports, files without imports) are reported and
such files are left unchanged.

Usage::

    python3 tools/palomar/port_modules.py --dry-run [--limit 5] [paths...]
    python3 tools/palomar/port_modules.py --apply [paths...]
"""

import argparse
import difflib
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from leanheader import ROOT, doc_comment_end, parse_header, source_files  # noqa: E402

SECTION = "@[expose] public section"


class Anomaly(Exception):
    pass


def port_text(text: str) -> str:
    """Return the ported text (unchanged if already ported)."""
    header = parse_header(text)
    if header.has_module:
        return text
    if header.has_prelude:
        raise Anomaly("uses `prelude`")
    if not header.imports:
        rest = text[header.end:].lstrip()
        first = rest.split("\n", 1)[0][:60]
        raise Anomaly("no header imports (first token: %r)" % first)

    out = []
    # 1. leading ordinary comments stay first; then `module`.
    out.append(text[:header.leading_end])
    out.append("module\n\n")
    # 2. the import region, with `import X` -> `public import X`.
    cursor = header.leading_end
    for start, end, _name, raw in header.imports:
        out.append(text[cursor:start])
        if raw.startswith("import"):
            out.append("public " + raw)
        else:
            out.append(raw)
        cursor = end
    last_import_end = header.imports[-1][1]
    assert cursor == last_import_end

    # 3. where does `@[expose] public section` go?
    rest_start = header.end  # first token after imports and trivia
    if rest_start >= len(text) or not text[rest_start:].strip():
        # nothing but imports (umbrella module): no section.
        out.append(text[last_import_end:])
        return "".join(out)
    if text.startswith("/-!", rest_start):
        insert_at = doc_comment_end(text, rest_start)
    else:
        insert_at = last_import_end
    out.append(text[last_import_end:insert_at])
    following = text[insert_at:]
    if following.startswith("\n"):
        out.append("\n\n" + SECTION)
        out.append(following)
    else:
        # something on the same line after `-/` (or after the import): break it.
        out.append("\n\n" + SECTION + "\n\n")
        out.append(following.lstrip(" \t"))
    return "".join(out)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--dry-run", action="store_true", help="print a unified diff (default)")
    mode.add_argument("--apply", action="store_true", help="edit files in place")
    parser.add_argument("--limit", type=int, default=0,
                        help="dry run: print at most this many file diffs (0 = all)")
    parser.add_argument("paths", nargs="*", type=Path)
    args = parser.parse_args()

    paths = [p.resolve() for p in args.paths] if args.paths else source_files(ROOT)
    changed = unchanged = 0
    anomalies = []
    printed = 0
    for path in paths:
        text = path.read_text(encoding="utf-8")
        try:
            new = port_text(text)
        except (Anomaly, ValueError) as error:
            anomalies.append((path, str(error)))
            continue
        if new == text:
            unchanged += 1
            continue
        changed += 1
        if args.apply:
            path.write_text(new, encoding="utf-8")
        elif not args.limit or printed < args.limit:
            rel = path.relative_to(ROOT)
            sys.stdout.writelines(difflib.unified_diff(
                text.splitlines(keepends=True), new.splitlines(keepends=True),
                fromfile="a/%s" % rel, tofile="b/%s" % rel))
            printed += 1
    verb = "ported" if args.apply else "would port"
    print("%s %d file(s); %d already ported/unchanged; %d anomalies"
          % (verb, changed, unchanged, len(anomalies)), file=sys.stderr)
    for path, why in anomalies:
        print("ANOMALY %s: %s" % (path.relative_to(ROOT), why), file=sys.stderr)
    return 1 if anomalies else 0


if __name__ == "__main__":
    sys.exit(main())
