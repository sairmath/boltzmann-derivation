#!/usr/bin/env python3
"""Classify build errors and apply the mechanical fixes they suggest.

Reads the latest failing log of each module (from build_manifest.jsonl, or the
logs given on the command line), splits it into Lean messages and classifies
each one:

* ``deprecated``      `X` has been deprecated: Use `Y` instead     -> rename at the position
* ``deprecated-import`` 'M' has been deprecated: ... import N       -> replace the import
* ``private-in-public`` private declaration `X` would need to be public -> drop `private` on X
* ``linter-haveI``    `have`/`let` preferred over `haveI`/`letI`    -> drop the `I`
* ``sorry-cascade``   "declaration uses `sorry`" (follows other errors)
* ``other``           everything else (manual fix)

``--apply`` edits the sources; the default only prints the plan and a summary.
Only messages whose source text matches what the message names are edited.
"""

import argparse
import collections
import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from leanheader import ROOT  # noqa: E402

TOOLS = Path(__file__).resolve().parent
MANIFEST = TOOLS / "build_manifest.jsonl"
HEADER = re.compile(r"^(?P<file>[^\s:]+\.lean):(?P<line>\d+):(?P<col>\d+): "
                    r"(?P<sev>error|warning|info)(?:\((?P<code>[^)]*)\))?:[ ]?(?P<first>.*)$")
TIME_TAIL = re.compile(r"^\s+[0-9.]+ real\s")
TOKEN = re.compile(r"[^\s()\[\]{},;⟨⟩@$|\"`←]+")
DEPRECATED = re.compile(r"`(?P<old>[^`]+)` has been deprecated(?:: [Uu]se `(?P<new>[^`]+)` instead)?")
DEPRECATED_IMPORT = re.compile(r"'(?P<old>[^']+)' has been deprecated: please replace this import by\s+"
                               r"(?P<imports>(?:import \S+\s*)+)")
PRIVATE = re.compile(r"A private declaration `(?P<name>[^`]+)` \(from the current module\) exists")
LINTER_I = re.compile(r"so `(?P<good>have|let)` is preferred over `(?P<bad>haveI|letI)`")


def messages(log_text):
    out = []
    current = None
    for line in log_text.splitlines():
        if TIME_TAIL.match(line):
            break
        m = HEADER.match(line)
        if m:
            current = dict(m.groupdict(), body=[m.group("first")])
            current["line"] = int(current["line"])
            current["col"] = int(current["col"])
            out.append(current)
        elif current is not None:
            current["body"].append(line)
    for message in out:
        message["text"] = "\n".join(message.pop("body")).strip()
    return out


def classify(message):
    text = message["text"]
    if DEPRECATED_IMPORT.search(text):
        return "deprecated-import"
    if PRIVATE.search(text):
        return "private-in-public"
    if LINTER_I.search(text):
        return "linter-haveI"
    if DEPRECATED.search(text) and message["sev"] == "error":
        return "deprecated" if DEPRECATED.search(text).group("new") else "deprecated-no-replacement"
    if text.startswith("declaration uses `sorry`"):
        return "sorry-cascade"
    if "timeout at `typeclass`" in text:
        return "tc-timeout"
    if text.startswith("failed to synthesize instance of type class"):
        return "tc-failed"
    return "other"


def split_name(name):
    return name.split(".")


def rename_token(token, old, new):
    """Return the replacement for ``token`` (an occurrence of ``old``) or None."""
    if token == old:
        return new
    old_parts, new_parts, tok_parts = split_name(old), split_name(new), split_name(token)
    if old.endswith("." + token):  # namespace opened at the use site
        k = len(tok_parts)
        if old_parts[:-k] == new_parts[:-k] if len(new_parts) > k else False:
            return ".".join(new_parts[-k:])
        return new
    if tok_parts[-1] == old_parts[-1] and len(tok_parts) > 1:  # dot notation `h.old`
        if old_parts[:-1] == new_parts[:-1]:
            return ".".join(tok_parts[:-1] + [new_parts[-1]])
    if old_parts[-1] in tok_parts and old_parts[:-1] == new_parts[:-1]:
        # generalized field notation inside a chain, e.g. `hf.restrict.mul_const`
        k = tok_parts.index(old_parts[-1])
        return ".".join(tok_parts[:k] + [new_parts[-1]] + tok_parts[k + 1:])
    return None


DECL_KW = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec|partial|unsafe)\s+)*"
                     r"(?:theorem|lemma|def|abbrev|instance|example|structure|inductive|class)\b")
TC_OPTION = re.compile(r"^set_option synthInstance\.maxHeartbeats (\d+) in$")
SIZE_OPTION = re.compile(r"^set_option synthInstance\.maxSize (\d+) in$")


def add_local_option(lines, start, regex, name, first, cap, notes):
    """Insert `set_option name first in` above line `start`, or double an existing one.

    Options already stacked above the declaration are searched too."""
    k = start - 1
    while k >= 0 and lines[k].startswith("set_option ") and lines[k].endswith(" in"):
        m = regex.match(lines[k])
        if m:
            value = min(int(m.group(1)) * 2, cap)
            lines[k] = "set_option %s %d in" % (name, value)
            notes.append("line %d: %s raised to %d" % (k + 1, name, value))
            return
        k -= 1
    lines.insert(start, "set_option %s %d in" % (name, first))
    notes.append("line %d: set_option %s %d in" % (start + 1, name, first))


def declaration_start(lines, index):
    """First line (docstring/attribute included) of the declaration containing `index`."""
    i = index
    while i >= 0 and not DECL_KW.match(lines[i]):
        i -= 1
    if i < 0:
        return None
    j = i - 1
    while j >= 0 and lines[j].lstrip().startswith("@["):
        j -= 1
    if j >= 0 and lines[j].rstrip().endswith("-/"):
        while j >= 0 and not lines[j].lstrip().startswith("/--"):
            j -= 1
        return j
    return j + 1


PRIVATE_DECL = r"^(?P<lead>[ \t]*(?:@\[[^\]\n]*\][ \t]*)*)private[ \t]+(?P<rest>(?:(?:noncomputable|protected|nonrec|partial|unsafe)[ \t]+)*(?:def|theorem|lemma|abbrev|instance|structure|inductive|class|opaque)[ \t]+(?P<name>[^\s:({\[]+))"


def plan_for_module(module, log_path, apply):
    source = ROOT.joinpath(*module.split(".")).with_suffix(".lean")
    msgs = messages(log_path.read_text(errors="replace"))
    kinds = collections.Counter(classify(m) for m in msgs)
    lines = source.read_text(encoding="utf-8").split("\n")
    edits = []  # (line index, col, old text, new text)
    notes = []
    privates = set()
    tc_lines = set()
    size_lines = set()
    for m in msgs:
        kind = classify(m)
        if not m["file"].endswith(str(source.relative_to(ROOT))):
            continue
        li, col = m["line"] - 1, m["col"]
        if kind == "deprecated":
            d = DEPRECATED.search(m["text"])
            tok = TOKEN.match(lines[li], col)
            replacement = rename_token(tok.group(0), d.group("old"), d.group("new")) if tok else None
            if replacement is None:
                notes.append("manual: line %d col %d %s -> %s (text %r)" % (
                    li + 1, col, d.group("old"), d.group("new"), tok.group(0) if tok else None))
            else:
                edits.append((li, col, tok.group(0), replacement))
        elif kind == "linter-haveI":
            d = LINTER_I.search(m["text"])
            if lines[li][col:col + len(d.group("bad"))] == d.group("bad"):
                edits.append((li, col, d.group("bad"), d.group("good")))
            else:
                notes.append("manual: linter at line %d col %d" % (li + 1, col))
        elif kind == "private-in-public":
            privates.add(PRIVATE.search(m["text"]).group("name"))
        elif kind == "tc-timeout":
            tc_lines.add(li)
        elif kind == "tc-failed":
            size_lines.add(li)
        elif kind == "deprecated-import":
            d = DEPRECATED_IMPORT.search(m["text"])
            new_imports = re.findall(r"import (\S+)", d.group("imports"))
            for k, line in enumerate(lines):
                if re.fullmatch(r"(public )?import %s\s*" % re.escape(d.group("old")), line):
                    prefix = "public " if line.startswith("public ") else ""
                    lines[k] = "\n".join(prefix + "import " + n for n in new_imports)
                    notes.append("import %s -> %s" % (d.group("old"), ", ".join(new_imports)))
    # apply position edits bottom-up so columns stay valid
    for li, col, old, new in sorted(edits, reverse=True):
        line = lines[li]
        if line[col:col + len(old)] == old:
            lines[li] = line[:col] + new + line[col + len(old):]
            notes.append("line %d: %s -> %s" % (li + 1, old, new))
    jobs = [(declaration_start(lines, li), "heartbeats") for li in tc_lines]
    jobs += [(declaration_start(lines, li), "size") for li in size_lines]
    for start, what in sorted(set(j for j in jobs if j[0] is not None), reverse=True):
        if what == "heartbeats":
            add_local_option(lines, start, TC_OPTION, "synthInstance.maxHeartbeats", 80000, 400000, notes)
        else:
            add_local_option(lines, start, SIZE_OPTION, "synthInstance.maxSize", 512, 2048, notes)
    text = "\n".join(lines)
    for name in sorted(privates):
        short = name.split(".")[-1]
        pattern = re.compile(PRIVATE_DECL, re.M)
        hit = False
        def drop(match):
            nonlocal hit
            if match.group("name").split(".")[-1] == short:
                hit = True
                return match.group("lead") + match.group("rest")
            return match.group(0)
        text = pattern.sub(drop, text)
        notes.append(("public: %s" if hit else "manual: private %s not found") % name)
    if apply and text != source.read_text(encoding="utf-8"):
        source.write_text(text, encoding="utf-8")
    return kinds, notes, msgs


def latest_failures():
    """Failing modules whose source is unchanged since the failing compile.

    A module edited after its failure (fix not yet rebuilt) is skipped, so a
    stale log is never applied twice."""
    import hashlib
    latest = {}
    for line in MANIFEST.read_text().splitlines():
        record = json.loads(line)
        latest[record["module"]] = record
    out = {}
    for m, r in latest.items():
        if r["status"] != "fail":
            continue
        source = ROOT.joinpath(*m.split(".")).with_suffix(".lean")
        if hashlib.sha256(source.read_bytes()).hexdigest() != r.get("src_sha256"):
            continue
        out[m] = ROOT / r["log"]
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--apply", action="store_true")
    parser.add_argument("--modules", nargs="*")
    parser.add_argument("--show-other", action="store_true", help="print unclassified messages")
    args = parser.parse_args()
    failures = latest_failures()
    if args.modules:
        failures = {m: p for m, p in failures.items() if m in set(args.modules)}
    total = collections.Counter()
    for module, log in sorted(failures.items()):
        kinds, notes, msgs = plan_for_module(module, log, args.apply)
        total.update(kinds)
        print("== %s %s" % (module, dict(kinds)))
        for note in notes:
            print("   " + note)
        if args.show_other:
            for m in msgs:
                if classify(m) == "other":
                    print("   OTHER %d:%d %s" % (m["line"], m["col"], m["text"].splitlines()[0][:150]))
    print("TOTAL messages by kind:", dict(total))


if __name__ == "__main__":
    main()
