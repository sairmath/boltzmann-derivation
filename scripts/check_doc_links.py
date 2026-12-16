#!/usr/bin/env python3
"""Check local documentation links, anchors, line ranges, and Lean deep links."""

from html import unescape
from pathlib import Path
import re
import sys
from typing import Dict, Iterable, List, Optional, Set, Tuple
from urllib.parse import unquote, urlsplit


ROOT = Path(__file__).resolve().parents[1]
IGNORED_PARTS = {".git", ".lake", "build", "print", "web", "__pycache__"}
MARKDOWN_LINK = re.compile(
    r"!?\[([^\]]*)\]\(\s*(<[^>]+>|[^\s)]+)(?:\s+[^)]*)?\)"
)
HTML_LINK = re.compile(r"(?:href|src)\s*=\s*([\"'])(.*?)\1", re.IGNORECASE)
FENCE = re.compile(r"^\s*(`{3,}|~{3,})")
LINE_FRAGMENT = re.compile(r"^L([1-9][0-9]*)(?:-L([1-9][0-9]*))?$")
EXPLICIT_ANCHOR = re.compile(
    r"<(?:a\s+(?:[^>]*?\s)?(?:id|name)|[^>]+\s+id)\s*=\s*"
    r"([\"'])([^\"']+)\1",
    re.IGNORECASE,
)
HEADING = re.compile(r"^\s{0,3}#{1,6}\s+(.+?)\s*#*\s*$")
DECLARATION_LABEL = re.compile(r"Boltzmann(?:\.[A-Za-z_][A-Za-z0-9_']*)+")
DECLARATION = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:public|private|protected|noncomputable|meta)\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|class|inductive|opaque)\s+"
    r"([A-Za-z_][A-Za-z0-9_'.]*)\b"
)
NAMESPACE = re.compile(r"^\s*namespace\s+([A-Za-z_][A-Za-z0-9_'.]*)\s*$")
SECTION = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:public\s+)?(?:noncomputable\s+)?section"
    r"(?:\s+[A-Za-z_][A-Za-z0-9_']*)?\s*$"
)
END = re.compile(r"^\s*end(?:\s+[A-Za-z_][A-Za-z0-9_'.]*)?\s*$")


def documentation_files() -> List[Path]:
    paths: List[Path] = []
    for path in ROOT.rglob("*.md"):
        relative = path.relative_to(ROOT)
        if any(part in IGNORED_PARTS for part in relative.parts):
            continue
        paths.append(path)
    return sorted(paths)


def code_spans(line: str) -> List[Tuple[int, int]]:
    spans: List[Tuple[int, int]] = []
    index = 0
    while index < len(line):
        if line[index] != "`":
            index += 1
            continue
        end_run = index
        while end_run < len(line) and line[end_run] == "`":
            end_run += 1
        delimiter = line[index:end_run]
        closing = line.find(delimiter, end_run)
        if closing < 0:
            break
        spans.append((index, closing + len(delimiter)))
        index = closing + len(delimiter)
    return spans


def in_code(position: int, spans: Iterable[Tuple[int, int]]) -> bool:
    return any(start <= position < end for start, end in spans)


def links(path: Path) -> List[Tuple[int, str, str]]:
    results: List[Tuple[int, str, str]] = []
    fence_delimiter: Optional[str] = None
    for line_number, line in enumerate(
        path.read_text(encoding="utf-8").splitlines(), 1
    ):
        fence_match = FENCE.match(line)
        if fence_match:
            delimiter = fence_match.group(1)
            if fence_delimiter is None:
                fence_delimiter = delimiter
            elif delimiter[0] == fence_delimiter[0] and len(delimiter) >= len(
                fence_delimiter
            ):
                fence_delimiter = None
            continue
        if fence_delimiter is not None:
            continue

        spans = code_spans(line)
        for match in MARKDOWN_LINK.finditer(line):
            if in_code(match.start(), spans):
                continue
            label = re.sub(r"[`*_]", "", match.group(1)).strip()
            target = match.group(2)
            if target.startswith("<") and target.endswith(">"):
                target = target[1:-1]
            results.append((line_number, label, unescape(target)))
        for match in HTML_LINK.finditer(line):
            if not in_code(match.start(), spans):
                results.append((line_number, "", unescape(match.group(2))))
    return results


def markdown_slug(text: str) -> str:
    text = re.sub(r"<[^>]*>", "", text)
    text = re.sub(r"!?\[([^\]]+)\]\([^)]*\)", r"\1", text)
    text = re.sub(r"[`*_~]", "", text)
    text = unescape(text).strip().lower()
    text = "".join(character for character in text if character.isalnum() or character in " -_")
    return re.sub(r"\s", "-", text)


def markdown_anchors(path: Path) -> Set[str]:
    text = path.read_text(encoding="utf-8")
    anchors = {match.group(2) for match in EXPLICIT_ANCHOR.finditer(text)}
    counts: Dict[str, int] = {}
    fence_delimiter: Optional[str] = None
    visible_lines: List[Optional[str]] = []

    for line in text.splitlines():
        fence_match = FENCE.match(line)
        if fence_match:
            delimiter = fence_match.group(1)
            if fence_delimiter is None:
                fence_delimiter = delimiter
            elif delimiter[0] == fence_delimiter[0] and len(delimiter) >= len(
                fence_delimiter
            ):
                fence_delimiter = None
            visible_lines.append(None)
        elif fence_delimiter is None:
            visible_lines.append(line)
        else:
            visible_lines.append(None)

    headings: List[str] = []
    for index, line in enumerate(visible_lines):
        if line is None:
            continue
        heading_match = HEADING.match(line)
        if heading_match:
            headings.append(heading_match.group(1))
        elif index + 1 < len(visible_lines) and visible_lines[index + 1] is not None:
            if re.match(r"^\s*(?:=+|-+)\s*$", visible_lines[index + 1] or ""):
                headings.append(line.strip())

    for heading in headings:
        base = markdown_slug(heading)
        occurrence = counts.get(base, 0)
        counts[base] = occurrence + 1
        anchors.add(base if occurrence == 0 else "%s-%d" % (base, occurrence))
    return anchors


def explicit_anchors(path: Path) -> Set[str]:
    text = path.read_text(encoding="utf-8")
    return {match.group(2) for match in EXPLICIT_ANCHOR.finditer(text)}


def strip_lean_comments_and_strings(text: str) -> str:
    output: List[str] = []
    index = 0
    block_depth = 0
    line_comment = False
    string = False
    while index < len(text):
        current = text[index]
        following = text[index + 1] if index + 1 < len(text) else ""
        if line_comment:
            output.append("\n" if current == "\n" else " ")
            line_comment = current != "\n"
            index += 1
        elif block_depth:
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
        elif string:
            if current == "\\" and following:
                output.extend((" ", "\n" if following == "\n" else " "))
                index += 2
            else:
                output.append("\n" if current == "\n" else " ")
                string = current != '"'
                index += 1
        elif current == "-" and following == "-":
            output.extend((" ", " "))
            line_comment = True
            index += 2
        elif current == "/" and following == "-":
            output.extend((" ", " "))
            block_depth = 1
            index += 2
        elif current == '"':
            output.append(" ")
            string = True
            index += 1
        else:
            output.append(current)
            index += 1
    return "".join(output)


def lean_declarations(path: Path) -> Dict[int, str]:
    declarations: Dict[int, str] = {}
    namespace_parts: List[str] = []
    blocks: List[Tuple[str, int]] = []
    stripped = strip_lean_comments_and_strings(path.read_text(encoding="utf-8"))

    for line_number, line in enumerate(stripped.splitlines(), 1):
        namespace_match = NAMESPACE.match(line)
        if namespace_match:
            parts = namespace_match.group(1).split(".")
            namespace_parts.extend(parts)
            blocks.append(("namespace", len(parts)))
            continue
        if SECTION.match(line):
            blocks.append(("section", 0))
            continue
        if END.match(line):
            if blocks:
                kind, count = blocks.pop()
                if kind == "namespace" and count:
                    del namespace_parts[-count:]
            continue

        declaration_match = DECLARATION.match(line)
        if not declaration_match:
            continue
        name = declaration_match.group(1)
        if name.startswith("_root_."):
            qualified = name[len("_root_.") :]
        elif namespace_parts:
            qualified = ".".join(namespace_parts + [name])
        else:
            qualified = name
        declarations[line_number] = qualified
    return declarations


def resolve_target(source: Path, target: str) -> Optional[Tuple[Path, str]]:
    split = urlsplit(target)
    if split.scheme or split.netloc or target.startswith("//"):
        return None
    raw_path = unquote(split.path)
    fragment = unquote(split.fragment)
    if not raw_path:
        return source.resolve(), fragment
    if raw_path.startswith("/"):
        candidate = ROOT / raw_path.lstrip("/")
    else:
        candidate = source.parent / raw_path
    return candidate.resolve(), fragment


def validate_fragment(path: Path, fragment: str) -> Optional[str]:
    if not fragment:
        return None
    line_match = LINE_FRAGMENT.fullmatch(fragment)
    if line_match:
        start = int(line_match.group(1))
        end = int(line_match.group(2) or line_match.group(1))
        line_count = len(path.read_text(encoding="utf-8").splitlines())
        if start > end:
            return "line range starts after it ends"
        if end > line_count:
            return "line fragment exceeds the file's %d lines" % line_count
        return None
    if path.suffix.lower() == ".md":
        if fragment not in markdown_anchors(path):
            return "missing Markdown anchor #%s" % fragment
        return None
    if path.suffix.lower() in {".html", ".htm"}:
        if fragment not in explicit_anchors(path):
            return "missing HTML anchor #%s" % fragment
        return None
    return "unsupported non-line fragment #%s" % fragment


def main() -> int:
    docs = documentation_files()
    failures: List[str] = []
    checked = 0
    declaration_cache: Dict[Path, Dict[int, str]] = {}

    for source in docs:
        for line_number, label, target in links(source):
            resolved = resolve_target(source, target)
            if resolved is None:
                continue
            path, fragment = resolved
            checked += 1
            location = "%s:%d" % (source.relative_to(ROOT), line_number)
            try:
                path.relative_to(ROOT)
            except ValueError:
                failures.append("%s: local link escapes the repository: %s" % (location, target))
                continue
            if not path.exists():
                failures.append("%s: missing local target: %s" % (location, target))
                continue
            if path.is_dir() and fragment:
                failures.append("%s: directory link cannot use fragment #%s" % (location, fragment))
                continue
            if path.is_file():
                fragment_error = validate_fragment(path, fragment)
                if fragment_error:
                    failures.append("%s: %s (%s)" % (location, fragment_error, target))
                    continue

            declaration_label = label.strip()
            if path.suffix == ".lean" and DECLARATION_LABEL.fullmatch(declaration_label):
                line_match = LINE_FRAGMENT.fullmatch(fragment)
                if not line_match:
                    failures.append(
                        "%s: declaration link `%s` needs an exact #L... fragment"
                        % (location, declaration_label)
                    )
                    continue
                target_line = int(line_match.group(1))
                if path not in declaration_cache:
                    declaration_cache[path] = lean_declarations(path)
                actual = declaration_cache[path].get(target_line)
                if actual != declaration_label:
                    failures.append(
                        "%s: `%s` points to line %d, which declares %s"
                        % (location, declaration_label, target_line, actual or "nothing")
                    )

    if failures:
        for failure in failures:
            print("ERROR: " + failure)
        print("Documentation-link check failed with %d error(s)." % len(failures))
        return 1

    print(
        "Documentation-link check passed (%d files, %d local links)."
        % (len(docs), checked)
    )
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, UnicodeError) as error:
        print("ERROR: %s" % error)
        sys.exit(1)
