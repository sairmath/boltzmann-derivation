#!/usr/bin/env python3
"""Shared Lean-header parsing for the Palomar porting tools.

The header of a Lean file is the optional ``module`` keyword, an optional
``prelude`` and the ``import`` commands, separated by whitespace and ordinary
comments (``-- ...`` and non-doc ``/- ... -/`` blocks, which nest).  The first
other token (a module doc ``/-! ... -/``, a docstring ``/-- ... -/`` or any
command) ends the header.  Only the header is scanned for imports, so a line
such as ``import it, so ...`` inside a later comment is never mistaken for one.
"""

import re
from dataclasses import dataclass, field
from pathlib import Path
from typing import Dict, List, Optional, Tuple

ROOT = Path(__file__).resolve().parents[2]
MODULE_RE = re.compile(r"module(?![\w'.])")
PRELUDE_RE = re.compile(r"prelude(?![\w'.])")
IMPORT_RE = re.compile(
    r"(?P<vis>(?:public|private)\s+)?(?P<meta>meta\s+)?import\s+(?P<all>all\s+)?"
    r"(?P<name>[^\s]+)"
)


@dataclass
class Header:
    has_module: bool = False
    has_prelude: bool = False
    # (start offset, end offset, module name, raw text) of each import command
    imports: List[Tuple[int, int, str, str]] = field(default_factory=list)
    end: int = 0  # offset of the first token after the header (or len(text))
    leading_end: int = 0  # offset of the first header token (after leading comments)


def _skip_block_comment(text: str, i: int) -> int:
    """``text[i:]`` starts with ``/-``; return the offset just after its ``-/``."""
    depth = 0
    n = len(text)
    while i < n:
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif text.startswith("-/", i):
            depth -= 1
            i += 2
            if depth == 0:
                return i
        else:
            i += 1
    raise ValueError("unterminated block comment")


def skip_trivia(text: str, i: int) -> int:
    """Skip whitespace, line comments and non-doc block comments."""
    n = len(text)
    while i < n:
        c = text[i]
        if c.isspace():
            i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j + 1
        elif text.startswith("/-", i) and not (
            text.startswith("/-!", i) or text.startswith("/--", i)
        ):
            i = _skip_block_comment(text, i)
        else:
            break
    return i


def doc_comment_end(text: str, i: int) -> int:
    """``text[i:]`` starts with ``/-!`` or ``/--``; return the offset after ``-/``."""
    return _skip_block_comment(text, i)


def parse_header(text: str) -> Header:
    header = Header()
    i = skip_trivia(text, 0)
    header.leading_end = i
    n = len(text)
    if MODULE_RE.match(text, i):
        header.has_module = True
        i = skip_trivia(text, i + len("module"))
    if PRELUDE_RE.match(text, i):
        header.has_prelude = True
        i = skip_trivia(text, i + len("prelude"))
    while i < n:
        m = IMPORT_RE.match(text, i)
        if not m:
            break
        header.imports.append((i, m.end(), m.group("name"), m.group(0)))
        i = skip_trivia(text, m.end())
    header.end = i
    return header


def module_name(path: Path, root: Path = ROOT) -> str:
    return ".".join(path.resolve().relative_to(root).with_suffix("").parts)


def module_path(name: str, root: Path = ROOT) -> Path:
    return root.joinpath(*name.split(".")).with_suffix(".lean")


def source_files(root: Path = ROOT) -> List[Path]:
    files = sorted((root / "Boltzmann").rglob("*.lean"))
    umbrella = root / "Boltzmann.lean"
    if umbrella.exists():
        files.append(umbrella)
    return files


def import_graph(root: Path = ROOT, prefix: str = "Boltzmann") -> Dict[str, List[str]]:
    """Map every local module to its local (``prefix``-rooted) imports."""
    graph: Dict[str, List[str]] = {}
    for path in source_files(root):
        name = module_name(path, root)
        header = parse_header(path.read_text(encoding="utf-8"))
        graph[name] = [
            imp for (_, _, imp, _) in header.imports
            if imp == prefix or imp.startswith(prefix + ".")
        ]
    return graph


def closure(graph: Dict[str, List[str]], target: str) -> List[str]:
    seen = set()
    stack = [target]
    while stack:
        node = stack.pop()
        if node in seen:
            continue
        if node not in graph:
            raise KeyError("module %s has no source file" % node)
        seen.add(node)
        stack.extend(graph[node])
    return sorted(seen)


def topological_order(graph: Dict[str, List[str]], nodes: Optional[List[str]] = None) -> List[str]:
    """Deterministic Kahn order (dependencies first) of ``nodes`` (default: all)."""
    selected = set(graph if nodes is None else nodes)
    indegree = {node: 0 for node in selected}
    users: Dict[str, List[str]] = {node: [] for node in selected}
    for node in selected:
        for dep in graph[node]:
            if dep in selected:
                indegree[node] += 1
                users[dep].append(node)
    import heapq
    ready = [node for node, d in indegree.items() if d == 0]
    heapq.heapify(ready)
    order = []
    while ready:
        node = heapq.heappop(ready)
        order.append(node)
        for user in users[node]:
            indegree[user] -= 1
            if indegree[user] == 0:
                heapq.heappush(ready, user)
    if len(order) != len(selected):
        raise ValueError("import cycle among %d modules" % (len(selected) - len(order)))
    return order


def depths(graph: Dict[str, List[str]], order: List[str]) -> Dict[str, int]:
    """Longest-chain depth (1 for modules without local imports)."""
    depth: Dict[str, int] = {}
    for node in order:
        depth[node] = 1 + max((depth[d] for d in graph[node] if d in depth), default=0)
    return depth
