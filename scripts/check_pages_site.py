#!/usr/bin/env python3
"""Check the staged GitHub Pages tree and its internal links."""

from __future__ import annotations

import argparse
import json
import struct
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import unquote, urlsplit


class PageParser(HTMLParser):
    def __init__(self) -> None:
        super().__init__()
        self.hrefs: list[str] = []
        self.anchors: set[str] = set()

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        values = dict(attrs)
        if tag == "a" and values.get("href"):
            self.hrefs.append(values["href"] or "")
        for key in ("id", "name"):
            if values.get(key):
                self.anchors.add(values[key] or "")


def parse_page(path: Path) -> PageParser:
    parser = PageParser()
    parser.feed(path.read_text(encoding="utf-8"))
    return parser


def png_size(path: Path) -> tuple[int, int]:
    data = path.read_bytes()[:24]
    if len(data) != 24 or data[:8] != b"\x89PNG\r\n\x1a\n":
        raise ValueError(f"not a PNG: {path}")
    return struct.unpack(">II", data[16:24])


def check_links(site: Path, page: Path, decls: dict[str, str], errors: list[str]) -> int:
    parser = parse_page(page)
    for href in parser.hrefs:
        parts = urlsplit(href)
        if parts.scheme or parts.netloc or href.startswith("mailto:"):
            continue
        if not parts.path:
            target = page
        else:
            path_text = unquote(parts.path)
            target = (page.parent / path_text).resolve()
            if site not in target.parents and target != site:
                errors.append(f"{page.relative_to(site)}: link escapes the site: {href}")
                continue
            if path_text.endswith("/") or target.is_dir():
                target /= "index.html"
        if not target.is_file():
            errors.append(f"{page.relative_to(site)}: missing target: {href}")
            continue
        fragment = unquote(parts.fragment)
        if fragment.startswith("doc/"):
            if fragment[4:] not in decls:
                errors.append(f"{page.relative_to(site)}: unknown declaration: {href}")
        elif fragment and target.suffix == ".html":
            if fragment not in parse_page(target).anchors:
                errors.append(f"{page.relative_to(site)}: missing anchor: {href}")
    return len(parser.hrefs)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("site", nargs="?", default="site", type=Path)
    args = parser.parse_args()
    site = args.site.resolve()

    required = [
        "index.html",
        "styles.css",
        "og.png",
        "blueprint/index.html",
        "blueprint/dep_graph_document.html",
        "blueprint/ch-main.html",
        "docs/find/index.html",
        "docs/find/decls.json",
    ]
    missing = [name for name in required if not (site / name).is_file()]
    if missing:
        raise SystemExit("missing staged Pages files: " + ", ".join(missing))

    if png_size(site / "og.png") != (1200, 630):
        raise SystemExit("og.png must be exactly 1200x630")

    decls = json.loads((site / "docs/find/decls.json").read_text())
    landing_text = (site / "index.html").read_text(encoding="utf-8")
    required_text = [
        "Theorem 1 proved",
        "https://arxiv.org/abs/2408.07818v4",
        "blueprint/dep_graph_document.html",
        "Boltzmann.Main.theoremOneClassicalExplicitRate",
    ]
    absent = [value for value in required_text if value not in landing_text]
    if absent:
        raise SystemExit("landing page is missing: " + ", ".join(absent))

    errors: list[str] = []
    pages = [site / "index.html", *sorted((site / "blueprint").glob("*.html"))]
    count = sum(check_links(site, page, decls, errors) for page in pages)
    if errors:
        raise SystemExit("Pages link check failed:\n- " + "\n- ".join(errors))

    print(f"Pages site check PASS: {len(pages)} pages, {count} links, {len(decls)} declarations")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
