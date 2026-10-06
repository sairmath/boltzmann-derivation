#!/usr/bin/env python3
"""Slot-limited, resumable module-by-module build of the Boltzmann sources.

Modules are compiled in topological order with the toolchain named by
``lean-toolchain``.  Every Lean process holds one of the two machine-wide
compile slots (see slots.py), so at most two compiles run at a time across all
agents.  Outputs (``.olean`` and companions, ``.ilean``) go to Lake's layout
``.lake/build/lib/lean``; dependencies are read through ``LEAN_PATH`` (the
dependency packages' ``.lake/build/lib/lean`` plus the project's own).

Strict flags: ``--trust=0 -DwarningAsError=true -DautoImplicit=false`` plus the
remaining ``leanOptions`` of lakefile.toml.  A failed module does not stop the
build; its dependents are recorded as skipped.  Each attempt appends one JSON
line to ``tools/palomar/build_manifest.jsonl``; logs go to
``tools/palomar/logs/<module>.log``.  A module whose latest record is ``ok`` for
the same input hash (toolchain, configuration, flags, its source and, through
their hashes, all local dependencies) is reused, not recompiled.

Never runs ``lake build``.  Examples::

    python3 tools/palomar/build.py --first 200            # pilot
    python3 tools/palomar/build.py                        # whole Theorem 1 closure
    python3 tools/palomar/build.py --modules Boltzmann.Basic.Measure --force
"""

import argparse
import datetime
import hashlib
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import threading
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from leanheader import ROOT, closure, import_graph, module_path, topological_order  # noqa: E402
import slots  # noqa: E402

TOOLS = Path(__file__).resolve().parent
MANIFEST = TOOLS / "build_manifest.jsonl"
LOGS = TOOLS / "logs"
DEFAULT_TARGET = "Boltzmann.Main.TheoremOneClassicalHolds"
STRICT = ["--trust=0", "-DwarningAsError=true", "-DautoImplicit=false"]


def lakefile_lean_options():
    """`-Dname=value` for every lakefile.toml leanOptions entry (array or table form)."""
    text = (ROOT / "lakefile.toml").read_text()
    options = []
    array = re.search(r"^leanOptions\s*=\s*\[(.*?)^\]", text, re.S | re.M)
    if array:
        for name, value in re.findall(r'\[\s*"([^"]+)"\s*,\s*([^\]\s]+)\s*\]', array.group(1)):
            options.append((name, value.strip('"')))
    table = re.search(r"^\[leanOptions\]\s*\n(.*?)(?=^\[|\Z)", text, re.S | re.M)
    if table:
        for line in table.group(1).splitlines():
            line = line.split("#", 1)[0].strip()
            if "=" in line:
                name, value = (part.strip() for part in line.split("=", 1))
                options.append((name.strip('"'), value.strip('"')))
    return ["-D%s=%s" % (name, value) for name, value in options]


# the strict flags first, then the package options (warningAsError/autoImplicit repeat harmlessly)
EXTRA_OPTIONS = [flag for flag in lakefile_lean_options() if flag not in STRICT]
MIN_FREE_BYTES = 8 * 1024 ** 3
MESSAGE_RE = re.compile(r"^(?P<file>[^:\n]+\.lean):(?P<line>\d+):(?P<col>\d+): (?P<sev>error|warning|info)",
                        re.M)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    return sha256_bytes(path.read_bytes())


def toolchain_lean() -> Path:
    spec = (ROOT / "lean-toolchain").read_text().strip()
    name = spec.replace("/", "--").replace(":", "---")
    lean = Path.home() / ".elan" / "toolchains" / name / "bin" / "lean"
    if lean.exists():
        return lean
    out = subprocess.run(["elan", "which", "lean"], cwd=str(ROOT), check=True,
                         capture_output=True, text=True).stdout.strip()
    return Path(out)


def dependency_lean_path(out_dir: Path):
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    packages_dir = ROOT / manifest.get("packagesDir", ".lake/packages")
    paths = []
    for package in manifest["packages"]:
        lib = packages_dir / package["name"] / ".lake" / "build" / "lib" / "lean"
        if lib.is_dir():
            paths.append(str(lib))
    paths.append(str(out_dir))
    return paths


def latest_records():
    records = {}
    if MANIFEST.exists():
        for line in MANIFEST.read_text().splitlines():
            try:
                record = json.loads(line)
            except ValueError:
                continue
            records[record["module"]] = record
    return records


class Builder:
    def __init__(self, args, graph, order):
        self.args = args
        self.graph = graph
        self.order = order
        self.lean = toolchain_lean()
        self.out_dir = args.out_dir.resolve()
        self.lean_path = dependency_lean_path(self.out_dir) + [str(p) for p in args.extra_lean_path]
        self.lock = threading.Lock()
        self.cond = threading.Condition(self.lock)
        self.status = {}  # module -> ok | reused | fail | skipped
        self.input_hash = {}
        self.pending = list(order)
        self.running = set()
        self.children = set()
        self.stop = False
        self.previous = latest_records()
        config = "\n".join([
            (ROOT / "lean-toolchain").read_text(),
            sha256_file(ROOT / "lakefile.toml"),
            sha256_file(ROOT / "lake-manifest.json"),
            " ".join(STRICT + EXTRA_OPTIONS),
        ])
        self.config_hash = sha256_bytes(config.encode())
        self.started = time.monotonic()
        self.counts = {"ok": 0, "reused": 0, "fail": 0, "skipped": 0}

    # ---- hashing -------------------------------------------------------
    def compute_input_hash(self, module):
        deps = sorted(self.graph[module])
        parts = [self.config_hash, module, sha256_file(module_path(module, ROOT))]
        parts += ["%s=%s" % (d, self.input_hash.get(d, "external")) for d in deps]
        return sha256_bytes("\n".join(parts).encode())

    def outputs(self, module):
        base = self.out_dir.joinpath(*module.split("."))
        return base.with_suffix(".olean"), base.with_suffix(".ilean")

    # ---- scheduling ----------------------------------------------------
    def next_ready(self):
        """Pop the first pending module whose local deps are all done."""
        for index, module in enumerate(self.pending):
            deps = [d for d in self.graph[module] if d in self.selected]
            states = [self.status.get(d) for d in deps]
            if any(s in ("fail", "skipped") for s in states):
                self.pending.pop(index)
                return module, "skip"
            if all(s in ("ok", "reused") for s in states):
                self.pending.pop(index)
                return module, "build"
        return None, None

    def record(self, entry):
        entry["at"] = datetime.datetime.now().astimezone().isoformat(timespec="seconds")
        with open(MANIFEST, "a") as stream:
            stream.write(json.dumps(entry, sort_keys=True) + "\n")

    def worker(self):
        while True:
            with self.cond:
                while True:
                    if self.stop or not self.pending:
                        return
                    module, action = self.next_ready()
                    if module is not None:
                        break
                    if not self.running:
                        return  # nothing runnable and nothing running
                    self.cond.wait(timeout=1.0)
                self.running.add(module)
            try:
                if action == "skip":
                    failed = [d for d in self.graph[module]
                              if self.status.get(d) in ("fail", "skipped")]
                    with self.lock:
                        self.status[module] = "skipped"
                        self.counts["skipped"] += 1
                    self.record({"module": module, "status": "skipped",
                                 "blocked_by": sorted(failed)})
                else:
                    self.build(module)
            finally:
                with self.cond:
                    self.running.discard(module)
                    self.cond.notify_all()

    # ---- one compile ---------------------------------------------------
    def build(self, module):
        with self.lock:
            input_hash = self.compute_input_hash(module)
            self.input_hash[module] = input_hash
        olean, ilean = self.outputs(module)
        prev = self.previous.get(module)
        if (not self.args.force and prev and prev.get("status") in ("ok", "reused")
                and prev.get("input_hash") == input_hash and olean.exists()):
            with self.lock:
                self.status[module] = "reused"
                self.counts["reused"] += 1
            return
        source = module_path(module, ROOT)
        rel = source.relative_to(ROOT)
        log = LOGS / (module + ".log")
        olean.parent.mkdir(parents=True, exist_ok=True)
        argv = [str(self.lean), *STRICT, *EXTRA_OPTIONS, "-o", str(olean), "-i", str(ilean), str(rel)]
        env = dict(os.environ)
        env["LEAN_PATH"] = os.pathsep.join(self.lean_path)
        with slots.slot() as (slot_index, slot_fd):
            free = shutil.disk_usage(self.out_dir).free
            if free < MIN_FREE_BYTES:
                with self.cond:
                    self.stop = True
                    self.status[module] = "skipped"
                print("STOP: only %.1f GiB free (< 8 GiB floor)" % (free / 1024 ** 3), flush=True)
                self.record({"module": module, "status": "skipped", "blocked_by": ["disk-floor"]})
                return
            start = time.monotonic()
            with open(log, "w") as stream:
                stream.write("$ LEAN_PATH=<%d entries> %s\n" % (len(self.lean_path), " ".join(argv)))
                stream.flush()
                timed = ["/usr/bin/time", "-l", *argv]
                child = subprocess.Popen(timed, cwd=str(ROOT), env=env, stdout=stream,
                                         stderr=subprocess.STDOUT, pass_fds=(slot_fd,),
                                         start_new_session=True)
                with self.lock:
                    self.children.add(child)
                code = child.wait()
                with self.lock:
                    self.children.discard(child)
            seconds = time.monotonic() - start
        text = log.read_text(errors="replace")
        rss = re.search(r"(\d+)\s+maximum resident set size", text)
        footprint = re.search(r"(\d+)\s+peak memory footprint", text)
        cpu = re.search(r"([0-9.]+) real\s+([0-9.]+) user\s+([0-9.]+) sys", text)
        severities = [m.group("sev") for m in MESSAGE_RE.finditer(text)]
        ok = code == 0 and olean.exists() and "error" not in severities
        status = "ok" if ok else "fail"
        kept = None
        if not ok:  # keep every failing attempt's log for later classification
            kept = LOGS / "failed" / ("%s.%s.log" % (module, time.strftime("%Y%m%dT%H%M%S")))
            kept.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(log, kept)
        with self.lock:
            self.status[module] = status
            self.counts[status] += 1
            done = sum(self.counts.values())
        self.record({
            "module": module, "status": status, "exit": code, "seconds": round(seconds, 2),
            "max_rss_bytes": int(rss.group(1)) if rss else None, "slot": slot_index,
            "peak_footprint_bytes": int(footprint.group(1)) if footprint else None,
            "user_s": float(cpu.group(2)) if cpu else None, "sys_s": float(cpu.group(3)) if cpu else None,
            "src_sha256": sha256_file(source), "input_hash": input_hash,
            "errors": severities.count("error"), "warnings": severities.count("warning"),
            "log": str((kept or log).relative_to(ROOT)), "toolchain": (ROOT / "lean-toolchain").read_text().strip(),
            "flags": " ".join(STRICT + EXTRA_OPTIONS),
        })
        print("[%d/%d] %-4s %6.1fs slot%d %s" % (done, len(self.order), status.upper(), seconds,
                                                slot_index, module), flush=True)

    def run(self, jobs):
        self.selected = set(self.order)
        threads = [threading.Thread(target=self.worker, daemon=True) for _ in range(jobs)]
        for thread in threads:
            thread.start()
        try:
            for thread in threads:
                while thread.is_alive():
                    thread.join(timeout=0.5)
        except KeyboardInterrupt:
            self.terminate()
            raise
        return self.counts

    def terminate(self, *_):
        with self.lock:
            self.stop = True
            for child in list(self.children):
                try:
                    os.killpg(child.pid, signal.SIGTERM)
                except ProcessLookupError:
                    pass


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--target", default=DEFAULT_TARGET,
                        help="build the Boltzmann import closure of this module")
    parser.add_argument("--first", type=int, default=0,
                        help="only the first N modules of the closure's topological order")
    parser.add_argument("--modules", nargs="*", default=None,
                        help="explicit modules (their local deps must already be built)")
    parser.add_argument("--jobs", type=int, default=6, choices=(1, 2, 3, 4, 5, 6),
                        help="parallel compiles (each holds one shared slot)")
    parser.add_argument("--force", action="store_true", help="ignore reusable records")
    parser.add_argument("--out-dir", type=Path, default=ROOT / ".lake" / "build" / "lib" / "lean")
    parser.add_argument("--extra-lean-path", type=Path, action="append", default=[])
    parser.add_argument("--dry-run", action="store_true", help="print the plan only")
    args = parser.parse_args()

    graph = import_graph(ROOT)
    if args.modules:
        order = topological_order(graph, args.modules)
    else:
        order = topological_order(graph, closure(graph, args.target))
        if args.first:
            order = order[:args.first]
    LOGS.mkdir(parents=True, exist_ok=True)
    if args.dry_run:
        print("\n".join(order))
        return 0
    builder = Builder(args, graph, order)
    # hashes of already-built deps outside the selection (explicit --modules)
    for module in order:
        for dep in graph[module]:
            if dep not in order and dep not in builder.input_hash:
                prev = builder.previous.get(dep)
                builder.input_hash[dep] = prev.get("input_hash", "unknown") if prev else "unknown"
    signal.signal(signal.SIGTERM, builder.terminate)
    print("lean: %s\nLEAN_PATH entries: %d\nmodules: %d, jobs: %d" % (
        builder.lean, len(builder.lean_path), len(order), args.jobs), flush=True)
    counts = builder.run(args.jobs)
    elapsed = time.monotonic() - builder.started
    print("done in %.0fs: %s" % (elapsed, counts), flush=True)
    return 0 if counts["fail"] == 0 and counts["skipped"] == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
