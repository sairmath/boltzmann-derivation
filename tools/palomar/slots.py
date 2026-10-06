#!/usr/bin/env python3
"""Machine-wide Lean compile slots shared with the other Boltzmann agents.

Six POSIX ``flock`` slots live in the shared runtime lock directory
(``compile-0.lock`` … ``compile-5.lock``; the other agents use only the first two).  Every Lean process launched by the
Palomar tooling holds exactly one slot for its whole lifetime, so together with
the other agents at most six Lean compiles run at a time.  Lock files are never unlinked; closing the descriptor releases the lease.

Command-line use (for one-off Lake commands that may compile Lean code, e.g.
``lake update`` or ``lake exe cache get``)::

    python3 tools/palomar/slots.py --all -- lake update

``--all`` holds every slot, so a Lake command that runs a couple of Lean
processes in parallel still cannot exceed the machine-wide limit of six.
"""

import argparse
import contextlib
import fcntl
import os
import subprocess
import sys
import time
from pathlib import Path

LOCK_DIR = Path(
    "/Users/alan/Documents/lean/Boltzmann/boltzmann-integration-alexander-bfk"
    "/tmp/blueprint_runtime/locks"
)
# Six slots for the Palomar build (authorized by the user on 2026-10-06; other tools on this
# machine use only compile-0 and compile-1, so at most six Lean compiles run machine-wide).
SLOT_NAMES = tuple("compile-%d.lock" % i for i in range(6))


@contextlib.contextmanager
def slot(poll_seconds=0.1):
    """Hold one free compile slot; yields (slot index, file descriptor)."""
    LOCK_DIR.mkdir(parents=True, exist_ok=True)
    streams = [open(LOCK_DIR / name, "a+") for name in SLOT_NAMES]
    held = None
    try:
        while held is None:
            for index, stream in enumerate(streams):
                try:
                    fcntl.flock(stream.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
                    held = (index, stream.fileno())
                    break
                except BlockingIOError:
                    continue
            if held is None:
                time.sleep(poll_seconds)
        yield held
    finally:
        for stream in streams:
            stream.close()


@contextlib.contextmanager
def all_slots(poll_seconds=0.5):
    """Hold both compile slots (acquired one at a time, in a fixed order)."""
    LOCK_DIR.mkdir(parents=True, exist_ok=True)
    streams = [open(LOCK_DIR / name, "a+") for name in SLOT_NAMES]
    try:
        for stream in streams:
            fcntl.flock(stream.fileno(), fcntl.LOCK_EX)  # blocking, fixed order
        yield [stream.fileno() for stream in streams]
    finally:
        for stream in streams:
            stream.close()


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--all", action="store_true", help="hold both slots")
    parser.add_argument("command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.command[1:] if args.command[:1] == ["--"] else args.command
    if not command:
        parser.error("missing command")
    manager = all_slots() if args.all else slot()
    with manager as held:
        print("[slots] holding %s; running: %s" % (held, " ".join(command)),
              file=sys.stderr, flush=True)
        fds = held if isinstance(held, list) else [held[1]]
        return subprocess.call(command, pass_fds=tuple(fds))


if __name__ == "__main__":
    sys.exit(main())
