#!/usr/bin/env python3
"""The x86 binary's entry point against its Lean specification, byte for byte.

  python3 -I scripts/fv-diff.py --binary FV_ENTRY [--spec FV_SPEC] --guest GUEST [--out DIR] [--jobs N] INPUT...

Runs `fv_entry GUEST INPUT OUTPUT` (`formal/x86/build.sh` builds it, `target/fv/fv_entry`) and
`fv-spec GUEST INPUT OUTPUT` (`lake build fv-spec`, `.lake/build/bin/fv-spec`, the default) on each input
(`fv_entry::encode`'s format, `crates/fv_entry/src/lib.rs`) and compares what they do: both write the same
output, or both fail with the same error code (`fv_entry: error CODE`). GUEST is the canonical guest's encoding
(`Program::to_bytes` of `aggregation::unified_guest`), the guest the specification fixes. The outputs go to
DIR (a temporary directory by default) as `NAME.bin` and `NAME.lean.bin`. Exit code `0` when every case agrees.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import os
import subprocess
import sys
import tempfile
import time


def run(command: list[str], output: str) -> tuple[str, bytes | None, float]:
    """The outcome of one run: `ok` and its output, or its error line, and its time."""
    if os.path.exists(output):
        os.remove(output)
    start = time.monotonic()
    done = subprocess.run(command, capture_output=True, text=True)
    elapsed = time.monotonic() - start
    if done.returncode == 0:
        with open(output, "rb") as f:
            return "ok", f.read(), elapsed
    lines = [line for line in done.stderr.splitlines() if line.startswith("fv_entry: error")]
    return (lines[-1] if lines else f"exit {done.returncode}: {done.stderr.strip()[-200:]}"), None, elapsed


def compare(binary: str, spec: str, guest: str, out: str, path: str) -> tuple[bool, str]:
    name = os.path.splitext(os.path.basename(path))[0]
    rust = run([binary, guest, path, os.path.join(out, f"{name}.bin")], os.path.join(out, f"{name}.bin"))
    lean = run([spec, guest, path, os.path.join(out, f"{name}.lean.bin")], os.path.join(out, f"{name}.lean.bin"))
    times = f"(binary {rust[2]:.1f} s, spec {lean[2]:.1f} s)"
    if rust[0] != lean[0]:
        return False, f"{name}: DIFFERS: binary {rust[0]!r}, spec {lean[0]!r} {times}"
    if rust[0] != "ok":
        return True, f"{name}: identical: both {rust[0]!r} {times}"
    a, b = rust[1], lean[1]
    if a == b:
        return True, f"{name}: identical: {len(a)} bytes {times}"
    i = next((k for k, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
    return False, f"{name}: DIFFERS at byte {i} ({len(a)} bytes, spec {len(b)}) {times}"


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--binary", required=True)
    parser.add_argument("--spec", default=".lake/build/bin/fv-spec")
    parser.add_argument("--guest", required=True)
    parser.add_argument("--out")
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("inputs", nargs="+")
    args = parser.parse_args()
    out = args.out or tempfile.mkdtemp(prefix="fv-diff-")
    os.makedirs(out, exist_ok=True)
    ok = True
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        jobs = [pool.submit(compare, args.binary, args.spec, args.guest, out, path) for path in args.inputs]
        for job in jobs:
            same, line = job.result()
            ok = ok and same
            print(line, flush=True)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
