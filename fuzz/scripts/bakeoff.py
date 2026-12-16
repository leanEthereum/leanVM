#!/usr/bin/env python3
"""Compares the bin and json codecs on time to detect the canaries and injected bugs, per target.

Usage: bakeoff.py [--reps 3] [--minutes 20] [--parallel K] [--mem-gb G] [--overcommit X]

Each of the K concurrent runs sizes its instances to X * G / K GiB (LEANVM_FUZZ_MEM_GB): the targets' `mem_gb` are
their largest inputs' peaks, which few inputs come near. Run it under a memory cap of G (a systemd unit's MemoryMax).
Writes out/bakeoff/results.tsv and prints the chosen `targets.<t>.codec` lines.
"""

import argparse
import os
import re
import statistics
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

FUZZ = Path(__file__).resolve().parent.parent
ROOT = FUZZ.parent
OUT = FUZZ / "out" / "bakeoff"
SCRATCH = FUZZ / "out" / "sanity"
CODECS = ["bin", "json"]
CANARIES = {
    "isa-rate3-keccak": "isa", "isa-boundary": "isa", "isa-witness-fault": "isa",
    "agg-mixed": "aggregate", "agg-depth2": "aggregate",
    "child-openings": "child", "child-resize": "child", "guest-wild": "guest",
}
# P6 to P10 test tier selection, not the codec. P1 runs pinned to stable, as in sanity.sh.
PATCHES = {"P1": ("isa", ["--provers", "stable"]), "P2": ("isa", []), "P3": ("aggregate", []),
           "P4": ("child", []), "P5": ("child", []), "P9": ("guest", [])}
EXCLUDES = ["target", "formal", ".worktrees", ".worktress", "fuzz/out", "fuzz/target"]


def available_gib() -> int:
    with open("/proc/meminfo") as f:
        kib = next(int(line.split()[1]) for line in f if line.startswith("MemAvailable:"))
    return kib // 1048576


def scratch(pid: str) -> Path:
    """The patch's scratch tree, prepared as sanity.sh does."""
    d = SCRATCH / pid
    d.mkdir(parents=True, exist_ok=True)
    cmd = ["rsync", "-a", "--delete", *[f"--exclude={e}" for e in EXCLUDES], f"{ROOT}/", f"{d}/"]
    subprocess.run(cmd, check=True)
    with open(FUZZ / "sanity" / "patches" / f"{pid}.patch") as p:
        if subprocess.run(["patch", "-p1", "-s"], cwd=d, stdin=p).returncode != 0:
            sys.exit(f"patch {pid} no longer applies")
    return d


def run(job):
    check, target, codec, rep, tree, args, minutes, mem_gb = job
    camp = OUT / "runs" / f"{check.replace(' ', '_')}-{codec}-{rep}"
    env = dict(os.environ, LEANVM_FUZZ_CAMPAIGN_DIR=str(camp), LEANVM_FUZZ_MEM_GB=str(mem_gb),
               LEANVM_FUZZ_STORE=os.environ.get("LEANVM_FUZZ_STORE", str(FUZZ / "out" / "store")))
    cmd = [str(tree / "fuzz" / "scripts" / "campaign.sh"), target, "--codec", codec, "--minutes", str(minutes), *args]
    p = subprocess.run(cmd, env=env, capture_output=True, text=True, errors="replace")
    m = re.search(r"campaign\.sh: found .* after (\d+)s", p.stdout)
    detect = int(m.group(1)) if p.returncode == 0 and m else None
    # 0 is a detection and 3 an expired budget: anything else is a broken run, which must not read as a miss.
    if p.returncode not in (0, 3):
        sys.exit(f"bakeoff: {check} {codec} rep {rep} failed ({p.returncode}):\n{p.stderr[-2000:]}")
    eps = None
    stats = camp / "main" / "fuzzer_stats"
    if stats.exists():
        m = re.search(r"^execs_per_sec\s*:\s*([\d.]+)", stats.read_text(), re.M)
        eps = float(m.group(1)) if m else None
    return check, target, codec, rep, detect, eps


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--reps", type=int, default=3)
    ap.add_argument("--minutes", type=int, default=20)
    ap.add_argument("--parallel", type=int, default=max(1, (os.cpu_count() or 4) // 4))
    ap.add_argument("--mem-gb", type=int, default=available_gib() * 7 // 10)
    ap.add_argument("--overcommit", type=int, default=3)
    a = ap.parse_args()
    mem_gb = max(1, a.overcommit * a.mem_gb // a.parallel)

    trees = {pid: scratch(pid) for pid in PATCHES}
    # Built one at a time before any campaign, so that concurrent runs never compile at once.
    for tree in [ROOT, *trees.values()]:
        subprocess.run([str(tree / "fuzz" / "scripts" / "build.sh")], check=True, stdout=subprocess.DEVNULL)
    jobs = []
    for codec in CODECS:
        for rep in range(a.reps):
            for name, target in CANARIES.items():
                args = ["--canary", name, "--stop-on", f"CANARY {name}"]
                jobs.append((f"canary {name}", target, codec, rep, ROOT, args, a.minutes, mem_gb))
            for pid, (target, extra) in PATCHES.items():
                args = ["--stop-on", f"INJECTED {pid}", *extra]
                jobs.append((pid, target, codec, rep, trees[pid], args, a.minutes, mem_gb))

    OUT.mkdir(parents=True, exist_ok=True)
    with ThreadPoolExecutor(a.parallel) as pool:
        rows = list(pool.map(run, jobs))
    with open(OUT / "results.tsv", "w") as f:
        f.write("check\ttarget\tcodec\trep\tdetect_s\texecs_per_sec\n")
        for check, target, codec, rep, detect, eps in rows:
            f.write(f"{check}\t{target}\t{codec}\t{rep}\t{'none' if detect is None else detect}\t"
                    f"{'' if eps is None else eps}\n")

    for target in sorted({r[1] for r in rows}):
        mine = [r for r in rows if r[1] == target]

        def detections(codec):
            return sum(1 for r in mine if r[2] == codec and r[4] is not None)

        def times(codec, both):
            return [r[4] for r in mine if r[2] == codec and (r[0], r[3]) in both]

        found = {c: {(r[0], r[3]) for r in mine if r[2] == c and r[4] is not None} for c in CODECS}
        both = found["bin"] & found["json"]

        def median(xs, default):
            return statistics.median(xs) if xs else default

        def key(codec):
            eps = [r[5] for r in mine if r[2] == codec and r[5] is not None]
            return (detections(codec), -median(times(codec, both), float("inf")), median(eps, 0.0))

        best = max(CODECS, key=key)
        print(f'targets.{target}.codec = "{best}"')
    return 0


if __name__ == "__main__":
    sys.exit(main())
