#!/usr/bin/env python3
"""leanCircuit against leanVM, on the same inputs: committed cells, proving time, peak memory, proof size, verifying.

Builds this checkout's `leanvm-bench`, which proves the circuits (`circuit`, `circuit-recursion`), and leanVM's at a git
ref (by default the tip of leanEthereum/leanVM's main) in a detached worktree under `target/compare/`, then runs every
workload on each side in turns, round after round, and prints one table per workload: the circuit, leanVM's stable
prover (the same proof system), and leanVM's experimental prover.

    bench/compare.py [--ref REF] [--rounds 2] [--repeat 5] [--cooldown 3] [--only xmss,sphincs,da,recursion]

The circuits prove on the stable prover's crates. REF is anything `git fetch` takes from `--remote` (default: the leanVM repository on GitHub): a branch, a tag or a
commit. Each run's full output is kept under `.build/compare-<time>/`.
"""

import argparse
import re
import statistics
import subprocess
import sys
import time
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEANVM = "https://github.com/leanEthereum/leanVM.git"

# Each workload: its circuit command and leanVM's, the same signatures, blobs or leaves, at the same rates.
WORKLOADS = {
    "xmss": (
        "leanXMSS, 1,400 signatures, rate 1/4",
        ["--log-inv-rate", "2", "circuit", "--xmss", "1400"],
        ["--log-inv-rate", "2", "aggregate", "--xmss", "1400"],
    ),
    "sphincs": (
        "leanSPHINCS, 500 signatures, rate 1/2",
        ["--log-inv-rate", "1", "circuit", "--sphincs", "500"],
        ["--log-inv-rate", "1", "aggregate", "--sphincs", "500"],
    ),
    "da": (
        "leanDA, 32 blobs (4 MiB), rate 1/2",
        ["--log-inv-rate", "1", "circuit", "--blobs", "32"],
        ["--log-inv-rate", "1", "aggregate", "--blobs", "32"],
    ),
    "recursion": (
        "recursion 2→1 over leaves of 1,400 leanXMSS signatures, leaf rate 1/4, node rate 1/2",
        ["--log-inv-rate", "1", "circuit-recursion", "--n", "2", "--xmss-per-leaf", "1400", "--leaf-log-inv-rate", "2"],
        ["--log-inv-rate", "1", "recursion", "--n", "2", "--xmss-per-leaf", "1400", "--leaf-log-inv-rate", "2"],
    ),
}


@dataclass
class Run:
    """What one run's report says."""

    prove_s: float
    log_cells: float
    proof_kib: float
    verify_ms: float
    peak_gib: float


def number(text: str) -> float:
    return float(text.replace(",", ""))


def parse(output: str) -> Run:
    """The last report in `output`, which the two CLIs print in the same shape: leanVM gives its committed cells as
    `TOTAL_COMMITTED 2^x`, the circuit as `committed cells : n = 2^x`."""
    text = output.replace("\r", "\n")
    prove = re.findall(r"proving time\s*:\s*([\d.,]+) s.*?peak memory ([\d.,]+) GiB", text)
    cells = re.findall(r"(?:TOTAL_COMMITTED|committed cells\s*:\s*[\d,]+ =) 2\^([\d.]+)", text)
    size = re.findall(r"proof size\s*:\s*([\d.,]+) KiB", text)
    verify = re.findall(r"verifying\s*:\s*([\d.,]+) ms", text)
    if not (prove and cells and size and verify):
        raise ValueError("no complete report in the output")
    return Run(
        prove_s=number(prove[-1][0]),
        log_cells=number(cells[-1]),
        proof_kib=number(size[-1]),
        verify_ms=number(verify[-1]),
        peak_gib=number(prove[-1][1]),
    )


def sh(*args: str, cwd: Path = ROOT, capture: bool = False) -> str:
    result = subprocess.run(args, cwd=cwd, check=True, text=True, capture_output=capture)
    return result.stdout.strip() if capture else ""


def leanvm_checkout(remote: str, ref: str) -> tuple[Path, str]:
    """leanVM at `ref`, in a detached worktree named after its commit, built."""
    sh("git", "fetch", "--quiet", remote, ref)
    commit = sh("git", "rev-parse", "FETCH_HEAD", capture=True)
    tree = ROOT / "target" / "compare" / f"leanvm-{commit[:12]}"
    if not tree.exists():
        sh("git", "worktree", "add", "--quiet", "--detach", str(tree), commit)
    sh("cargo", "build", "--release", "--quiet", "-p", "leanvm-bench", cwd=tree)
    return tree / "target" / "release" / "leanvm-bench", commit


def main() -> int:
    parser = argparse.ArgumentParser(description="leanCircuit against leanVM, on the same inputs.")
    parser.add_argument("--remote", default=LEANVM, help="where to fetch leanVM from")
    parser.add_argument("--ref", default="main", help="leanVM's branch, tag or commit")
    parser.add_argument("--rounds", type=int, default=2)
    parser.add_argument("--repeat", type=int, default=5, help="measured passes per run")
    parser.add_argument("--cooldown", type=int, default=3, help="idle seconds before each pass")
    parser.add_argument("--only", default=",".join(WORKLOADS), help="comma-separated workloads")
    args = parser.parse_args()
    workloads = [w for w in args.only.split(",") if w]
    for w in workloads:
        if w not in WORKLOADS:
            parser.error(f"unknown workload {w!r}: pick from {', '.join(WORKLOADS)}")

    sh("cargo", "build", "--release", "--quiet", "-p", "leanvm-bench")
    circuit_bin = ROOT / "target" / "release" / "leanvm-bench"
    leanvm_bin, commit = leanvm_checkout(args.remote, args.ref)
    ours = sh("git", "rev-parse", "--short=12", "HEAD", capture=True)
    out = ROOT / ".build" / f"compare-{time.strftime('%Y%m%d-%H%M%S')}"
    out.mkdir(parents=True)

    sides = {
        "leanCircuit": lambda w: [str(circuit_bin), "--prover", "stable", *WORKLOADS[w][1]],
        "leanVM stable": lambda w: [str(leanvm_bin), "--prover", "stable", *WORKLOADS[w][2]],
        "leanVM experimental": lambda w: [str(leanvm_bin), "--prover", "experimental", *WORKLOADS[w][2]],
    }
    passes = ["--repeat", str(args.repeat), "--cooldown", str(args.cooldown)]
    runs: dict[tuple[str, str], list[Run]] = {}
    for r in range(1, args.rounds + 1):
        for w in workloads:
            for side, command in sides.items():
                print(f"round {r}/{args.rounds}: {w}, {side}", file=sys.stderr, flush=True)
                result = subprocess.run(command(w) + passes, text=True, capture_output=True)
                log = out / f"{w}.{side.replace(' ', '-')}.r{r}.txt"
                log.write_text(result.stdout + result.stderr)
                if result.returncode != 0:
                    print(f"  failed, see {log}", file=sys.stderr)
                    continue
                runs.setdefault((w, side), []).append(parse(result.stdout))

    lines = [
        f"leanCircuit {ours} against leanVM {commit[:12]}, {args.rounds} rounds of {args.repeat} passes "
        "(means over rounds).",
        "",
    ]
    for w in workloads:
        lines += [f"### {WORKLOADS[w][0]}", ""]
        lines += [
            "| | " + " | ".join(sides) + " |",
            "|---|" + "---|" * len(sides),
        ]
        rows = [
            ("prove", lambda run: run.prove_s, "{:.3f} s"),
            ("committed cells", lambda run: run.log_cells, "2^{:.2f}"),
            ("peak memory", lambda run: run.peak_gib, "{:.2f} GiB"),
            ("proof size", lambda run: run.proof_kib, "{:.1f} KiB"),
            ("verify", lambda run: run.verify_ms, "{:.1f} ms"),
        ]
        for label, field, fmt in rows:
            cells = []
            for side in sides:
                values = [field(run) for run in runs.get((w, side), [])]
                cells.append(fmt.format(statistics.mean(values)) if values else "failed")
            lines.append(f"| {label} | " + " | ".join(cells) + " |")
        if w == "recursion":
            lines += ["", "Each node verifies its own system's leaves: leanCircuit's verifies circuit leaves."]
        lines.append("")
    report = "\n".join(lines)
    (out / "summary.md").write_text(report)
    print(report)
    print(f"runs kept in {out}", file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
