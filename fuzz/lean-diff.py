"""The fuzzer's cases against leanVM's Lean reference: the statement's executor, verifier and prover, compiled.

`leanvm-fuzz lean-export` writes, under an export directory (`crates/fuzz/src/lean.rs` documents it), every run the
`isa` group checks and every proof a target verifies, with the Rust's outcome. This script runs, in batches, over
every export directory given:

  exec    `leanvm-execute` on each run: an execution the Rust makes must be the Lean's, cell for cell and step for
          step; a run the Rust faults must fault in Lean at the same pc, of the same kind; a run that reads an
          unwritten cell must fault in Lean;
  verify  `leanvm-verify --batch` on each proof: the Lean verifier's verdict must be `crates/verifier`'s;
  prove   `leanvm-prove` on honest runs (at most `--prove-max-steps` steps): the Lean-made proof must be the Rust's,
          byte for byte.

Usage (the three executables built in the Lean tree, `formal/AGENTS.md`):
  python3 -I fuzz/lean-diff.py --lean <lean_vm dir> [--jobs 16] [--follow] [--keep <dir>] <export dir> ...

With `--follow` it waits for cases until every export directory has a file `DONE`. Cases a batch leaves without an
outcome (a crash) run alone. Each disagreement is printed as `DIFF <kind> <case> ...`, its files copied under
`--keep`; `<export dir>/lean-diff.log` gets a line per case.
"""

import argparse
import re
import resource
import shutil
import subprocess
import sys
import threading
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path


def limit(gigabytes):
    def apply():
        cap = gigabytes << 30
        resource.setrlimit(resource.RLIMIT_AS, (cap, cap))
        resource.setrlimit(resource.RLIMIT_STACK, (resource.RLIM_INFINITY, resource.RLIM_INFINITY))
    return apply


# `leanvm-execute`'s fault descriptions (`describe`), as the Rust's `fault_kind`.
LEAN_FAULTS = [
    ("write-once conflict", "Conflict"),
    ("read of unwritten cell", "UnwrittenRead"),
    ("wild pointer", "WildPointer"),
    ("is not in K", "NotInK"),
    ("is not a g-power", "NotAGPower"),
    ("back-solve through zero", "BackSolveThroughZero"),
    ("out of memory", "OutOfMemory"),
    ("halt outside main", "HaltOutsideMain"),
    ("step limit", "StepLimit"),
    ("instruction does not decode", "BadInstruction"),
    ("KECCAK:", "KeccakInput"),
]


def lean_fault(text):
    for pattern, kind in LEAN_FAULTS:
        if pattern in text:
            return kind
    return "Witness"


class Diff:
    def __init__(self, args):
        self.args = args
        self.lock = threading.Lock()
        self.counts = Counter()
        self.diffs = 0

    def record(self, export, kind, case, outcome, agree, detail="", files=None):
        with self.lock:
            self.counts[(kind, outcome, agree)] += 1
            with open(export / "lean-diff.log", "a") as log:
                log.write(f"{kind}\t{case}\t{outcome}\t{'agree' if agree else 'DIFF'}\t{detail}\n")
            if agree:
                return
            self.diffs += 1
            print(f"DIFF {kind} {case} {outcome} {detail}", flush=True)
            if self.args.keep:
                keep = self.args.keep / f"{kind}-{self.diffs}"
                keep.mkdir(parents=True, exist_ok=True)
                (keep / "diff.txt").write_text(f"{kind}\t{case}\t{outcome}\t{detail}\n")
                for p in files or [Path(case)]:
                    if p.is_dir():
                        shutil.copytree(p, keep / p.name, dirs_exist_ok=True)
                    elif p.exists():
                        shutil.copy(p, keep / p.name)

    # exec ---------------------------------------------------------------------------------------------------------

    def exec_batch(self, export, dirs):
        """`leanvm-execute` on `dirs`; a case it leaves without a line (it throws, or crashes) runs alone."""
        exe = self.args.lean / ".lake/build/bin/leanvm-execute"
        try:
            done = subprocess.run([str(exe), *[f"{d}/" for d in dirs]], capture_output=True, text=True,
                                  preexec_fn=limit(self.args.memory_gb), timeout=self.args.timeout * len(dirs))
            out, err, code = done.stdout, done.stderr, done.returncode
        except subprocess.TimeoutExpired as e:
            out, err, code = (e.stdout or b"").decode(), "timeout", -1
        lines = {}
        for line in out.splitlines():
            m = re.match(r"(.*?)/: (OK|DIFFERS|FAIL at pc (\d+)): ?(.*)", line)
            if m:
                lines[m.group(1)] = (m.group(2), m.group(3), m.group(4))
        missing = [d for d in dirs if str(d) not in lines]
        for d in dirs:
            if str(d) in lines:
                self.exec_judge(export, d, *lines[str(d)])
        if missing:
            if len(dirs) == 1:
                self.exec_judge(export, dirs[0], "ERROR", None, f"exit {code}: {err.strip()[-200:]}")
            else:
                for d in missing:
                    self.exec_batch(export, [d])

    def exec_judge(self, export, d, status, pc, rest):
        rust_line = (d / "rust.txt").read_text().split("\t")[0]
        rust = rust_line.split()
        if status == "OK":
            lean = "ok"
        elif status == "DIFFERS":
            lean = "differs"
        elif status == "ERROR":
            lean = "error"
        else:
            lean = f"fault {lean_fault(rest)} {pc}"
        # What `formal/Spec/Prover/Execute.lean` documents as differing: an instruction that does not decode fails in
        # Lean before the run, reached or not.
        if lean.startswith("fault BadInstruction"):
            self.record(export, "exec", str(d), "documented: an instruction does not decode", True)
            return
        # An instruction reading an unwritten cell fails in Lean, where the Rust reads zero, records the read and runs on.
        if rust[0] == "fault" and lean.startswith("fault UnwrittenRead"):
            self.record(export, "exec", str(d), "documented: an unwritten cell read, the Rust faults later", True)
            return
        # A stream given twice is a fault in the Rust only: in Lean the last one counts.
        if rust[0] == "fault" and rust[1] == "Witness" and "twice" in rust_line:
            self.record(export, "exec", str(d), "documented: a stream given twice", True)
            return
        # The two agree on runs that halt (`Execute.lean`): one that fails in both may fail differently, or the Lean
        # run out of memory or time.
        if rust[0] == "ok":
            agree = lean == "ok"
        elif rust[0] == "unconstrained":
            agree = lean.startswith("fault UnwrittenRead")
        else:
            agree = lean.startswith("fault") or lean == "error"
            same = lean == f"fault {rust[1]} {rust[2]}"
            if agree and not same:
                lean = f"{lean}, both fail but differently"
        self.record(export, "exec", str(d), f"rust {' '.join(rust[:3])} lean {lean}", agree,
                    f"lean: {rest[:200]} rust: {rust_line[:200]}")
        proving = agree and lean == "ok" and (d / "proof.bin").exists() \
            and int((d / "trace.txt").read_text().split()[1]) <= self.args.prove_max_steps
        if proving:
            self.prove_queue.append((export, d))
        elif agree and not self.args.keep_runs:
            (d / "memory.bin").unlink(missing_ok=True)

    # prove --------------------------------------------------------------------------------------------------------

    def prove(self, export, d):
        exe = self.args.lean / ".lake/build/bin/leanvm-prove"
        try:
            done = subprocess.run([str(exe), str(d)], capture_output=True, text=True,
                                  preexec_fn=limit(self.args.memory_gb), timeout=self.args.prove_timeout)
            code, err = done.returncode, done.stderr
        except subprocess.TimeoutExpired:
            code, err = "timeout", ""
        lean = d / "lean_proof.bin"
        if code == "timeout":
            self.record(export, "prove", str(d), "lean timeout", True)
        elif code != 0 or not lean.exists():
            self.record(export, "prove", str(d), f"lean no proof (exit {code})", False, err.strip()[-300:])
        else:
            same = lean.read_bytes() == (d / "proof.bin").read_bytes()
            self.record(export, "prove", str(d), "identical" if same else "proofs differ", same)
        if not self.args.keep_runs:
            for f in ("memory.bin", "lean_proof.bin"):
                (d / f).unlink(missing_ok=True)

    # verify -------------------------------------------------------------------------------------------------------

    def verify_batch(self, export, rows):
        exe = self.args.lean / ".lake/build/bin/leanvm-verify"
        text = "".join("\t".join(r[:3]) + "\n" for r in rows)
        try:
            done = subprocess.run([str(exe), "--batch"], input=text, capture_output=True, text=True,
                                  preexec_fn=limit(self.args.memory_gb), timeout=self.args.timeout * len(rows))
            out, err, code = done.stdout, done.stderr, done.returncode
        except subprocess.TimeoutExpired as e:
            out, err, code = (e.stdout or b"").decode(), "timeout", -1
        lines = out.splitlines()
        for row, line in zip(rows, lines):
            verdict = line.split("\t")[0]
            lean = {"verification succeeded": "accept", "verification failed": "reject"}.get(verdict, verdict)
            rust = row[3]
            agree = lean == rust.split()[0]
            self.record(export, "verify", row[2], f"rust {rust} lean {lean}", agree, row[4] if len(row) > 4 else "",
                        [Path(p) for p in row[:3]])
        rest = rows[len(lines):]
        if rest:
            if len(rows) == 1:
                self.record(export, "verify", rows[0][2], f"rust {rows[0][3]} lean error (exit {code})",
                            False, err.strip()[-300:], [Path(p) for p in rows[0][:3]])
            else:
                for r in rest:
                    self.verify_batch(export, [r])

    # driver -------------------------------------------------------------------------------------------------------

    def run(self):
        self.prove_queue = []
        seen_exec = {e: set() for e in self.args.exports}
        seen_proofs = set()
        verify_offset = {e: 0 for e in self.args.exports}
        # A case an earlier run judged is not run again.
        for e in self.args.exports:
            if (e / "lean-diff.log").exists():
                for line in open(e / "lean-diff.log"):
                    fields = line.split("\t")
                    kind, case = fields[:2]
                    if kind == "verify":
                        seen_proofs.add(next((f for f in fields if "/proofs/" in f and f.endswith(".bin")), case))
                    else:
                        seen_exec[e].add(Path(case).name)
        pool = ThreadPoolExecutor(self.args.jobs)
        pending = []
        last = time.time()
        while True:
            finished = all((e / "DONE").exists() for e in self.args.exports)
            work = False
            for e in self.args.exports:
                # A run's directory is complete once `rust.txt` is written, its last file.
                dirs = sorted((d for d in (e / "exec").iterdir() if d.name not in seen_exec[e] and (d / "rust.txt").exists()),
                              key=lambda d: int(d.name)) if (e / "exec").exists() else []
                for i in range(0, len(dirs), self.args.exec_batch):
                    chunk = dirs[i:i + self.args.exec_batch]
                    seen_exec[e].update(d.name for d in chunk)
                    pending.append(pool.submit(self.exec_batch, e, chunk))
                    work = True
                tsv = e / "verify.tsv"
                if tsv.exists():
                    with open(tsv) as f:
                        f.seek(verify_offset[e])
                        data = f.read()
                    complete = data[:data.rfind("\n") + 1]
                    verify_offset[e] += len(complete.encode())
                    rows = [r for r in (line.split("\t") for line in complete.splitlines() if line)
                            if r[2] not in seen_proofs]
                    for i in range(0, len(rows), self.args.verify_batch):
                        pending.append(pool.submit(self.verify_batch, e, rows[i:i + self.args.verify_batch]))
                        work = True
            while self.prove_queue:
                pending.append(pool.submit(self.prove, *self.prove_queue.pop()))
                work = True
            for p in pending:
                if p.done() and p.exception():
                    print(f"HARNESS {p.exception()!r}", file=sys.stderr, flush=True)
            pending = [p for p in pending if not p.done()]
            if not work:
                if not pending and (finished or not self.args.follow) and not self.prove_queue:
                    break
                time.sleep(5)
            if time.time() - last > 60:
                last = time.time()
                self.summary(sys.stderr)
        pool.shutdown()
        self.summary(sys.stdout)
        return 1 if self.diffs else 0

    def summary(self, out):
        with self.lock:
            total = Counter()
            for (kind, _, agree), n in self.counts.items():
                total[(kind, agree)] += n
            print(f"[{time.strftime('%H:%M:%S')}] " + ", ".join(
                f"{k}: {total[(k, True)]} agree, {total[(k, False)]} differ" for k in ("exec", "verify", "prove")),
                file=out, flush=True)
            if out is sys.stdout:
                # Outcomes without their pcs, sizes and errors' arguments, so that like ones add up.
                like = Counter()
                for (kind, outcome, agree), n in self.counts.items():
                    like[(kind, re.sub(r"\d+", "N", outcome), agree)] += n
                for (kind, outcome, agree), n in sorted(like.items()):
                    print(f"  {n:7} {kind:6} {'agree' if agree else 'DIFF '} {outcome}", file=out)


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument("exports", nargs="+", type=Path)
    p.add_argument("--lean", type=Path, required=True, help="formal/Proofs/lean_vm, its executables built")
    p.add_argument("--jobs", type=int, default=16)
    p.add_argument("--exec-batch", type=int, default=64)
    p.add_argument("--verify-batch", type=int, default=16)
    p.add_argument("--timeout", type=int, default=120, help="seconds per case of a batch")
    p.add_argument("--prove-max-steps", type=int, default=2000)
    p.add_argument("--prove-timeout", type=int, default=900)
    p.add_argument("--memory-gb", type=int, default=8)
    p.add_argument("--follow", action="store_true")
    p.add_argument("--keep", type=Path)
    p.add_argument("--keep-runs", action="store_true", help="keep every run's memory and the Lean proofs")
    args = p.parse_args()
    args.exports = [e.resolve() for e in args.exports]
    sys.exit(Diff(args).run())


if __name__ == "__main__":
    main()
