"""Differential fuzzing of the Lean verifier against the deployed Rust verifier on real proofs.

The fixtures under ../../leanvm/Proofs/zkvm/tests/fixtures/verifier/ are proofs of the leanVM Rust prover
(scripts/export-verifier-fixtures-rust.sh): a bytecode, a public input and the proof, its bytes
(`proof.bin`). This driver mutates every fixture and runs, on the honest proof and on every
mutation,

  * the Lean verifier, `lake exe leanvm-verify` (../../leanvm/Proofs/executable/cli/LeanvmVerify.lean): the statement's verifier
    compiled, in `--batch` processes of consecutive cases (a case a batch leaves without a verdict
    runs alone);
  * the Rust verifier, scripts/rust-verifier-cli (`verifier::verify_execution` of leanVM's
    `crates/verifier`, the deployed one), in one `--batch` process.

It fails if the Lean and the Rust verdicts ever differ, and prints a table of verdicts by
mutation class. A Rust panic or a Lean crash counts as a rejection but is reported.

The mutation positions come from the Lean verifier's run of the honest proof (`leanvm-verify
--events`, ../../leanvm/Proofs/executable/cli/LeanvmVerify.lean): what it reads, in order, runs of scalars, commitment roots,
proof-of-work nonces and openings (`layout`). Each structured case changes one thing:

  scalar      one bit of one scalar of each run of scalars: the first, the middle or the last in
              turn, the low bit of limb 0 or the top bit of limb 1 in turn;
  root        the low bit of either limb of a root half;
  nonce       one bit of each proof-of-work nonce: the low bit, the top bit of limb 0 or a bit of
              limb 1 in turn;
  opening     one bit of the first and the last opening's first row word, last row word, first
              sibling, last sibling, and of a random byte;
  shape       of the first and the last opening: a row word dropped, a zero word inserted, a
              sibling dropped, a zero sibling inserted before the siblings or after them, two rows
              or two siblings swapped; the last opening dropped or repeated;
  public      one bit of a public input byte (0, 15, 16, 31);
  rows        a table's announced row count one fewer, one more, zero, its full height and above
              the cap, which moves its padding rows (or its height);
  bytecode    one bit of the first, the first nonzero, a middle and the last bytecode byte;
  length      truncations and appends of every file (bytes, words, scalars, digests).

The random cases, from `--seed`, are single random bit flips anywhere (weighted by file size),
random multi-byte corruptions (several bytes, or one random run of bytes), a random scalar
replaced by a random element or by zero, two scalars of one run swapped, a random row word or
sibling replaced, the proof cut at a random length, and a random word, scalar or digest of bytes
deleted or inserted; a random edit that leaves the proof unchanged is drawn again.

Usage (from formal/apps/aggregation; the two verifiers built first, see below):
  python3 -I scripts/fuzz-verifier.py ../../leanvm/Proofs/zkvm/tests/fixtures/verifier \\
      [--mutations 250] [--seed 1] [--jobs 8] [--keep <dir>] [fixture ...]

  ( cd ../../leanvm/Proofs/executable && ulimit -v 40000000 && lake build leanvm-verify )
  cargo build --release --manifest-path scripts/rust-verifier-cli/Cargo.toml

The Rust verifier is this repository's (`crates/verifier`).

`--mutations` is the number of cases per fixture, structured ones first, then random ones up to
it. Every child process runs under an address-space limit (`--memory-gb`, default 40). The
mutated files of every case on which the verifiers disagree are kept under `--keep` (default: a
new directory under the system temporary directory), with a `case.txt` saying what was changed;
`--log` writes one line per case.
"""

import argparse
import json
import random
import re
import shutil
import subprocess
import sys
import tempfile
import time
import zlib
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from proofio import batch, limit

ROOT = Path(__file__).resolve().parent.parent
LEAN_EXE = ROOT.parents[1] / "leanvm" / "Proofs" / "executable" / ".lake" / "build" / "bin" / "leanvm-verify"
RUST_EXE = ROOT / "scripts" / "target" / "release" / "leanvm-rust-verify"

B, I, P = "bytecode.bin", "public_input.bin", "proof.bin"
FILES = (B, I, P)


# The honest proof's mutation positions ----------------------------------------------------------


def missing_siblings(positions: list, level: int) -> int:
    """How many nodes of a level, among those the paths from `positions` climb through, have a
    sibling no path gives: the digests an opening carries for that level."""
    nodes = {position >> level for position in positions}
    return sum(node ^ 1 not in nodes for node in nodes)


def layout(exe: Path, directory: Path) -> dict:
    """Where the Lean verifier's run of the honest proof (`leanvm-verify --events`) reads what the
    fuzz mutates, as byte offsets in the proof: the runs of scalars `(offset, count)`, the roots,
    the nonces `(offset, bits)`, and each opening's row width in words, row count, sibling count
    and bytes. The scalars, nonces and roots are read from the front, the openings from the back, a
    row or a sibling at a time: an opening's `end` is the end of its first row, `rows_at` the start
    of its last row and the end of its first sibling, and `start` the start of its last sibling."""
    run = subprocess.run([str(exe), "--events", *(str(directory / name) for name in FILES)],
                         capture_output=True, text=True)
    if run.returncode != 0:
        sys.exit(f"{directory}: leanvm-verify --events failed: {run.stderr.strip()}")
    traced = json.loads(run.stdout)
    at, back = 0, traced["length"]
    out = {"runs": [], "roots": [], "nonces": [], "openings": [], "length": traced["length"]}
    for kind, *fields in traced["events"]:
        if kind == "scalars":
            out["runs"].append((at, fields[0]))
            at += 16 * fields[0]
        elif kind == "nonce":
            out["nonces"].append((at, fields[0]))
            at += 16
        elif kind == "root":
            out["roots"].append(at)
            at += 32
        else:
            height, _, row, positions = fields
            distinct = sorted(set(positions))
            digests = sum(missing_siblings(distinct, level) for level in range(height))
            rows_at = back - 8 * row * len(distinct)
            out["openings"].append({"start": rows_at - 32 * digests, "row": row, "rows": len(distinct),
                                    "rows_at": rows_at, "digests": digests, "end": back})
            back = rows_at - 32 * digests
    if at != back:
        sys.exit(f"{directory}: the events' cursors end at bytes {at} and {back} of the proof's {traced['length']}")
    return out


# Mutations --------------------------------------------------------------------------------------
#
# A case is (category, label, edits); an edit is one of
#   ("flip", file, offset, mask)               XOR a mask into a byte;
#   ("set", file, offset, bytes)               overwrite bytes;
#   ("splice", file, offset, delete, bytes)    delete bytes there and insert others;
#   ("truncate", file, n)                      drop the last n bytes;
#   ("append", file, bytes)                    append bytes.
# Splices of one case are applied from the last offset to the first.


def flip(file, offset, bit=0):
    return ("flip", file, offset, 1 << bit)


def opening_cases(openings: list, data: dict, rng: random.Random) -> list:
    """The openings' and the shapes' cases, on the first and the last opening."""
    proof = data[P]
    cases = []
    for index in sorted({0, len(openings) - 1}):
        o = openings[index]
        start, rows_at, end, word = o["start"], o["rows_at"], o["end"], 8 * o["row"]
        # Read from the back, the first row ends the opening and the first sibling ends at `rows_at`.
        first_row, first_sibling = end - word, rows_at - 32
        cases += [
            ("opening", f"opening {index} first row, word 0", [flip(P, first_row)]),
            ("opening", f"opening {index} last row, last word, top bit", [flip(P, rows_at + word - 1, 7)]),
            ("opening", f"opening {index} random byte", [flip(P, rng.randrange(start, end), rng.randrange(8))]),
            ("shape", f"opening {index} first row word dropped", [("splice", P, first_row, 8, b"")]),
            ("shape", f"opening {index} zero word inserted before the rows", [("splice", P, end, 0, bytes(8))]),
            ("shape", f"opening {index} zero sibling inserted before the siblings", [("splice", P, rows_at, 0, bytes(32))]),
            ("shape", f"opening {index} zero sibling inserted after the siblings", [("splice", P, start, 0, bytes(32))]),
        ]
        if o["digests"] >= 1:
            cases += [
                ("opening", f"opening {index} first sibling", [flip(P, first_sibling)]),
                ("opening", f"opening {index} last sibling, top bit", [flip(P, start + 31, 7)]),
                ("shape", f"opening {index} last sibling dropped", [("splice", P, start, 32, b"")]),
            ]
        second_row = first_row - word
        if o["rows"] >= 2 and proof[second_row:first_row] != proof[first_row:end]:
            cases.append(("shape", f"opening {index} first two rows swapped",
                          [("set", P, second_row, proof[first_row:end] + proof[second_row:first_row])]))
        second_sibling = first_sibling - 32
        if o["digests"] >= 2 and proof[second_sibling:first_sibling] != proof[first_sibling:rows_at]:
            cases.append(("shape", f"opening {index} first two siblings swapped",
                          [("set", P, second_sibling, proof[first_sibling:rows_at] + proof[second_sibling:first_sibling])]))
    last = openings[-1]
    cases += [
        ("shape", "last opening dropped", [("splice", P, last["start"], last["end"] - last["start"], b"")]),
        ("shape", "last opening repeated", [("splice", P, last["start"], 0, proof[last["start"]:last["end"]])]),
    ]
    return cases


def structured_cases(events: dict, sizes: dict, data: dict, rng: random.Random) -> list:
    cases = [("honest", "the honest proof", [])]
    cases += opening_cases(events["openings"], data, rng)
    for index, at in enumerate(events["roots"]):
        for half in (0, 1):
            cases.append(("root", f"root {index} half {half} low bit", [flip(P, at + 16 * half)]))
            cases.append(("root", f"root {index} half {half} limb 1 bit 0", [flip(P, at + 16 * half + 8)]))
    for at in (0, 15, 16, 31):
        cases.append(("public", f"public input byte {at}", [flip(I, at)]))
    proof = data[P]
    for table in range(6):  # the announced row counts, scalars 1..6: the padding rows move
        at = 16 * (1 + table)
        rows = int.from_bytes(proof[at : at + 8], "little")
        full = 1 << max(rows - 1, 0).bit_length()
        changes = (("one fewer", rows - 1), ("one more", rows + 1), ("none", 0), ("a full table", full), ("above the cap", 2**32 + 1))
        for label, value in changes:
            if 0 <= value != rows:
                cases.append(("rows", f"table {table} rows {rows} -> {value} ({label})", [("set", P, at, value.to_bytes(8, "little"))]))
    bytecode = data[B]
    nonzero = next(i for i, b in enumerate(bytecode) if b)
    for label, at in (("byte 0", 0), (f"first nonzero byte {nonzero}", nonzero),
                      ("middle byte", len(bytecode) // 2), ("last byte", len(bytecode) - 1)):
        cases.append(("bytecode", f"bytecode {label}", [flip(B, at)]))
    length = [
        (P, "truncate", 1, "last byte dropped"),
        (P, "truncate", 8, "last word dropped"),
        (P, "truncate", 16, "last 16 bytes dropped"),
        (P, "truncate", 32, "last 32 bytes dropped"),
        (P, "truncate", sizes[P], "empty proof"),
        (P, "append", bytes(1), "zero byte appended"),
        (P, "append", bytes(8), "zero word appended"),
        (P, "append", bytes(16), "zero scalar appended"),
        (P, "append", rng.randbytes(16), "random scalar appended"),
        (P, "append", bytes(32), "zero digest appended"),
        (I, "truncate", 1, "public input cut by one byte"),
        (I, "append", bytes(1), "byte appended to the public input"),
        (B, "truncate", 8, "last bytecode word dropped"),
        (B, "truncate", 3, "bytecode cut mid-word"),
        (B, "append", bytes(8), "zero bytecode word appended"),
        (B, "append", bytes(sizes[B]), "bytecode doubled with zero words"),
        (B, "truncate", sizes[B] // 2, "bytecode halved"),
    ]
    for file, operation, argument, label in length:
        cases.append(("length", label, [(operation, file, argument)]))
    for index, (first, count) in enumerate(events["runs"]):
        at = first + 16 * (0, count // 2, count - 1)[index % 3]
        if index % 2 == 0:
            cases.append(("scalar", f"scalar at byte {at} limb 0 bit 0", [flip(P, at)]))
        else:
            cases.append(("scalar", f"scalar at byte {at} limb 1 bit 63", [flip(P, at + 15, 7)]))
    for index, (at, bits) in enumerate(events["nonces"]):
        label, edit = (("low bit", flip(P, at)), ("bit 63", flip(P, at + 7, 7)), ("limb 1 bit 0", flip(P, at + 8)))[index % 3]
        cases.append(("nonce", f"nonce at byte {at} ({bits} bits) {label}", [edit]))
    return cases


def random_case(events: dict, sizes: dict, data: dict, rng: random.Random):
    kind = rng.choices(["flip", "bytes", "run", "scalar", "zero", "swap", "word", "sibling", "cut", "delete", "insert"],
                       [25, 12, 8, 12, 8, 8, 8, 6, 4, 5, 4])[0]
    if kind == "flip":
        file = rng.choices(FILES, [sizes[f] for f in FILES])[0]
        at, bit = rng.randrange(sizes[file]), rng.randrange(8)
        return ("random-flip", f"{file} byte {at} bit {bit}", [flip(file, at, bit)])
    if kind == "bytes":
        file = rng.choices((I, P), [1, 6])[0]
        count = rng.randrange(2, 9)
        edits = [("set", file, rng.randrange(sizes[file]), bytes([rng.randrange(256)])) for _ in range(count)]
        return ("random-bytes", f"{file} {count} random bytes at {sorted(e[2] for e in edits)}", edits)
    if kind == "run":
        length = rng.randrange(2, 65)
        at = rng.randrange(sizes[P] - length)
        return ("random-run", f"bytes {at}..{at + length} random", [("set", P, at, rng.randbytes(length))])
    if kind == "cut":
        length = rng.randrange(sizes[P])
        return ("random-cut", f"the proof's first {length} bytes", [("truncate", P, sizes[P] - length)])
    if kind in ("delete", "insert"):
        length = rng.choice((8, 16, 32))
        at = rng.randrange(sizes[P] - length)
        if kind == "delete":
            return ("random-delete", f"bytes {at}..{at + length} deleted", [("splice", P, at, length, b"")])
        return ("random-insert", f"{length} random bytes inserted at {at}", [("splice", P, at, 0, rng.randbytes(length))])
    proof = data[P]
    if kind in ("scalar", "zero", "swap"):
        first, count = rng.choice([run for run in events["runs"] if run[1] >= (2 if kind == "swap" else 1)])
        if kind == "swap":
            i, j = (first + 16 * k for k in rng.sample(range(count), 2))
            return ("random-swap", f"scalars at bytes {i} and {j} swapped",
                    [("set", P, i, proof[j:j + 16]), ("set", P, j, proof[i:i + 16])])
        at = first + 16 * rng.randrange(count)
        if kind == "scalar":
            return ("random-scalar", f"scalar at byte {at} replaced by a random element", [("set", P, at, rng.randbytes(16))])
        return ("random-scalar", f"scalar at byte {at} replaced by zero", [("set", P, at, bytes(16))])
    index = rng.randrange(len(events["openings"]))
    o = events["openings"][index]
    if kind == "word" or o["digests"] == 0:
        at = o["rows_at"] + 8 * rng.randrange(o["row"] * o["rows"])
        return ("random-word", f"opening {index} row word at byte {at} replaced", [("set", P, at, rng.randbytes(8))])
    at = o["start"] + 32 * rng.randrange(o["digests"])
    return ("random-sibling", f"opening {index} sibling at byte {at} replaced", [("set", P, at, rng.randbytes(32))])


def apply(data: dict, edits: list) -> dict:
    """The mutated files, only those an edit touches."""
    out = {}
    splices = sorted((e for e in edits if e[0] == "splice"), key=lambda e: -e[2])
    for edit in [e for e in edits if e[0] != "splice"] + splices:
        file = edit[1]
        buffer = out.setdefault(file, bytearray(data[file]))
        if edit[0] == "flip":
            buffer[edit[2]] ^= edit[3]
        elif edit[0] == "set":
            buffer[edit[2]:edit[2] + len(edit[3])] = edit[3]
        elif edit[0] == "splice":
            buffer[edit[2]:edit[2] + edit[3]] = edit[4]
        elif edit[0] == "truncate":
            del buffer[len(buffer) - edit[2]:]
        elif edit[0] == "append":
            buffer.extend(edit[2])
    return {file: bytes(buffer) for file, buffer in out.items()}


def describe(edit) -> str:
    if edit[0] == "flip":
        return f"flip {edit[1]} {edit[2]} 0x{edit[3]:02x}"
    if edit[0] == "set":
        return f"set {edit[1]} {edit[2]} {edit[3].hex() if len(edit[3]) <= 64 else f'({len(edit[3])} bytes)'}"
    if edit[0] == "splice":
        return f"splice {edit[1]} {edit[2]} -{edit[3]} +{edit[4].hex() if len(edit[4]) <= 64 else f'({len(edit[4])} bytes)'}"
    if edit[0] == "truncate":
        return f"truncate {edit[1]} {edit[2]}"
    return f"append {edit[1]} {edit[2].hex() if len(edit[2]) <= 64 else f'({len(edit[2])} bytes)'}"


# Running the verifiers --------------------------------------------------------------------------


def run_lean(exe: Path, paths: list, memory: int, timeout: int) -> tuple:
    start = time.monotonic()
    try:
        run = subprocess.run([str(exe), *map(str, paths)], capture_output=True, text=True, timeout=timeout,
                             preexec_fn=limit(memory))
    except subprocess.TimeoutExpired:
        return "timeout", f"no verdict after {timeout} s", time.monotonic() - start
    elapsed = time.monotonic() - start
    message = (run.stdout.strip().splitlines() or [""])[-1]
    if run.returncode == 0 and message == "verification succeeded":
        verdict = "accept"
    elif run.returncode == 1 and message == "verification failed":
        verdict = "reject"
    else:
        verdict = "crash"
        message = f"exit {run.returncode}: {(run.stdout + run.stderr).strip()[-300:]}"
    if "PANIC" in run.stderr:
        message += f" [Lean panic: {run.stderr.strip()[-300:]}]"
    return verdict, message, elapsed


def run_lean_batch(exe: Path, cases: list, memory: int, timeout: int) -> None:
    """`run_lean` on each case, the cases in one `leanvm-verify --batch` process: the start (the
    executable's module initialization) paid once. A case the batch leaves without a verdict (a
    crash, the batch's time out) runs again alone, as do the cases after it."""
    text = "".join("\t".join(map(str, case["paths"])) + "\n" for case in cases)
    try:
        run = subprocess.run([str(exe), "--batch"], input=text, capture_output=True, text=True,
                             timeout=timeout * len(cases), preexec_fn=limit(memory))
        lines, stderr = run.stdout.splitlines(), run.stderr
    except subprocess.TimeoutExpired:
        lines, stderr = [], ""
    # what each case printed on standard error, after its `case <n>` line
    parts = re.split(r"^case (\d+)\n", stderr, flags=re.M)
    errors = {int(parts[k]): parts[k + 1] for k in range(1, len(parts), 2)}
    for index, case in enumerate(cases):
        if index >= len(lines):
            case["lean"], case["lean_message"], case["lean_time"] = run_lean(exe, case["paths"], memory, timeout)
            continue
        message, _, milliseconds = lines[index].rpartition("\t")
        if message == "verification succeeded":
            verdict = "accept"
        elif message == "verification failed":
            verdict = "reject"
        else:
            verdict = "crash"
        error = errors.get(index, "")
        if "PANIC" in error:
            message += f" [Lean panic: {error.strip()[-300:]}]"
        case["lean"], case["lean_message"], case["lean_time"] = verdict, message, int(milliseconds or 0) / 1000


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("fixtures", type=Path, help="directory of fixtures (../../leanvm/Proofs/zkvm/tests/fixtures/verifier)")
    parser.add_argument("only", nargs="*", help="fixtures to fuzz (default: every one)")
    parser.add_argument("--mutations", type=int, default=250, help="cases per fixture, the honest one included")
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--jobs", type=int, default=8, help="Lean verifiers run at once")
    parser.add_argument("--lean-exe", type=Path, default=LEAN_EXE)
    parser.add_argument("--rust-exe", type=Path, default=RUST_EXE)
    parser.add_argument("--memory-gb", type=int, default=40, help="address-space limit of every child process")
    parser.add_argument("--timeout", type=int, default=900, help="seconds per Lean run")
    parser.add_argument("--keep", type=Path, help="where to keep the files of disagreeing cases")
    parser.add_argument("--log", type=Path, help="write one line per case here")
    arguments = parser.parse_args()
    fixtures = arguments.fixtures.resolve()
    for exe in (arguments.lean_exe, arguments.rust_exe):
        if not exe.exists():
            sys.exit(f"{exe} is not built; see the usage in {Path(__file__).name}")
    names = arguments.only or sorted(p.name for p in fixtures.iterdir() if p.is_dir())
    scratch = Path(tempfile.mkdtemp(prefix="fuzz-verifier-"))
    keep = arguments.keep or Path(tempfile.mkdtemp(prefix="fuzz-verifier-divergent-"))
    cases = []
    try:
        for name in names:
            directory = fixtures / name
            data = {file: (directory / file).read_bytes() for file in FILES}
            sizes = {file: len(content) for file, content in data.items()}
            events = layout(arguments.lean_exe, directory)
            print(f"{name}: {sizes[P]} proof bytes, {sum(count for _, count in events['runs'])} scalars in "
                  f"{len(events['runs'])} runs, {len(events['roots'])} roots, {len(events['nonces'])} nonces, "
                  f"{len(events['openings'])} openings of {[o['rows'] for o in events['openings']]} rows and "
                  f"{[o['digests'] for o in events['openings']]} siblings", file=sys.stderr)
            rng = random.Random(arguments.seed * 1_000_003 + zlib.crc32(name.encode()))
            generated = structured_cases(events, sizes, data, rng)[:arguments.mutations]
            while len(generated) < arguments.mutations:
                case = random_case(events, sizes, data, rng)
                # A random edit can leave the proof as it was (a zero scalar zeroed, equal scalars
                # swapped); draw again, so that every random case is a different proof.
                if any(content != data[file] for file, content in apply(data, case[2]).items()):
                    generated.append(case)
            for index, (category, label, edits) in enumerate(generated):
                mutated = apply(data, edits)
                case_dir = scratch / name / str(index)
                case_dir.mkdir(parents=True)
                paths = []
                for file in FILES:
                    if file in mutated:
                        (case_dir / file).write_bytes(mutated[file])
                        paths.append(case_dir / file)
                    else:
                        paths.append(directory / file)
                cases.append({"fixture": name, "index": index, "category": category, "label": label,
                              "edits": edits, "paths": paths, "dir": case_dir})
        print(f"{len(cases)} cases; Rust verifier ...", file=sys.stderr)
        start = time.monotonic()
        verdicts = batch(arguments.rust_exe, [case["paths"] for case in cases], arguments.memory_gb, strict=True)
        for case, verdict in zip(cases, verdicts):
            case["rust"], _, case["rust_reason"] = verdict.partition(" ")
        rust_time = time.monotonic() - start
        print(f"Rust: {rust_time:.1f} s for {len(cases)} cases; Lean verifier ({arguments.jobs} at once) ...",
              file=sys.stderr)

        done = Counter()

        def lean_job(chunk):
            run_lean_batch(arguments.lean_exe, chunk, arguments.memory_gb, arguments.timeout)
            for case in chunk:
                done["lean"] += 1
                agree = "ok" if case["lean"] == case["rust"] or {case["lean"], case["rust"]} <= {"reject", "panic", "crash"} else "DIFFER"
                print(f"[{done['lean']}/{len(cases)}] {case['fixture']} #{case['index']} {case['category']}: "
                      f"{case['label']}: Lean {case['lean']} ({case['lean_time']:.1f} s), Rust {case['rust']} "
                      f"{case['rust_reason']} [{agree}]", file=sys.stderr, flush=True)

        # Batches of consecutive cases, four per job, so that the jobs stay busy to the end.
        size = max(1, -(-len(cases) // (4 * arguments.jobs)))
        start = time.monotonic()
        with ThreadPoolExecutor(arguments.jobs) as pool:
            futures = [pool.submit(lean_job, cases[k:k + size]) for k in range(0, len(cases), size)]
            for future in futures:
                future.result()
        lean_time = time.monotonic() - start

        # Verdicts: a Rust panic or a Lean crash is a rejection, but counted on its own.
        def accepted(verdict):
            return verdict == "accept"

        differ = [c for c in cases if accepted(c["lean"]) != accepted(c["rust"])]
        table = defaultdict(Counter)
        for case in cases:
            row = table[(case["fixture"], case["category"])]
            row["cases"] += 1
            row["both accept"] += accepted(case["lean"]) and accepted(case["rust"])
            row["both reject"] += not accepted(case["lean"]) and not accepted(case["rust"])
            row["Lean only accepts"] += accepted(case["lean"]) and not accepted(case["rust"])
            row["Rust only accepts"] += accepted(case["rust"]) and not accepted(case["lean"])
            row["Rust panic"] += case["rust"] == "panic"
            row["Lean crash/timeout"] += case["lean"] in ("crash", "timeout")
            row["Lean seconds"] += case["lean_time"]
        columns = ["cases", "both accept", "both reject", "Lean only accepts", "Rust only accepts", "Rust panic",
                   "Lean crash/timeout", "Lean seconds"]
        header = ["fixture", "class", *columns]
        rows = [[fixture, category, *(f"{table[(fixture, category)][c]:.0f}" for c in columns)]
                for fixture, category in sorted(table)]
        totals = Counter()
        for row in table.values():
            totals.update(row)
        rows.append(["all", "all", *(f"{totals[c]:.0f}" for c in columns)])
        widths = [max(len(r[i]) for r in [header, *rows]) for i in range(len(header))]
        print()
        for row in [header, ["-" * w for w in widths], *rows]:
            print("  ".join(cell.ljust(w) if i < 2 else cell.rjust(w) for i, (cell, w) in enumerate(zip(row, widths))))
        reasons = Counter(c["rust_reason"] or "accepted" for c in cases)
        print("\nRust verdicts by reason:")
        for reason, count in reasons.most_common():
            print(f"  {count:5}  {reason}")
        accepted_mutations = [c for c in cases if c["category"] != "honest" and accepted(c["lean"]) and accepted(c["rust"])]
        if accepted_mutations:
            print("\nMutations BOTH verifiers accept:")
            for case in accepted_mutations:
                print(f"  {case['fixture']} #{case['index']}: {case['label']}: {'; '.join(map(describe, case['edits']))}")
        print(f"\nRust {rust_time:.1f} s (one process); Lean {totals['Lean seconds']:.0f} s of runs, "
              f"{lean_time:.0f} s wall at {arguments.jobs} jobs")
        if arguments.log:
            with arguments.log.open("w") as log:
                for c in cases:
                    log.write("\t".join([c["fixture"], str(c["index"]), c["category"], c["label"], c["lean"],
                                         f"{c['lean_time']:.1f}", c["rust"], c["rust_reason"],
                                         "; ".join(map(describe, c["edits"]))]) + "\n")
        for case in differ:
            target = keep / case["fixture"] / str(case["index"])
            target.mkdir(parents=True, exist_ok=True)
            for path in case["paths"]:
                shutil.copy(path, target / Path(path).name)
            (target / "case.txt").write_text(
                f"fixture {case['fixture']} case {case['index']} ({case['category']}): {case['label']}\n"
                + "".join(describe(e) + "\n" for e in case["edits"])
                + f"Lean {case['lean']}: {case['lean_message']}\nRust {case['rust']}: {case['rust_reason']}\n")
        for case in differ:
            print(f"DIFFER {case['fixture']} #{case['index']} {case['label']}: Lean {case['lean']}, "
                  f"Rust {case['rust']} {case['rust_reason']} (kept in {keep / case['fixture'] / str(case['index'])})")
        print(f"\n{len(differ)} Lean/Rust verdict difference(s) in {len(cases)} cases")
        sys.exit(1 if differ else 0)
    finally:
        shutil.rmtree(scratch, ignore_errors=True)
        if keep != arguments.keep and not any(keep.iterdir()):
            keep.rmdir()


if __name__ == "__main__":
    main()
