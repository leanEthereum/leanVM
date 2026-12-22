#!/usr/bin/env python3
"""The committed wrappers of the prover pin's ingested functions (`wrappers.sh`).

Usage: wrappers.py USES REJECTED DEMANGLER OUT

Writes, under OUT (Bridge's directory), `ProverX64V3Clmul/Code/<Dir>/<Short>.lean` for each function of a component
(`gaps.py`'s rules and closures; not the standard library or the runtime) and each function of `RUNTIME` whose every
instruction Kraken parses, and
`rustc_prover/ingest/prover-names.txt`: each component function's symbol, its Lean name, its directory and whether it
is ingested.
"""

import collections
import os
import re
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gaps import components, owner_frags  # noqa: E402

DIRS = {"C1": "Field", "C2": "Keccak", "C3": "Transcript", "C4": "Ntt", "C5": "Commit", "C6": "Execute",
        "C7": "Witness", "C8": "Bus", "C9": "KeccakGkr", "C10": "Whir", "C11": "Prove", "C12": "Pool",
        "C13": "Verifier"}
TIER = "_x86v3clmul"
# The functions whose generated lemmas exceed Lean's default `maxRecDepth` (512), and the depth their wrapper sets.
REC_DEPTH = {"_RNvNtCs2L9M1WNSt1a_8verifier6layout6tables": 4096}

# Standard-library functions compiled into a component's crate that the proofs prove against a contract of their own
# (`ProverAsm/Statement/RawVec.lean`): symbol and Lean name, in `Runtime`.
RUNTIME = [
    ("_RINvNvMs2_NtCsgFX3jaOk65H_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6Global"
     "ECsfRVUItdVKpH_23lean_vm_core_x86v3clmul", "ReserveCore"),
    ("_RNvMs5_NtCsgFX3jaOk65H_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsfRVUItdVKpH_23lean_vm_core_x86v3clmul",
     "FinishGrowCore"),
    ("_RINvNvMs2_NtCsgFX3jaOk65H_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6Global"
     "ECsfJm4CibwiLm_29fiat_shamir_prover_x86v3clmul", "ReserveFiatShamir"),
    ("_RNvMs5_NtCsgFX3jaOk65H_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsfJm4CibwiLm_29fiat_shamir_prover_x86v3clmul",
     "FinishGrowFiatShamir"),
]


def camel(word: str) -> str:
    return "".join(p[:1].upper() + p[1:] for p in re.split(r"[^A-Za-z0-9]+", word) if p)


def owner_path(demangled: str, comp: str) -> str:
    """The path in `demangled` that assigns it `comp` (`gaps.components`), up to the next generic or separator."""
    frags = owner_frags(comp)
    start = min(demangled.find(x) for x in frags if x in demangled)
    return re.split(r"[<>, ;\[\]()]", demangled[start:], maxsplit=1)[0]


def short_name(demangled: str, comp: str) -> str:
    """A Lean name: the last two segments of the path that owns the function, closures numbered; for a generic
    instance of a library function (a pool entry, an iterator, a shim) on that path, the library function's name
    after it."""
    outer = plain_name(demangled)
    owner = owner_path(demangled, comp)
    if demangled.replace(TIER, "").lstrip("<").startswith(owner.replace(TIER, "")):
        return outer
    segs = [x for x in owner.replace(TIER, "").split("::") if x]
    inner = camel("_".join(re.sub(r"\{closure#(\d+)\}", r"closure\1", x) for x in segs[-2:]))
    return inner + camel(plain_segments(demangled)[-1]) if inner else outer


def plain_name(demangled: str) -> str:
    """A Lean name from a demangled path: its last two plain segments."""
    segs = plain_segments(demangled)
    return camel("_".join(segs[-2:])) or "Fn"


def plain_segments(demangled: str) -> list[str]:
    """The segments of a demangled path, closures numbered, generic arguments dropped."""
    s = demangled.replace(TIER, "")
    # Generic arguments and impl headers: keep the outermost path.
    depth, plain = 0, []
    for ch in s:
        if ch == "<":
            depth += 1
            if depth == 1:
                plain.append("<")
        elif ch == ">":
            depth -= 1
        elif depth <= 1:
            plain.append(ch)
    s = "".join(plain)
    s = re.sub(r"\{closure#(\d+)\}", r"closure\1", s)
    s = re.sub(r"\{shim:[^}]*\}", "shim", s)
    return [x for x in re.split(r"::|<| as |>", s) if x and not x.startswith("{")] or ["fn"]


def main() -> None:
    uses_path, rejected_path, demangler, out = sys.argv[1:5]
    rejected = {"  ".join(l.rstrip("\n").split("\t")[:-1]) for l in open(rejected_path, encoding="utf-8")}
    parses = collections.defaultdict(lambda: True)
    for line in open(uses_path, encoding="utf-8"):
        form, fn, _ = line.rstrip("\n").split("\t")
        if fn == "None":
            continue
        parses[fn] = parses[fn] and form not in rejected
    syms = sorted(parses)
    dem = subprocess.run([demangler], input="\n".join(syms), capture_output=True, text=True, check=True).stdout
    demangled = dict(zip(syms, dem.splitlines()))
    comps = components(syms, demangled, os.path.join(os.path.dirname(uses_path), "calls.tsv"))

    taken: dict[tuple[str, str], str] = {}
    rows = []
    for sym in syms:
        comp = comps[sym]
        if comp not in DIRS:
            continue
        d, base = DIRS[comp], short_name(demangled[sym], comp)
        name, k = base, 1
        while (d, name) in taken:
            k += 1
            name = f"{base}{k}"
        taken[(d, name)] = sym
        rows.append((sym, name, d, parses[sym], demangled[sym]))
    for sym, name in RUNTIME:
        rows.append((sym, name, "Runtime", parses[sym], demangled[sym]))

    code = os.path.join(out, "ProverX64V3Clmul", "Code")
    for sym, name, d, ok, dm in rows:
        if not ok:
            continue
        path = os.path.join(code, d, f"{name}.lean")
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "w", encoding="utf-8") as f:
            f.write(
                "module\n\n"
                "public import Kraken.X64.Syntax\n"
                "public import Bridge.Elf.Infix\n"
                "public meta import Bridge.RustcIngest.X64\n\n"
                "/-!\n"
                f"# Ingested rustc code: `{dm}`\n\n"
                "Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates "
                f"`ProverX64V3Clmul.{d}.{name}.code` from the\nassembly `rustc_prover/build.sh` writes. "
                "`wrappers.sh --check` fails when this file is stale.\n"
                "-/\n\n"
                + (f"set_option maxRecDepth {REC_DEPTH[sym]} in\n" if sym in REC_DEPTH else "")
                + f'ingest_x64_prover "{d}" "{sym}" "{name}"\n'
            )
    with open(os.path.join(out, "rustc_prover", "ingest", "prover-names.txt"), "w", encoding="utf-8") as f:
        f.write("# Written by rustc_prover/ingest/wrappers.sh. SYMBOL NAME DIR INGESTED (1, or 0 if Kraken rejects an\n"
                "# instruction of it).\n")
        for sym, name, d, ok, _ in sorted(rows, key=lambda r: (r[2], r[1])):
            f.write(f"{sym} {name} {d} {int(ok)}\n")
    n = sum(1 for r in rows if r[3])
    print(f"{n} of {len(rows)} component functions ingested", file=sys.stderr)


if __name__ == "__main__":
    main()
