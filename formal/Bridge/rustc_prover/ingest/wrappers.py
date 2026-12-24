#!/usr/bin/env python3
"""The committed wrappers of the prover pin's ingested functions (`wrappers.sh`).

Usage: wrappers.py USES REJECTED DEMANGLER OUT [PARTS]

Writes, under OUT (Bridge's directory), `rustc_prover/ingest/prover-names.txt`: each component function's symbol (a
function of `gaps.py`'s rules and closures; not the standard library or the runtime, and each function of `RUNTIME`),
its Lean name, its directory and whether it is ingested (Kraken parses its every instruction), and for a function of
`CUT` also the label where its ingested prefix ends (`faithful.sh` compares that prefix). With PARTS
(`Parts.lean`'s table of the functions whose ingestion splits into `Part<p>` modules), also the wrappers
`ProverX64V3Clmul/Code/<Dir>/<Short>.lean` of the ingested functions: one module per function, or for a split function
also `<Short>/Names.lean` and `<Short>/Part<p>.lean`, so that its parts build in parallel (a function of `CUT`, up to
the label where its tail Kraken does not parse begins, `ingest_x64_prover_cut`); and then checks `callees.txt`
(`gaps.check_callees`): every function the ingested code calls and does not ingest has a contract of the prover's
statement, or is listed as `unproved`.
"""

import collections
import os
import re
import subprocess
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gaps import check_callees, components, owner_frags  # noqa: E402

DIRS = {"C1": "Field", "C2": "Keccak", "C3": "Transcript", "C4": "Ntt", "C5": "Commit", "C6": "Execute",
        "C7": "Witness", "C8": "Bus", "C9": "KeccakGkr", "C10": "Whir", "C11": "Prove", "C12": "Pool",
        "C13": "Verifier", "C14": "Isa", "C15": "Std"}
STD = DIRS["C15"]
TIER = "_x86v3clmul"
# Standard-library functions the runtime's proofs ingest, by symbol: (Lean name, directory, label of the tail
# dropped). The tail is the part Kraken does not parse and the proofs do not enter.
CUT = {
    "_RNvNtNtNtNtCs8ZKwes1zzDd_3std3sys12thread_local11destructors10linux_like8register":
        ("Register", "Runtime", ".LBB1017_2"),
}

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
    ("_RINvNvMs2_NtCsgFX3jaOk65H_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6Global"
     "ECsd8h9mZOP97a_3isa", "ReserveIsa"),
    ("_RNvMs5_NtCsgFX3jaOk65H_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsd8h9mZOP97a_3isa", "FinishGrowIsa"),
]


def camel(word: str) -> str:
    return "".join(p[:1].upper() + p[1:] for p in re.split(r"[^A-Za-z0-9]+", word) if p)


def owner_path(demangled: str, comp: str) -> str:
    """The path in `demangled` that assigns it `comp` (`gaps.components`), up to the next generic or separator."""
    frags = [x for x in owner_frags(comp) if x in demangled]
    if not frags:  # code a closure takes from the runtime (`rt`): named by its own path
        return ""
    start = min(demangled.find(x) for x in frags)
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


def write_wrappers(out: str, sym: str, name: str, d: str, dm: str, parts: int, lbl: str) -> None:
    """The wrappers of one ingested function, of `parts` parts: each module's imports and its `ingest_x64_prover`."""
    mod = f"Bridge.ProverX64V3Clmul.Code.{d}.{name}"
    base = os.path.join(out, "ProverX64V3Clmul", "Code", d, name)
    if parts == 1:
        modules = [(base, ["Kraken.X64.Syntax", "Bridge.Elf.Infix"], "", "")]
    else:
        names = f"{mod}.Names"
        modules = [(os.path.join(base, "Names"), [], " \"Names\"", ", its symbols"),
                   *((os.path.join(base, f"Part{p}"), [names, "Kraken.X64.Syntax", "Bridge.Elf.Infix"], f' "Part{p}"',
                      f", part {p}") for p in range(parts)),
                   (base, [names, *(f"{mod}.Part{p}" for p in range(parts)), "Bridge.Elf.Infix"], f' "{name}"',
                    f", from its {parts} parts")]
    for path, imports, arg, what in modules:
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path + ".lean", "w", encoding="utf-8") as f:
            f.write(
                "module\n\n"
                + "".join(f"public import {i}\n" for i in imports)
                + "public meta import Bridge.RustcIngest.X64\n\n"
                "/-!\n"
                f"# Ingested rustc code: `{dm}`{what}\n\n"
                "Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover` elaborates "
                f"`ProverX64V3Clmul.{d}.{name}.code` from the\nassembly `rustc_prover/build.sh` writes. "
                "`wrappers.sh --check` fails when this file is stale.\n"
                "-/\n\n"
                f'ingest_x64_prover "{d}" "{sym}" "{name}" "{lbl}"{arg}\n'
            )


def write_cut(out: str, sym: str, name: str, d: str, dm: str, cut: str) -> None:
    """The wrapper of a function of `CUT`: its lines up to the label `cut`, by `ingest_x64_prover_cut`."""
    path = os.path.join(out, "ProverX64V3Clmul", "Code", d, f"{name}.lean")
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8") as f:
        f.write(
            "module\n\n"
            "public import Kraken.X64.Syntax\n"
            "public import Bridge.Elf.Infix\n"
            "public meta import Bridge.RustcIngest.X64Cut\n\n"
            "/-!\n"
            f"# Ingested rustc code: `{dm}`\n\n"
            "Written by `rustc_prover/ingest/wrappers.sh`. `ingest_x64_prover_cut` elaborates "
            f"`ProverX64V3Clmul.{d}.{name}.code` from the\nassembly `rustc_prover/build.sh` writes, up to the label "
            f"`{cut}` (the tail is not ingested). `wrappers.sh --check` fails when this file is stale.\n"
            "-/\n\n"
            f'ingest_x64_prover_cut "{d}" "{sym}" "{name}" "{cut}"\n'
        )


def main() -> None:
    uses_path, rejected_path, demangler, out = sys.argv[1:5]
    parts_path = sys.argv[5] if len(sys.argv) > 5 else None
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
        if sym in CUT:
            base, d, _ = CUT[sym]
            parses[sym] = True
        elif comps.get(sym) not in DIRS:
            continue
        else:
            d, base = DIRS[comps[sym]], short_name(demangled[sym], comps[sym])
        name, k = base, 1
        while (d, name) in taken:
            k += 1
            name = f"{base}{k}"
        taken[(d, name)] = sym
        rows.append((sym, name, d, parses[sym], demangled[sym]))
    for sym, name in RUNTIME:
        rows.append((sym, name, "Runtime", parses[sym], demangled[sym]))

    # Local labels are `.L<short>_k`: a short name two directories share would name two functions' labels alike (one of
    # them could never be placed in the program), so those functions' labels get the directory in front. The standard
    # library's instances (`Std`, whose names repeat the other directories' library code) always get it, so that they
    # change no other function's labels.
    dirs_of: dict[str, set[str]] = {}
    for _, name, d, _, _ in rows:
        if d != STD:
            dirs_of.setdefault(name, set()).add(d)
    lbl = {(d, name): (d + name if d == STD or len(dirs_of[name]) > 1 else name) for _, name, d, _, _ in rows}
    seen: dict[str, str] = {}
    for sym, name, d, ok, _ in rows:
        if ok and seen.setdefault(lbl[(d, name)], sym) != sym:
            sys.exit(f"{sym} and {seen[lbl[(d, name)]]} have the same local label prefix {lbl[(d, name)]}")

    if parts_path is not None:
        parts = {l.split()[0]: int(l.split()[1]) for l in open(parts_path, encoding="utf-8")}
        for sym, name, d, ok, dm in rows:
            if sym in CUT:
                write_cut(out, sym, name, d, dm, CUT[sym][2])
            elif ok:
                write_wrappers(out, sym, name, d, dm, parts.get(sym, 1), lbl[(d, name)])
    with open(os.path.join(out, "rustc_prover", "ingest", "prover-names.txt"), "w", encoding="utf-8") as f:
        f.write("# Written by rustc_prover/ingest/wrappers.sh. SYMBOL NAME DIR INGESTED (1, or 0 if Kraken rejects an\n"
                "# instruction of it).\n"
                "# A function ingested up to a label (CUT in wrappers.py) has that label in a fifth column.\n")
        for sym, name, d, ok, _ in sorted(rows, key=lambda r: (r[2], r[1])):
            cut = f" {CUT[sym][2]}" if sym in CUT else ""
            f.write(f"{sym} {name} {d} {int(ok)}{cut}\n")
    n = sum(1 for r in rows if r[3])
    print(f"{n} of {len(rows)} component functions ingested", file=sys.stderr)
    if parts_path is not None:
        calls = os.path.join(os.path.dirname(uses_path), "calls.tsv")
        errors, unproved = check_callees({r[0] for r in rows if r[3]}, calls)
        for e in errors:
            print(f"callees.txt: {e}", file=sys.stderr)
        if errors:
            sys.exit(f"callees.txt: {len(errors)} errors")
        print(f"callees.txt: every callee the ingested code leaves out is listed, {unproved} of them unproved",
              file=sys.stderr)


if __name__ == "__main__":
    main()
