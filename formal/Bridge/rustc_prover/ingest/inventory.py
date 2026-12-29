#!/usr/bin/env python3
"""The inventory of the x86-64 prover pin: its ingested functions and its read-only tables, as Lean lists.

Usage: inventory.py [--check]

Writes three modules of `Bridge/ProverAsm/StatementX64/`, or with `--check` fails when one is stale:

- `Functions.lean`, from `prover-names.txt` (`wrappers.sh`): one list for each code directory (`busFns`, ...), each
  function as its entry label and its ingested code; their list `proverDirs`; and `proverFunctions`, its concatenation;
- `FunctionsMore.lean`: `proverFunctionsMore`, the ingested functions that `inventory.json`'s `more` names
  (`<Dir>.<Fn>`), in its order. They are not in `Functions.lean`;
- `Rodata.lean`, from `inventory.json` and the pinned assembly (`../build.sh` writes it): `proverRodata` joins the table
  lists that the config's `lists` names, each label once, with `proverConstants` and `proverRelroTargets`, the labels of
  `constants` and `relro_targets` with their bytes in the assembly; and `proverRelroLocals`, the labels of
  `relro_locals`.

The config gives the order of the lists and of the labels. A list's `labels` are those of the Lean list, in its
order: the proofs' second reader of the assembly (`Proofs/lean_prover_asm/scripts/inventory-gen.py`) takes them from
here. This script does not compare them with the Lean, and it does not check that the config has every table that a
function reads.

It fails when `prover-names.txt` has two ingested functions of one directory and name, when a function of `more` is not
ingested or is there twice, when a label is in two of `constants`, `relro_targets` and `relro_locals`, or in one of them
and in a list, or has no data or relocated data in the assembly. A directory has at most `MAX_DIR` functions, so that the
elaborator reads an entry by its index within its default recursion depth.
"""

import importlib.util
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
NAMES = os.path.join(HERE, "prover-names.txt")
CONFIG = os.path.join(HERE, "inventory.json")
ASM = os.path.join(HERE, "..", "shim", "asm", "prover-x86v3clmul.s")
OUT_DIR = os.path.normpath(os.path.join(HERE, "..", "..", "ProverAsm", "StatementX64"))
MAX_DIR = 90
CHUNK = 32  # the entries of one list literal: a longer one passes the elaborator's default recursion depth
WIDTH = 120

_spec = importlib.util.spec_from_file_location("rodata_closure", os.path.join(HERE, "rodata-closure.py"))
rc = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(rc)


def read_names() -> list[tuple[str, list[str]]]:
    """The ingested functions by code directory, the directories sorted, in the order of `prover-names.txt`
    within one. A name twice in a directory fails."""
    dirs: dict[str, list[str]] = {}
    with open(NAMES, encoding="utf-8") as f:
        for line in f:
            if line.startswith("#") or not line.strip():
                continue
            _, short, d, ingested = line.split()[:4]
            if ingested == "1":
                if short in dirs.setdefault(d, []):
                    sys.exit(f"inventory.py: prover-names.txt: {d}.{short} twice")
                dirs[d].append(short)
    for d, fns in dirs.items():
        if len(fns) > MAX_DIR:
            sys.exit(f"inventory.py: directory {d} has {len(fns)} functions, above {MAX_DIR}: split its list")
    return sorted(dirs.items())


def take_more(dirs: list[tuple[str, list[str]]], more: list[str]) -> list[tuple[str, list[str]]]:
    """`dirs` without the functions of `more`, each of which must be in it once."""
    there = [f"{d}.{s}" for d, fns in dirs for s in fns]
    bad = [f for f in more if f not in there or more.count(f) > 1]
    if bad or not more:
        sys.exit("inventory.py: inventory.json: `more`: not ingested, or twice: " + (", ".join(bad) or "it is empty"))
    return [(d, [s for s in fns if f"{d}.{s}" not in more]) for d, fns in dirs]


def list_name(d: str) -> str:
    return d[0].lower() + d[1:] + "Fns"


def function_row(name: str) -> str:
    flat = f"    ({name}.entryLabel, {name}.code)"
    return flat if len(flat) + 2 <= WIDTH else f"    ({name}.entryLabel,\n      {name}.code)"


def functions_lean(dirs: list[tuple[str, list[str]]]) -> str:
    total = sum(len(fns) for _, fns in dirs)
    imports = "".join(f"public import Bridge.ProverX64V3Clmul.Code.{d}.{s}\n" for d, fns in dirs for s in fns)
    lists = []
    for d, fns in dirs:
        rows = ",\n".join(function_row(f"ProverX64V3Clmul.{d}.{s}") for s in fns)
        lists.append(f"/-- The ingested functions of `{d}`. -/\ndef {list_name(d)} : List (String × Program) := [\n"
                     f"{rows} ]\n")
    dir_list = fill([list_name(d) for d, _ in dirs], 2)
    return f"""module

public import Bridge.Elf.X64.Basic
{imports}
/-!
# The functions of the x86-64 prover pin

Written by `rustc_prover/ingest/inventory.py`. `proverFunctions`: the {total} ingested functions of the pinned prover
(`rustc_prover/ingest/prover-names.txt`), each as its entry label and its ingested code
(`ProverX64V3Clmul.<Dir>.<Fn>.code`, from the assembly `rustc_prover/build.sh` writes), one list for each code directory
(`proverDirs`).
-/

@[expose] public section

namespace ProverAsm.Statement.X64

open NativeRustcX64

{chr(10).join(lists)}
/-- The ingested functions, by code directory. -/
def proverDirs : List (List (String × Program)) := [
  {dir_list}]

/-- The ingested functions of the pinned prover. -/
def proverFunctions : List (String × Program) := proverDirs.flatten

end ProverAsm.Statement.X64
"""


def functions_more_lean(more: list[str]) -> str:
    imports = "".join(f"public import Bridge.ProverX64V3Clmul.Code.{f}\n" for f in more)
    rows = ",\n".join(function_row(f"ProverX64V3Clmul.{f}") for f in more)
    return f"""module

public import Bridge.Elf.X64.Basic
{imports}
/-!
# More functions of the x86-64 prover pin

Written by `rustc_prover/ingest/inventory.py`. `proverFunctionsMore`: {len(more)} ingested functions of the pinned prover that
`proverFunctions` (`Functions.lean`) does not have, each as its entry label and its ingested code. `layout_of`
reaches them: the drop of a `BTreeMap<usize, u64>`, and the stable sort of the map's pairs with what it calls.
They are the standard library's code, compiled for the crate `verifier` (`VERIFIER_LIBRARY` in
`rustc_prover/ingest/gaps.py`).
-/

@[expose] public section

namespace ProverAsm.Statement.X64

open NativeRustcX64

/-- The ingested functions of the pinned prover that `proverFunctions` does not have. -/
def proverFunctionsMore : List (String × Program) := [
{rows} ]

end ProverAsm.Statement.X64
"""


def fill(items: list[str], indent: int) -> str:
    """`items` joined by commas, on lines of at most `WIDTH` characters, the later ones indented by `indent`."""
    lines = [items[0]] if items else [""]
    for x in items[1:]:
        if indent + len(lines[-1]) + len(x) + 6 > WIDTH:  # with the brackets that can follow
            lines.append(x)
        else:
            lines[-1] += ", " + x
    return (",\n" + " " * indent).join(lines)


def row(label: str, data: bytes) -> str:
    flat = f"    (\"{label}\", [{', '.join(map(str, data))}])"
    if len(flat) + 2 <= WIDTH:
        return flat
    return f"    (\"{label}\",\n      [{fill([str(b) for b in data], 7)}])"


def table(name: str, doc: str, rows: list[str]) -> str:
    """The definition `name`: the concatenation of the definitions `name<k>`, each a literal of at most `CHUNK` rows."""
    chunks = [rows[i:i + CHUNK] for i in range(0, len(rows), CHUNK)]
    parts = "".join(f"/-- Entries {k * CHUNK} to {k * CHUNK + len(c) - 1} of `{name}`. -/\n"
                    f"def {name}{k} : List (Label × List UInt8) := [\n" + ",\n".join(c) + " ]\n\n"
                    for k, c in enumerate(chunks))
    return (parts + f"/-- {doc} -/\ndef {name} : List (Label × List UInt8) :=\n  List.flatten [\n    "
            + fill([f"{name}{k}" for k in range(len(chunks))], 4) + "]\n")


def rodata_lean(cfg: dict, asm: "rc.Asm") -> str:
    stated = {lab for x in cfg["lists"] for lab in x["labels"]}
    bad, seen = [], set()

    def rows(key: str) -> list[str]:
        out = []
        for lab in cfg[key]:
            d = asm.data.get(lab)
            if lab in seen or lab in stated:
                bad.append(f"{lab} (`{key}`): stated twice")
            elif d is None or d["unknown"]:
                bad.append(f"{lab} (`{key}`): no data, or relocated data, under the label in the assembly")
            else:
                out.append(row(lab, bytes(d["bytes"])))
            seen.add(lab)
        return out

    constants = table("proverConstants", "The read-only constants that no list of the statement holds, each with its\n"
                      "bytes in the assembly.", rows("constants"))
    targets = table("proverRelroTargets", "The read-only data that only a relative word of a relocated table names,\n"
                    "each with its bytes in the assembly.", rows("relro_targets"))
    local = table("proverRelroLocals", "The read-only data that only a pointer in a relocated table names, by a label\n"
                  "of the assembler, each with its bytes in the assembly.", rows("relro_locals"))
    for lab in sorted(stated - asm.data.keys()):
        bad.append(f"{lab} (`lists`): no data under the label in the assembly")
    if bad:
        sys.exit("inventory.py: inventory.json:\n  " + "\n  ".join(bad))
    flat = ",\n    ".join([x["name"] for x in cfg["lists"]] + ["proverConstants", "proverRelroTargets"])
    return f"""module

public import Bridge.ProverAsm.Statement.Keccak.Contracts
public import Bridge.ProverAsm.Statement.Commit.X64
public import Bridge.ProverAsm.Statement.Whir.X64
public import Bridge.ProverAsm.Statement.Bus.Layout
public import Bridge.ProverAsm.Statement.Build.X64
public import Bridge.ProverAsm.Statement.KeccakGkr.Layer
public import Bridge.ProverAsm.StatementX64.Tables

/-!
# The read-only tables of the x86-64 prover pin

Written by `rustc_prover/ingest/inventory.py` from `rustc_prover/ingest/inventory.json` and the pinned assembly.
`proverRodata`: the tables of the statement's lists, `proverConstants` and `proverRelroTargets`, each label once.
`proverRelroLocals`: more read-only data, which only relocated tables name. The relocated tables themselves (vtables and
jump tables) are not here.
-/

@[expose] public section

namespace ProverAsm.Statement.X64

open NativeRustcX64 ProverAsm.Statement

{constants}
{targets}
/-- The read-only tables of the statement's lists, `proverConstants` and `proverRelroTargets`, each label once. -/
def proverRodata : List (Label × List UInt8) := List.eraseDups (List.flatten [
    {flat} ])

{local}
end ProverAsm.Statement.X64
"""


def main() -> None:
    if sys.argv[1:] not in ([], ["--check"]):
        sys.exit("usage: inventory.py [--check]")
    with open(CONFIG, encoding="utf-8") as f:
        cfg = json.load(f)
    if not os.path.isfile(ASM):
        sys.exit(f"inventory.py: no pinned assembly at {ASM} (run ../build.sh)")
    dirs = take_more(read_names(), cfg["more"])
    texts = {"Functions.lean": functions_lean(dirs), "FunctionsMore.lean": functions_more_lean(cfg["more"]),
             "Rodata.lean": rodata_lean(cfg, rc.Asm(ASM))}
    os.makedirs(OUT_DIR, exist_ok=True)
    stale = []
    for name, text in texts.items():
        path = os.path.join(OUT_DIR, name)
        if sys.argv[1:]:
            if not os.path.isfile(path) or open(path, encoding="utf-8").read() != text:
                stale.append(name)
        else:
            with open(path, "w", encoding="utf-8") as f:
                f.write(text)
    if stale:
        sys.exit(f"inventory.py: {OUT_DIR}: stale (run inventory.py): {', '.join(stale)}")
    print("inventory.py: " + ("up to date" if sys.argv[1:] else "written"))


if __name__ == "__main__":
    main()
