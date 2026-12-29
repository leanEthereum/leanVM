#!/usr/bin/env python3
"""The Kraken gap report of the pinned assembly, from `forms.py`'s uses and `ParseForms.lean`'s rejections.

Usage: gaps.py USES REJECTED DEMANGLER KRAKEN > report.md (KRAKEN describes the Kraken checkout)

Each function is assigned a component of the prover's proof (`C1` to `C15`, `rt` for the standard library and the
runtime) by the first crate path its demangled name holds, a closure taking its caller's: a pool entry's generic
argument names the caller. Outside code a component calls (`CLOSURES`) joins it: the functions its roots reach by
direct calls (`forms.py`'s `calls.tsv`). C15 (`INSTANCES`): the standard library's code compiled for a component's
crate that the components reach.
"""

import collections
import os
import re
import subprocess
import sys

# Component, phase, path fragments; the first rule matching a demangled name, in this order, assigns it.
RULES = [
    ("C2", 1, ["keccak256_x86v3clmul::"]),
    ("C3", 1, ["fiat_shamir_prover_x86v3clmul::"]),
    ("C4", 1, ["pcs_x86v3clmul::ntt"]),
    ("C5", 1, ["pcs_x86v3clmul::merkle", "pcs_x86v3clmul::ood"]),
    ("C10", 2, ["pcs_x86v3clmul::"]),
    ("C9", 2, ["keccak_gkr_x86v3clmul::", "lean_vm_core_x86v3clmul::keccak"]),
    ("C6", 2, ["lean_vm_core_x86v3clmul::cpu::execute", "lean_vm_core_x86v3clmul::cpu::segments",
               "lean_vm_core_x86v3clmul::cpu::trace", "lean_vm_core_x86v3clmul::cpu::hints"]),
    ("C7", 2, ["lean_vm_core_x86v3clmul::cpu::layout", "lean_vm_core_x86v3clmul::tables",
               "lean_vm_core_x86v3clmul::witness"]),
    ("C8", 2, ["lean_vm_core_x86v3clmul::gkr", "lean_vm_core_x86v3clmul::leaf",
               "lean_vm_core_x86v3clmul::table_sumcheck"]),
    ("C10", 2, ["lean_vm_core_x86v3clmul::pcs"]),
    ("C11", 2, ["lean_vm_core_x86v3clmul::", "leanvm_prover_"]),
    ("C1", 1, ["primitives_x86v3clmul::"]),
    ("C12", 1, ["parallel::"]),
]
# Code outside the components, by its source, for a name no rule above matches.
OUTSIDE = [
    ("rt:backtrace", ["addr2line", "gimli", "backtrace", "miniz_oxide", "rustc_demangle", "panicking", "panic"]),
    ("rt:verifier", ["verifier::"]),
    ("rt:isa", ["isa::"]),
    ("rt:tracing", ["tracing"]),
]
# Component, phase, its roots (the functions whose demangled name starts with one of these, `<` aside), the outside
# code it takes (`OUTSIDE` names, `rt` for the rest): the functions of that outside code the roots reach by direct
# calls through that outside code only (and a root in that outside code), unless an earlier closure took them. C13:
# the verifier's code that `layout_of` calls (`verifier::layout::tables`, `verifier::multilinear::stack_offsets` and
# their callees), and `verifier::keccak::weights_of`, which `cpu::prove_execution` calls. C6: `isa::keccak::keccak_input`, which `walk`'s `KECCAK` calls, and
# `isa::keccak::place_value`, which it calls for a placed write. C14: the
# code the shim (`leanvm_prover_pin`, `leanvm_prover_execute`, `leanvm_prover_prove`) calls outside the components:
# the program's construction (`isa::program::Program::new`, with `verifier::hash::keccak_hash`) and drop, the hint
# map, and the standard library's code compiled for the shim (`RawVec::grow_one`, `RawVecInner::finish_grow`,
# `from_utf8`, ...), not its panic paths (`rt:backtrace`); `__rust_alloc_zeroed` and `__rust_realloc`, roots of
# outside code the closure takes itself, which the components call: `RustReallocSpec` is proved from its
# code, `RustAllocZeroedSpec` is not; and `g_pow`'s `TABLES` initializer, the closure that `Once::call` calls through
# its vtable (a root of outside code, which its closure takes too).
# A closure takes no standard-library (`rt`) instance compiled for a tier crate (a symbol ending in `x86v3clmul`):
# those are C15's; nor a function of `RUNTIME_OWNED`.
CLOSURES = [
    ("C13", 2, ["lean_vm_core_x86v3clmul::cpu::layout::layout_of"], ["rt:verifier"]),
    ("C13", 2, ["verifier::keccak::weights_of"], ["rt:verifier"]),
    ("C6", 2, ["isa::keccak::place_value", "isa::keccak::keccak_input"], ["rt:isa"]),
    ("C14", 2, ["leanvm_prover_pin::", "leanvm_prover_execute", "leanvm_prover_prove", "__rustc::__rust_alloc_zeroed",
                "__rustc::__rust_realloc",
                "std::sync::once::Once>::call_once_force::<<std::sync::once_lock::OnceLock<[alloc::vec::Vec<verifier::"
                "field::K>; 2]>>::initialize<<std::sync::once_lock::OnceLock<[alloc::vec::Vec<verifier::field::K>; 2]>>"
                "::get_or_init<isa::program::g_pow::"], ["rt:isa", "rt:verifier", "rt"]),
]
# C15: the standard library's generic code (`rt`: `alloc`, `core`, `hashbrown`, ...) instantiated in a component's crate
# (`COMPONENT_CRATES`, the crate that ends its symbol: `instance_crate`) and reached from a component's function by
# direct calls through such code: the prover's own code, compiled from the library's source, which the ingestion
# takes as it takes the rest. But `RUNTIME_OWNED`: `do_reserve_and_handle` and `finish_grow` of `lean_vm_core`,
# `fiat_shamir_prover` and `isa`, and `do_reserve_and_handle` of `verifier`, which `RUNTIME` (`wrappers.py`) ingests on
# its own, each once.
INSTANCES = ("C15", 2)
# C13 too: the same rule for one crate that is not a component's. `layout_of` builds a `BTreeMap<usize, u64>` in code that
# is compiled for `verifier`: the map's drop and the stable sort of its pairs are `core`'s and `alloc`'s, so no fragment of
# a component or of `verifier` is in their names. The rule takes the standard library's code that is compiled for the crate
# (`instance_crate`) and that the root reaches by direct calls through such code. The component, the root, the crate.
VERIFIER_LIBRARY = ("C13", "lean_vm_core_x86v3clmul::cpu::layout::layout_of", "verifier")
COMPONENT_CRATES = frozenset({"primitives_x86v3clmul", "keccak256_x86v3clmul", "fiat_shamir_prover_x86v3clmul",
                              "pcs_x86v3clmul", "keccak_gkr_x86v3clmul", "lean_vm_core_x86v3clmul", "parallel"})
RUNTIME_OWNED = frozenset({
    "_RINvNvMs2_NtCsgFX3jaOk65H_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6Global"
    "ECsfRVUItdVKpH_23lean_vm_core_x86v3clmul",
    "_RNvMs5_NtCsgFX3jaOk65H_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsfRVUItdVKpH_23lean_vm_core_x86v3clmul",
    "_RINvNvMs2_NtCsgFX3jaOk65H_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6Global"
    "ECsfJm4CibwiLm_29fiat_shamir_prover_x86v3clmul",
    "_RNvMs5_NtCsgFX3jaOk65H_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsfJm4CibwiLm_29fiat_shamir_prover_x86v3clmul",
    "_RINvNvMs2_NtCsgFX3jaOk65H_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6Global"
    "ECsd8h9mZOP97a_3isa",
    "_RNvMs5_NtCsgFX3jaOk65H_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsd8h9mZOP97a_3isa",
    "_RINvNvMs2_NtCsgFX3jaOk65H_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6Global"
    "ECs2L9M1WNSt1a_8verifier",
})
B62 = "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"


def crate_at(sym: str, i: int) -> tuple[str, int] | None:
    """The crate root of Rust's v0 mangling (`C`, a disambiguator `s<base62>_` or none, a length and the name) at
    `sym[i]`, and the index after it."""
    m = re.compile(r"C(?:s[0-9A-Za-z]*_)?(\d+)").match(sym, i)
    if m is None:
        return None
    end = m.end() + int(m.group(1))
    return (sym[m.end():end], end) if end <= len(sym) else None


def instance_crate(sym: str) -> str | None:
    """The crate a generic instance was compiled in: the crate root that ends its v0 symbol, written out or as a
    back-reference `B<base62>_` to an earlier one (its offset after `_R`); `None` if none ends it."""
    if not sym.startswith("_R"):
        return None
    m = re.search(r"B([0-9A-Za-z]*)_$", sym)
    if m:
        # `_` is 0, `<digits>_` the digits' value plus 1.
        at = 0
        for c in m.group(1):
            at = at * 62 + B62.index(c)
        root = crate_at(sym, 2 + (at + 1 if m.group(1) else 0))
        return root[0] if root else None
    for m in re.finditer(r"C(?:s[0-9A-Za-z]*_)?\d+", sym):
        root = crate_at(sym, m.start())
        if root and root[1] == len(sym):
            return root[0]
    return None


def component(name: str) -> str:
    """The earliest fragment in the name wins, ties to the earlier rule; a pool entry (C12) or a field type (C1)
    yields to any other component it carries."""
    hits = []
    for rank, (comp, _, frags) in enumerate(RULES):
        positions = [name.find(f) for f in frags if f in name]
        if positions:
            hits.append((min(positions), rank, comp))
    if not hits:
        return next((name_ for name_, frags in OUTSIDE if any(f in name for f in frags)), "rt")
    specific = [h for h in hits if h[2] not in ("C1", "C12")] or hits
    return min(specific)[2]


def components(syms: list[str], demangled: dict[str, str], calls_path: str) -> dict[str, str]:
    """Each symbol's component: `component`'s, or a `CLOSURES` component for the outside code its roots reach.
    `calls_path` is `forms.py`'s `calls.tsv`: caller, callee, one direct call or tail jump a line."""
    comp = {s: component(demangled[s]) for s in syms}
    calls = collections.defaultdict(set)
    for line in open(calls_path, encoding="utf-8"):
        caller, callee = line.rstrip("\n").split("\t")
        calls[caller].add(callee)
    for c, _, roots, outside in CLOSURES:
        todo = [s for s in syms if demangled[s].lstrip("<").startswith(tuple(roots))]
        for s in todo:  # a root in that outside code (C6's `place_value`) is the closure's too
            if comp[s] in outside and not (comp[s] == "rt" and s.endswith("x86v3clmul")):
                comp[s] = c
        while todo:
            for g in calls[todo.pop()]:
                if (comp.get(g) in outside and g not in RUNTIME_OWNED
                        and not (comp[g] == "rt" and g.endswith("x86v3clmul"))):
                    comp[g] = c
                    todo.append(g)
    todo = [s for s in syms if not comp[s].startswith("rt")]
    while todo:
        for g in calls[todo.pop()]:
            if comp.get(g) == "rt" and g not in RUNTIME_OWNED and instance_crate(g) in COMPONENT_CRATES:
                comp[g] = INSTANCES[0]
                todo.append(g)
    c, root, crate = VERIFIER_LIBRARY
    todo = [s for s in syms if demangled[s].startswith(root)]
    while todo:
        for g in calls[todo.pop()]:
            if comp.get(g) == "rt" and g not in RUNTIME_OWNED and instance_crate(g) == crate:
                comp[g] = c
                todo.append(g)
    return comp


def owner_frags(comp: str) -> tuple[list[str], list[str]]:
    """The path fragments that assign `comp`: its rules', then its closures' outside code's (none for `rt`)."""
    rules = [x for c, _, f in RULES if c == comp for x in f]
    outside = [x for c, _, _, o in CLOSURES if c == comp for o_, f in OUTSIDE if o_ in o for x in f]
    return rules, outside


# The contracts of the functions the ingested code calls but does not ingest (`callees.txt`), and the name of an entry
# that has none yet.
CALLEES = os.path.join(os.path.dirname(os.path.abspath(__file__)), "callees.txt")
STATEMENT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "ProverAsm", "Statement")
UNPROVED = "unproved"


def uncovered_callees(ingested: set[str], calls_path: str) -> dict[str, set[str]]:
    """Each function an ingested function calls or tail-jumps to (directly or through its GOT slot) that is not
    ingested itself, with its ingested callers."""
    out: dict[str, set[str]] = collections.defaultdict(set)
    for line in open(calls_path, encoding="utf-8"):
        caller, callee = line.rstrip("\n").split("\t")
        if caller in ingested and callee not in ingested:
            out[callee].add(caller)
    return out


def check_callees(ingested: set[str], calls_path: str) -> tuple[list[str], int]:
    """The errors of `callees.txt` against the callees the ingested code leaves out (`uncovered_callees`), and the
    number of `unproved` lines. A line is `SYMBOL NAME`, or `SYMBOL unproved CLASS`: NAME a definition of the prover's
    statement (`Bridge/ProverAsm/Statement`) whose text quotes SYMBOL or takes as its entry a label definition that does;
    `unproved` a callee with no contract yet, of the kind CLASS (`drop glue`, `libc`, ...). `#` starts a comment line.
    Each callee must have a line, and a stale line (a symbol ingested or no longer called, a NAME that no longer quotes
    SYMBOL) fails too, so that the list stays the exact one."""
    listed: dict[str, str] = {}
    errors = []
    for line in open(CALLEES, encoding="utf-8"):
        if line.startswith("#") or not line.strip():
            continue
        sym, name, *cls = line.split(None, 2)
        if (name == UNPROVED) != bool(cls):
            errors.append(f"{sym}: `{UNPROVED}` takes a class, a contract none")
        listed[sym] = name
    # Each definition of the statement and its text, up to the next declaration or doc comment.
    defs: dict[str, str] = {}
    for root, _, files in os.walk(STATEMENT):
        for f in files:
            if f.endswith(".lean"):
                text = open(os.path.join(root, f), encoding="utf-8").read()
                for m in re.finditer(r"^(?:public )?def (\S+)(.*?)(?=^(?:public |private )?(?:def|theorem|lemma|"
                                     r"structure|abbrev|inductive|instance|namespace|end|section)\b|^/--|\Z)",
                                     text, re.M | re.S):
                    defs[m.group(1).rsplit(".", 1)[-1]] = m.group(2)

    def quotes(name: str, sym: str) -> bool:
        """Whether `name`'s text quotes `sym` (a contract's entry `Kraken.label! "sym"`, a list of entries), or names
        as its entry a label definition that does (`Kraken.label! symDef`)."""
        text = defs[name]
        return f'"{sym}"' in text or any(f'"{sym}"' in defs.get(l.rsplit(".", 1)[-1], "")
                                         for l in re.findall(r"Kraken\.label! ([A-Za-z_][A-Za-z0-9_.]*)", text))
    callees = uncovered_callees(ingested, calls_path)
    for sym in sorted(callees):
        name = listed.get(sym)
        if name is None:
            errors.append(f"{sym}: called by {sorted(callees[sym])[0]} and {len(callees[sym]) - 1} more ingested "
                          f"functions, neither ingested nor in callees.txt")
        elif name != UNPROVED:
            if name not in defs:
                errors.append(f"{sym}: {name} is not a definition of the prover's statement")
            elif not quotes(name, sym):
                errors.append(f"{sym}: {name} does not name it, so it cannot be its contract")
    for sym in sorted(set(listed) - set(callees)):
        errors.append(f"{sym}: in callees.txt, but ingested or not called by ingested code")
    return errors, sum(1 for name in listed.values() if name == UNPROVED)


def main() -> None:
    uses_path, rejected_path, demangler, kraken = sys.argv[1:5]
    # A rejected line is the form (mnemonic, tab, operands) then a tab and the error; `uses.tsv` writes the form's
    # tab as two spaces.
    rejected_forms = {"  ".join(l.rstrip("\n").split("\t")[:-1]) for l in open(rejected_path, encoding="utf-8")}

    uses = []
    syms = set()
    for line in open(uses_path, encoding="utf-8"):
        form, fn, n = line.rstrip("\n").split("\t")
        uses.append((form, fn, int(n)))
        syms.add(fn)
    syms = sorted(syms)
    out = subprocess.run([demangler], input="\n".join(syms), capture_output=True, text=True, check=True).stdout
    demangled = dict(zip(syms, out.splitlines()))
    comp = components(syms, demangled, os.path.join(os.path.dirname(uses_path), "calls.tsv"))
    phase = {c: ph for c, ph, _ in RULES} | {c: ph for c, ph, _, _ in CLOSURES} | dict([INSTANCES])
    for c in ["rt"] + [o for o, _ in OUTSIDE]:
        phase[c] = 0

    total = collections.Counter()
    gap = collections.Counter()
    fn_total = collections.Counter()
    fn_gap = collections.Counter()
    fn_mnemonics = collections.defaultdict(set)
    by_mnemonic = collections.defaultdict(lambda: {"n": 0, "forms": set(), "comps": collections.Counter(),
                                                   "fns": collections.Counter()})
    for form, fn, n in uses:
        c = comp[fn]
        total[c] += n
        fn_total[fn] += n
        if form in rejected_forms:
            gap[c] += n
            fn_gap[fn] += n
            fn_mnemonics[fn].add(form.split("  ")[0])
            m = by_mnemonic[form.split("  ")[0]]
            m["n"] += n
            m["forms"].add(form)
            m["comps"][c] += n
            m["fns"][demangled[fn]] += n

    p = print
    p("# Kraken gap report: the `x86v3clmul` prover pin\n")
    p("Instructions of the pinned assembly whose form Kraken's x86-64 parser rejects (`ParseForms.lean`). Kraken's")
    p("semantics are total on its syntax, so a parsed form is modeled. A form is an instruction with its labels and")
    p("numbers collapsed (`forms.py`).\n")
    p(f"Kraken: {kraken}.\n")
    p("## By component\n")
    p("| component | phase | instructions | not parsed | share |")
    p("|---|---|---:|---:|---:|")
    order = (["C1", "C2", "C3", "C4", "C5", "C12", "C6", "C7", "C8", "C9", "C10", "C11", "C13", "C14", "C15"] +
             [o for o, _ in OUTSIDE] + ["rt"])
    for c in order:
        if total[c]:
            p(f"| {c} | {phase[c] or '-'} | {total[c]:,} | {gap[c]:,} | {100 * gap[c] / total[c]:.1f}% |")
    p(f"| all | | {sum(total.values()):,} | {sum(gap.values()):,} | "
      f"{100 * sum(gap.values()) / sum(total.values()):.1f}% |\n")
    p("## By mnemonic\n")
    p("Phase 1 instructions are those in C1 to C5 and C12; `rt` is the standard library and the runtime.\n")
    p("| mnemonic | instructions | phase 1 | forms | components | example form | top function |")
    p("|---|---:|---:|---:|---|---|---|")
    for mn, m in sorted(by_mnemonic.items(), key=lambda kv: -kv[1]["n"]):
        ph1 = sum(n for c, n in m["comps"].items() if phase.get(c) == 1)
        comps = ", ".join(f"{c} {n}" for c, n in m["comps"].most_common())
        example = sorted(m["forms"])[0].replace("|", "\\|")
        top = m["fns"].most_common(1)[0][0].replace("|", "\\|")
        if len(top) > 90:
            top = top[:87] + "..."
        p(f"| `{mn}` | {m['n']:,} | {ph1:,} | {len(m['forms'])} | {comps} | `{example}` | `{top}` |")
    p("\n## By function\n")
    fully = sum(1 for f in fn_total if not fn_gap[f])
    p(f"{fully} of {len(fn_total)} functions parse whole. The functions with a rejected instruction, by component:\n")
    p("| component | function | instructions | not parsed | mnemonics |")
    p("|---|---|---:|---:|---|")
    for fn in sorted(fn_gap, key=lambda f: (order.index(comp[f]), -fn_gap[f])):
        name = demangled[fn].replace("|", "\\|")
        if len(name) > 140:
            name = name[:137] + "..."
        p(f"| {comp[fn]} | `{name}` | {fn_total[fn]:,} | {fn_gap[fn]:,} | {', '.join(sorted(fn_mnemonics[fn]))} |")

    names = os.path.join(os.path.dirname(CALLEES), "prover-names.txt")
    ingested = {l.split()[0] for l in open(names, encoding="utf-8") if not l.startswith("#") and l.split()[3] == "1"}
    errors, _ = check_callees(ingested, os.path.join(os.path.dirname(uses_path), "calls.tsv"))
    classes = collections.Counter()
    for l in open(CALLEES, encoding="utf-8"):
        if not l.startswith("#") and l.strip():
            sym, name, *cls = l.split(None, 2)
            classes[cls[0].strip() if cls else "contract of the statement"] += 1
    p("\n## Callees left out\n")
    p("The functions the ingested code calls and does not ingest (`callees.txt`), by contract or `unproved` class"
      f"{'' if not errors else f'; {len(errors)} errors, which `wrappers.sh` reports'}:\n")
    p("| class | functions |")
    p("|---|---:|")
    for c, n in classes.most_common():
        p(f"| {c} | {n} |")


if __name__ == "__main__":
    main()
