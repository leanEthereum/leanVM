#!/usr/bin/env python3
"""The Kraken gap report of the pinned assembly, from `forms.py`'s uses and `ParseForms.lean`'s rejections.

Usage: gaps.py USES REJECTED DEMANGLER KRAKEN > report.md (KRAKEN describes the Kraken checkout)

Each function is assigned a component of the prover's proof (`C1` to `C12`, `rt` for the standard library and the
runtime) by the first crate path its demangled name holds, a closure taking its caller's: a pool entry's generic
argument names the caller.
"""

import collections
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
    comp = {s: component(demangled[s]) for s in syms}
    phase = {c: ph for c, ph, _ in RULES}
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
    order = ["C1", "C2", "C3", "C4", "C5", "C12", "C6", "C7", "C8", "C9", "C10", "C11"] + [o for o, _ in OUTSIDE] + ["rt"]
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


if __name__ == "__main__":
    main()
