#!/usr/bin/env python3
"""Write the permutation chains of the functions whose `KECCAK`s are Fiat-Shamir transcripts, and their kernel checks:
`LeanVM/Guest/B1/KeccakExact/*.lean`, read off the core IR (`chains.py`). Run from `lean_vm` after `guest-core`
(`scripts/regen-guest.sh`'s `core` step does):

    python3 -I scripts/keccak-exact/gen.py [--check]

Each module holds, for its functions, the chains (`List (List PermSpec)`, `B1/Fs/PermChainKeccak.lean`), the spine's
constants their cells read (`…Need`), and the check `ChainsOk` of each, by the kernel; for a family of
specializations, the family (`List ChainFn`) with its check and its members found in the program (`…_find`). The
lemmas that read them are written by hand beside the functions' other proofs (`MODULES`' `user`), and they cite only
these names, so a renumbering of the guest's values changes no hand-written file. `--check` writes nothing and fails
when a module differs.
"""
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent))
import chains  # noqa: E402
import coredata  # noqa: E402
import genfiles  # noqa: E402

OUT = Path("LeanVM/Guest/B1/KeccakExact")
IMPORTS = ["public import LeanVM.Guest.B1.Fs.PermChainKeccak", "public import LeanVM.Guest.Data.NameStrings",
           "import LeanVM.Guest.B1.Common.Find", "import LeanVM.Guest.KernelLit", "meta import LeanVM.Guest.DataLit"]
OPENS = ("open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory "
         "LeanVM.Guest.EndExec")


def single(key, name, other="[]"):
    """Function `key`'s chains `{name}Chains`, read off its whole text, and their check; `other`, the Lean list of
    its other `KECCAK` atoms (not Fiat-Shamir permutations), which the check leaves out."""
    return ("single", key, name, other)


def family(fam, pattern, name, ext=None):
    """The family `fam` of the functions whose keys match `pattern`, in the program's order: member `key`'s chains
    `{name(key)}Chains`; `ext` maps a member to its callers' waiting tags (a parameter's value number to the tag its
    copy holds)."""
    return ("family", fam, pattern, name, ext or {})


# Each module: its namespace, the hand-written module that reads it, its extra imports and its items. Functions are
# named by their stable names (`Guest/CoreRef.lean`).
MODULES = {
    "Vt": ("LeanVM.Guest.B1.Tables", "Tables/VtKeccak", [], [
        single("verify_tables_loop0", "vtLoop0"),
        single("verify_tables", "vt")]),
    "Gkr": ("LeanVM.Guest.B1.Tables", "Gkr/GkrKeccak", [], [
        family("gkrLayerFam", r"gkr_layer__L\d+_L\d+", lambda k: "gl" + k[len("gkr_layer__"):].replace("_", "")),
        family("gkrLayerLoopFam", r"gkr_layer__L\d+_L\d+_loop0",
               lambda k: "gl" + k[len("gkr_layer__"):-len("_loop0")].replace("_", "") + "Loop")]),
    "Vbg": ("LeanVM.Guest.B1.Tables", "Gkr/VbgKeccak", [], [("arms", "verify_bus_gkr", "vbg")]),
    "Batch": ("LeanVM.Guest.B1", "Sumcheck/BatchKeccak", [], [single("batch_sumcheck__L23", "bsL23")]),
    "Shift": ("LeanVM.Guest.B1", "Shift/ShiftKeccak", [], [single("verify_shift", "vsh")]),
    "Layer": ("LeanVM.Guest.B1.VerifySub", "KeccakGkr/LayerKeccak", [], [
        family("plainFam", r"keccak_plain_rounds__L\d+", lambda k: "plain" + k[len("keccak_plain_rounds__L"):]),
        # `keccak_layer__L1` takes its caller's waiting scalar, whose tag cell, its parameter `2`, holds
        # `DS_OBSERVE`
        family("layerFam", r"keccak_layer__L\d+", lambda k: "layer" + k[len("keccak_layer__L"):],
               ext={"keccak_layer__L1": {2: coredata.const("DS_OBSERVE")}}),
        family("layerLoop0Fam", r"keccak_layer__L\d+_loop0",
               lambda k: "layer" + k[len("keccak_layer__L"):-len("_loop0")] + "Loop0"),
        family("layerLoop1Fam", r"keccak_layer__L\d+_loop1",
               lambda k: "layer" + k[len("keccak_layer__L"):-len("_loop1")] + "Loop1")]),
    "Vk": ("LeanVM.Guest.B1.VerifySub", "KeccakGkr/VkKeccak", [], [
        single("verify_keccak", "vk"),
        single("verify_keccak_loop0", "vkLoop0")]),
    # `verify_sub`'s seed (`vsSeedAtom`, `B1/VerifySub/Front.lean`) is a fresh `KECCAK`, not a permutation
    "Sub": ("LeanVM.Guest.B1.VerifySub", "VerifySub/SubKeccak", ["public import LeanVM.Guest.B1.VerifySub.Front"],
            [single("verify_sub", "vs", other="[vsSeedAtom]")]),
}


def wrap(text, ind, width=120):
    """`text` broken after `, ` so that no line passes `width`, its next lines indented by `ind`."""
    lines, cur = [], None
    for tok in text.split(", "):
        if cur is None:
            cur = tok
        elif len(cur) + 2 + len(tok) > width - 1:
            lines.append(cur + ",")
            cur = ind + tok
        else:
            cur += ", " + tok
    lines.append(cur)
    return "\n".join(lines)


def spec(p):
    cells = ", ".join(f"(.n {a}, .n {b}, {t})" for a, b, t in p["cells"])
    zs = ", ".join(f".n {z}" for z in p["zs"])
    return f"⟨[{cells}], [{zs}], .n {p['tok']}, .n {p['c']}, .n {p['d']}, .n {p['t']}⟩"


def chains_def(key, name, cs, what):
    out = [f"/-- `{key}`'s {what}. -/", f"noncomputable def {name}Chains : List (List PermSpec) := data% ["]
    for ci, c in enumerate(cs):
        for j, p in enumerate(c):
            pre = "  [" if j == 0 else "    "
            post = ("]" if ci == len(cs) - 1 else "],") if j == len(c) - 1 else ","
            out.append(wrap(pre + spec(p) + post, "      "))
    out[-1] += "]"
    return out


def need_def(key, name, need):
    atoms = ", ".join(f".const (.n {v}) (word {a} {b})" for v, a, b in need)
    return [f"/-- The constants of `{key}`'s spine its permutations read. -/",
            wrap(f"noncomputable def {name}Need : List Atom := data% [{atoms}]", "  ")]


def ext_atoms(ext):
    return "[" + ", ".join(f".const (.n {w}) (word 0 {t})" for w, t in sorted(ext.items())) + "]"


def write_single(key, name, other):
    fn = chains.Fn(key)
    cs, need = chains.chains(fn, other=other != "[]")
    return (chains_def(key, name, cs, "permutation chains") + [""] + need_def(key, name, need) + [
        "",
        f"theorem {name}Chains_ok :",
        f"    ChainsOk (fn% «{key}»).body [] {other} {name}Chains {name}Need = true := by",
        "  decide +kernel", ""])


def write_family(fam, pattern, name, ext):
    keys = [k for k in coredata.keys(chains.DATA) if re.fullmatch(pattern, k)]
    if not keys:
        sys.exit(f"keccak-exact: no function matches {pattern}")
    for k in ext:
        if k not in keys:
            sys.exit(f"keccak-exact: {k} is not in {fam}")
    out = []
    for k in keys:
        cs, need = chains.chains(chains.Fn(k), ext=ext.get(k))
        out += chains_def(k, name(k), cs, "permutation chains") + [""] + need_def(k, name(k), need) + [""]
    rows = [f"⟨fn_idx% «{k}», fn% «{k}», {ext_atoms(ext.get(k, {}))}, {name(k)}Chains, {name(k)}Need⟩"
            for k in keys]
    pos = lambda k: "pos_" + k.replace("__", "_")  # noqa: E731
    out += [f"/-- The family `{fam}`: its members, their callers' waiting tags and their chains. -/",
            f"noncomputable def {fam} : List ChainFn :=", "  [" + ",\n    ".join(rows) + "]", "",
            f"theorem {fam}_ok : {fam}.all (fun q => ChainsOk q.fn.body q.ext [] q.cs q.need) = true := by",
            "  decide +kernel", ""]
    for k in keys:
        out += [f"private kernel_rfl {pos(k)} :", f"    coreProgram[idx% «{k}»]? = some fn% «{k}»"]
    out += ["", f"theorem {fam}_find : ∀ q ∈ {fam}, coreProgram.find? q.f = some q.fn := by", "  intro q hq",
            f"  simp only [{fam}, List.mem_cons, List.not_mem_nil, or_false] at hq",
            "  rcases hq with " + " | ".join(["rfl"] * len(keys))]
    out += [f"  · exact coreProgram_find?_at {pos(k)}" for k in keys]
    return out + [""]


def write_arms(key, name):
    """A body whose permutations are outside its one top-level branch on blocks (`{name}Chains`) and in its arms
    (`{name}ThenChains`, `{name}ElseChains`): the branch (`{name}_ite`) and the checks, an arm's permutations being
    the body's other atoms."""
    fn = chains.Fn(key)
    i, c, z, n = chains.arm_ite(fn)
    cs, need = chains.chains(fn, block="body")
    ts, _ = chains.chains(fn, block=z)
    es, _ = chains.chains(fn, block=n)
    out = chains_def(key, name, cs, "permutation chains outside its branch") + [""] + need_def(key, name, need)
    out += [""] + chains_def(key, name + "Then", ts, "permutation chains in its branch's zero arm")
    out += [""] + chains_def(key, name + "Else", es, "permutation chains in its branch's nonzero arm")
    ite = f"(.ite (.n {c}) (core% «{key}» {z}) (core% «{key}» {n}))"
    out += ["", f"/-- The branch of `{key}`'s body whose arms permute. -/",
            f"kernel_rfl {name}_ite : (fn% «{key}»).body[{i}]? =", f"    some {ite}", "",
            f"theorem {name}Chains_ok : ChainsOk (fn% «{key}»).body []",
            f"    (({name}ThenChains.flatten ++ {name}ElseChains.flatten).map PermSpec.atom) {name}Chains {name}Need ="
            " true := by",
            "  decide +kernel", ""]
    for arm, s, blk in (("Then", f"(.ite (.n {c}) [] (core% «{key}» {n}))", z),
                        ("Else", f"(.ite (.n {c}) (core% «{key}» {z}) [])", n)):
        out += [f"theorem {name}{arm}Chains_ok : ArmOk (fn% «{key}»).body {i} {s}",
                f"    (core% «{key}» {blk}) [] {name}{arm}Chains = true := by", "  decide +kernel", ""]
    return out


def module(mod, ns, user, imports, items):
    head = genfiles.header("keccak-exact/gen.py")(
        f"LeanVM.Guest.B1.KeccakExact.{mod}",
        f"The permutation chains read off the core IR and their kernel checks, for `B1/{user}.lean`.")
    body = []
    for it in items:
        body += {"single": write_single, "family": write_family, "arms": write_arms}[it[0]](*it[1:])
    while body and body[-1] == "":
        body.pop()
    return (head + "\n".join(IMPORTS + imports) + "\n\n" + f"namespace {ns}\n\n{OPENS}\n\n@[expose] public section\n\n"
            + "\n".join(body) + f"\n\nend\nend {ns}\n")


def main():
    check = "--check" in sys.argv[1:]
    files = {str(OUT / f"{m}.lean"): module(m, *v) for m, v in MODULES.items()}
    stale = genfiles.sync(files, [str(p) for p in OUT.glob("*.lean")], check)
    genfiles.fail_if_stale(stale, check)
    if not check:
        print(f"keccak-exact: {len(files)} modules, {len(stale)} written or removed")


if __name__ == "__main__":
    main()
