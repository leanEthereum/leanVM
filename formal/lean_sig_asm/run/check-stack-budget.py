#!/usr/bin/env python3
"""Checks the copies of the proved stack budgets that this script lists against their Lean values.

The Lean values are `sphincsStackSize`, `xmssStackSize` and each scheme's `wrapperStackSize`, of
`SphincsAsm.Statement.{X64,Arm}` and `XmssAsm.Statement.{X64,Arm}`, evaluated by `lake env lean` in
the built project. The copies of leanSPHINCS's budget are `COPIES`: the four `lean_pq_native.h` headers, `bindings/README.md`, `bindings/rust/src/sphincs.rs`,
`bindings/proved_sphincs/src/lib.rs`, `formal/lean_sig_asm/TCB.md` and the two Rust sources of the
proved build, `formal/lean_sig_asm/rustc/sphincs.rs` and `rustc/wrapper.rs`. A copy passes when every
five-digit number in it (`22320` or `22,320`) other than a size (`10002-byte`) names its architecture
(`x86-64 `22320``, `22320 on x86-64`, or a pair `x86-64 value / AArch64 value`) and is one of that architecture's two
Lean values, and the values it must state appear with their architecture: both `wrapperStackSize` values, except in
`rustc/sphincs.rs`, which states both `sphincsStackSize` values. Lean docstrings are not checked:
they cite the constants instead of the numbers.
In the bindings README, only the signature `wrapperStackSize` paragraph is checked.

The copies of leanXMSS's budget are `XMSS_COPIES`, each with the values it states: `xmssStackSize`
of both architectures, `wrapperStackSize` of both, or all four. Its values have four digits, as
many other numbers in these files do, so the leanSPHINCS rule applies only where the budget is
stated: a copy passes when each value it states appears in it (`7344` or `7,344`), and on each line
that holds one of the four leanXMSS values or names `xmssStackSize` or `wrapperStackSize`, every
four-digit number other than a size (`2264-byte`) is one of the four. A copy that a change of the
Lean value left behind lacks the new value, and one that keeps the old value beside the new holds a
four-digit number that is no Lean value.

Before the check, a self-test plants a stale budget and a missing one in a temporary copy and
expects both rejected, for each scheme, and for leanXMSS a stale value beside the new.
"""

import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
REPO = ROOT.parents[1]
COPIES = [
    "bindings/native/include/lean_pq_native.h",
    "bindings/go/internal/native/include/lean_pq_native.h",
    "bindings/nim/include/lean_pq_native.h",
    "bindings/zig/include/lean_pq_native.h",
    "bindings/README.md",
    "bindings/rust/src/sphincs.rs",
    "bindings/proved_sphincs/src/lib.rs",
    "formal/lean_sig_asm/TCB.md",
    "formal/lean_sig_asm/rustc/sphincs.rs",
    "formal/lean_sig_asm/rustc/wrapper.rs",
]
CALLEE_ONLY = {"formal/lean_sig_asm/rustc/sphincs.rs"}
# Which of leanXMSS's values each copy states: its `xmssStackSize`s, its `wrapperStackSize`s, or both.
XMSS_COPIES = {
    "bindings/native/include/lean_pq_native.h": "wrapper",
    "bindings/go/internal/native/include/lean_pq_native.h": "wrapper",
    "bindings/nim/include/lean_pq_native.h": "wrapper",
    "bindings/zig/include/lean_pq_native.h": "wrapper",
    "bindings/README.md": "wrapper",
    "bindings/rust/src/xmss.rs": "wrapper",
    "bindings/proved_sphincs/src/lib.rs": "wrapper",
    "formal/lean_sig_asm/rustc/xmss.rs": "callee",
    "formal/lean_sig_asm/rustc/xmss_wrapper.rs": "both",
    "formal/lean_sig_asm/TCB.md": "callee",
}
NUMBER = re.compile(r"\b\d{1,3}(,\d{3})+\b|\b\d+\b")
FOUR_DIGITS = re.compile(r"\b\d,?\d{3}\b(?!-byte)")
BUDGET_NAME = re.compile(r"\b(xmssStackSize|wrapperStackSize)\b")
NUM = r"\b\d{2},?\d{3}\b(?!-byte)"
ARCH = r"(x86[-_]64|aarch64)"
# The architecture a number belongs to, by the first form that applies. A pair `A / B` is (x86-64, AArch64). Else the
# architecture named directly before the number (`x86-64 `20032``), else the first one named after it as `on <arch>`
# before another number or the end of the sentence.
PAIR = re.compile(rf"\b(\d{{2}},?\d{{3}})\b[`\s]*/[`\s]*\b(\d{{2}},?\d{{3}})\b")
BEFORE = re.compile(rf"{ARCH}[`\s]*$", re.I)
AFTER = re.compile(rf"^(?:(?!\d{{2}},?\d{{3}})[^.;]){{0,100}}?\bon\s+`?{ARCH}", re.I)


def arch_of(name: str) -> str:
    return "x86-64" if name.lower().startswith("x86") else "aarch64"


def stated(text: str) -> tuple[set[tuple[str, int]], list[str]]:
    """The `(architecture, number)` pairs that `text` states, and the numbers that name no architecture."""
    text = re.sub(r"\s*\n\s*(//[/!]?\s*)?|\s+", " ", text)
    found, unanchored, paired = set(), [], set()
    for m in PAIR.finditer(text):
        found |= {("x86-64", int(m.group(1).replace(",", ""))), ("aarch64", int(m.group(2).replace(",", "")))}
        paired |= {m.start(1), m.start(2)}
    for m in re.finditer(NUM, text):
        if m.start() in paired:
            continue
        n = int(m.group().replace(",", ""))
        before, after = BEFORE.search(text[: m.start()]), AFTER.match(text[m.end() :])
        hit = before or after
        if hit:
            found.add((arch_of(hit.group(1)), n))
        else:
            unanchored.append(f"{n} names no architecture")
    return found, unanchored


def lean_values(scheme: str, arch: str) -> tuple[int, int]:
    """`(<scheme>StackSize, wrapperStackSize)` of `<Scheme>Asm.Statement.<arch>`. The x86-64 and the
    AArch64 statements cannot be imported together."""
    ns = f"{scheme.capitalize()}Asm.Statement.{arch}"
    with tempfile.TemporaryDirectory() as td:
        f = Path(td) / "stack.lean"
        f.write_text(f'import {ns}\n#eval IO.println s!"{{{ns}.{scheme}StackSize}} {{{ns}.wrapperStackSize}}"\n')
        out = subprocess.run(["lake", "env", "lean", str(f)], cwd=ROOT, capture_output=True, text=True, check=True)
    callee, wrapper = map(int, out.stdout.split())
    return callee, wrapper


def problems(text: str, allowed: dict[str, set[int]], required: dict[str, int]) -> list[str]:
    """What is wrong with the stack budget in `text`: a five-digit number that names no architecture or is no
    Lean value of the architecture it names, or a value of `required` (one per architecture, the values `text` must
    state) that does not appear with its architecture."""
    found, out = stated(text)
    out += [f"{n} is no Lean stack size on {arch}" for arch, n in sorted(found) if n not in allowed[arch]]
    out += [f"stack size {n} on {arch} is missing" for arch, n in required.items() if (arch, n) not in found]
    return out


def missing(text: str, required: list[int]) -> list[str]:
    """The values of `required` that do not appear in `text`, as a number of their own."""
    found = {int(m.group().replace(",", "")) for m in NUMBER.finditer(text)}
    return [f"leanXMSS stack size {n} is missing" for n in required if n not in found]


def stray(text: str, allowed: set[int]) -> list[str]:
    """The four-digit numbers that are no leanXMSS Lean value, on the lines of `text` that state its
    budget: those that hold one of `allowed` or name `xmssStackSize` or `wrapperStackSize`."""
    out = []
    for i, line in enumerate(text.splitlines(), 1):
        found = {int(m.group().replace(",", "")) for m in FOUR_DIGITS.finditer(line)}
        if found & allowed or BUDGET_NAME.search(line):
            out += [f"line {i}: {n} is no leanXMSS stack size" for n in sorted(found - allowed)]
    return out


def xmss_self_test(xmss: list[int], xmss_all: set[int]) -> None:
    good = f"{xmss[0]:,} on x86-64 and {xmss[1]} on AArch64"
    assert missing(good, xmss) == [], good
    stale = f"{xmss[0] + 16} on x86-64 and {xmss[1]} on AArch64"
    assert missing(stale, xmss), stale
    longer = f"{xmss[0]}0 on x86-64 and {xmss[1]} on AArch64"
    assert missing(longer, xmss), longer
    assert stray(good, xmss_all) == [], good
    sized = f"{good}, and 2264-byte signatures"
    assert stray(sized, xmss_all) == [], sized
    beside = f"{xmss[0] + 16} on x86-64 and {xmss[1]} on AArch64\n{good}"
    assert missing(beside, xmss) == [] and stray(beside, xmss_all), beside
    named = f"wrapperStackSize: {xmss[0] + 16}"
    assert stray(named, xmss_all), named
    other = f"{good}\n1,300 signatures"
    assert stray(other, xmss_all) == [], other


def signature_budget_paragraph(text: str) -> str:
    paragraphs = [p for p in text.split("\n\n") if "`wrapperStackSize` bytes of stack" in p]
    if len(paragraphs) != 1:
        raise ValueError(f"expected one signature wrapperStackSize paragraph, found {len(paragraphs)}")
    return paragraphs[0]


def copy_problems(rel: str, text: str, allowed: dict[str, set[int]], required: dict[str, int]) -> list[str]:
    if rel == "bindings/README.md":
        try:
            text = signature_budget_paragraph(text)
        except ValueError as exc:
            return [str(exc)]
    return problems(text, allowed, required)


def self_test(allowed: dict[str, set[int]], wrappers: dict[str, int]) -> None:
    x, a = wrappers["x86-64"], wrappers["aarch64"]
    good = f"{x:,} on x86-64 and {a} on AArch64"
    assert problems(good, allowed, wrappers) == [], good
    sized = f"{good}, and 10002-byte records"
    assert problems(sized, allowed, wrappers) == [], sized
    assert problems(f"x86-64 `{x}`, AArch64 `{a}`", allowed, wrappers) == []
    assert problems(f"{x} / {a} byte frame", allowed, wrappers) == []
    stale = f"{x + 16} on x86-64 and {a} on AArch64"
    assert problems(stale, allowed, wrappers), stale
    missing = f"{x} on x86-64"
    assert problems(missing, allowed, wrappers), missing
    swapped = f"{a} on x86-64 and {x} on AArch64"
    assert problems(swapped, allowed, wrappers), swapped
    bare = f"{x} and {a}"
    assert problems(bare, allowed, wrappers), bare
    readme = "bindings/README.md"
    signature = "The proved wrapper uses `wrapperStackSize` bytes of stack: "
    vm = "\n\nThe VM uses 18,768 bytes of stack and 100,196 working words."
    assert copy_problems(readme, signature + good + vm, allowed, wrappers) == []
    assert copy_problems(readme, signature + stale + vm, allowed, wrappers)
    assert copy_problems(readme, signature + missing + vm, allowed, wrappers)
    assert copy_problems(readme, vm, allowed, wrappers)
    assert copy_problems(readme, signature + good + "\n\n" + signature + good, allowed, wrappers)


def main() -> int:
    x64, arm = lean_values("sphincs", "X64"), lean_values("sphincs", "Arm")
    xmss_x64, xmss_arm = lean_values("xmss", "X64"), lean_values("xmss", "Arm")
    allowed = {"x86-64": set(x64), "aarch64": set(arm)}
    wrappers = {"x86-64": x64[1], "aarch64": arm[1]}
    callees = {"x86-64": x64[0], "aarch64": arm[0]}
    self_test(allowed, wrappers)
    xmss_stated = {
        "callee": [xmss_x64[0], xmss_arm[0]],
        "wrapper": [xmss_x64[1], xmss_arm[1]],
        "both": [*xmss_x64, *xmss_arm],
    }
    xmss_allowed = {*xmss_x64, *xmss_arm}
    xmss_self_test(xmss_stated["wrapper"], xmss_allowed)
    failed = False
    for rel in COPIES:
        required = callees if rel in CALLEE_ONLY else wrappers
        for p in copy_problems(rel, (REPO / rel).read_text(), allowed, required):
            print(f"error: {rel}: {p}", file=sys.stderr)
            failed = True
    for rel, which in XMSS_COPIES.items():
        text = (REPO / rel).read_text()
        for p in missing(text, xmss_stated[which]) + stray(text, xmss_allowed):
            print(f"error: {rel}: {p}", file=sys.stderr)
            failed = True
    if failed:
        return 1
    print(f"stack budget: {len(COPIES)} copies match wrapperStackSize {wrappers['x86-64']} (x86-64), {wrappers['aarch64']} (AArch64)")
    print(
        f"stack budget: {len(XMSS_COPIES)} copies hold leanXMSS's wrapperStackSize {xmss_x64[1]} (x86-64),"
        f" {xmss_arm[1]} (AArch64) or its xmssStackSize {xmss_x64[0]}, {xmss_arm[0]}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
