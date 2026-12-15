#!/usr/bin/env python3
"""Checks that every copy of a proved stack budget equals its Lean value.

The Lean values are `sphincsStackSize`, `xmssStackSize` and each scheme's `wrapperStackSize`, of
`SphincsAsm.Statement.{X64,Arm}` and `XmssAsm.Statement.{X64,Arm}`, evaluated by `lake env lean` in
the built project.

The copies of leanSPHINCS's budget are `COPIES`: the four `lean_pq_native.h` headers,
`bindings/README.md`, `bindings/rust/src/sphincs.rs`, `bindings/proved_sphincs/src/lib.rs` and
`formal/lean_sig_asm/TCB.md`. A copy passes when every five-digit number in it (`22320` or
`22,320`) other than a size (`10002-byte`) is one of the four Lean values, and both
`wrapperStackSize` values appear in it.

The copies of leanXMSS's budget are `XMSS_COPIES`, each with the values it states: `xmssStackSize`
of both architectures, `wrapperStackSize` of both, or all four. Its values have four digits, as
many other numbers in these files do, so a copy passes when each value it states appears in it
(`5888` or `5,888`): a copy that a change of the Lean value left behind lacks the new value.

Before the check, a self-test plants a stale budget and a missing one in a temporary copy and
expects both rejected, for each scheme.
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
]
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
FIVE_DIGITS = re.compile(r"\b\d{2},?\d{3}\b(?!-byte)")
NUMBER = re.compile(r"\b\d{1,3}(,\d{3})+\b|\b\d+\b")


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


def problems(text: str, allowed: set[int], wrappers: tuple[int, int]) -> list[str]:
    """What is wrong with the stack budget in `text`: a five-digit number that is no Lean value, or
    a `wrapperStackSize` value that does not appear."""
    found = {int(m.group().replace(",", "")) for m in FIVE_DIGITS.finditer(text)}
    out = [f"{n} is no Lean stack size" for n in sorted(found - allowed)]
    out += [f"wrapperStackSize {w} is missing" for w in wrappers if w not in found]
    return out


def missing(text: str, required: list[int]) -> list[str]:
    """The values of `required` that do not appear in `text`, as a number of their own."""
    found = {int(m.group().replace(",", "")) for m in NUMBER.finditer(text)}
    return [f"leanXMSS stack size {n} is missing" for n in required if n not in found]


def self_test(allowed: set[int], wrappers: tuple[int, int], xmss: list[int]) -> None:
    good = f"{wrappers[0]:,} on x86-64 and {wrappers[1]} on AArch64"
    assert problems(good, allowed, wrappers) == [], good
    sized = f"{good}, and 10002-byte records"
    assert problems(sized, allowed, wrappers) == [], sized
    stale = f"{wrappers[0] + 16} on x86-64 and {wrappers[1]} on AArch64"
    assert problems(stale, allowed, wrappers), stale
    one = f"{wrappers[0]} on x86-64"
    assert problems(one, allowed, wrappers), one

    good = f"{xmss[0]:,} on x86-64 and {xmss[1]} on AArch64"
    assert missing(good, xmss) == [], good
    stale = f"{xmss[0] + 16} on x86-64 and {xmss[1]} on AArch64"
    assert missing(stale, xmss), stale
    longer = f"{xmss[0]}0 on x86-64 and {xmss[1]} on AArch64"
    assert missing(longer, xmss), longer


def main() -> int:
    x64, arm = lean_values("sphincs", "X64"), lean_values("sphincs", "Arm")
    xmss_x64, xmss_arm = lean_values("xmss", "X64"), lean_values("xmss", "Arm")
    allowed = {*x64, *arm}
    wrappers = (x64[1], arm[1])
    stated = {
        "callee": [xmss_x64[0], xmss_arm[0]],
        "wrapper": [xmss_x64[1], xmss_arm[1]],
        "both": [*xmss_x64, *xmss_arm],
    }
    self_test(allowed, wrappers, stated["wrapper"])
    failed = False
    for rel in COPIES:
        for p in problems((REPO / rel).read_text(), allowed, wrappers):
            print(f"error: {rel}: {p}", file=sys.stderr)
            failed = True
    for rel, which in XMSS_COPIES.items():
        for p in missing((REPO / rel).read_text(), stated[which]):
            print(f"error: {rel}: {p}", file=sys.stderr)
            failed = True
    if failed:
        return 1
    print(f"stack budget: {len(COPIES)} copies match wrapperStackSize {wrappers[0]} (x86-64), {wrappers[1]} (AArch64)")
    print(
        f"stack budget: {len(XMSS_COPIES)} copies hold leanXMSS's wrapperStackSize {xmss_x64[1]} (x86-64),"
        f" {xmss_arm[1]} (AArch64) or its xmssStackSize {xmss_x64[0]}, {xmss_arm[0]}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
