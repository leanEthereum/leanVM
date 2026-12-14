#!/usr/bin/env python3
"""Checks the copies of the proved stack budget that this script lists against their Lean values.

The Lean values are `sphincsStackSize` and `wrapperStackSize` of `SphincsAsm.Statement.X64` and
`SphincsAsm.Statement.Arm`, evaluated by `lake env lean` in the built project. The copies are
`COPIES`: the four `lean_pq_native.h` headers, `bindings/README.md`, `bindings/rust/src/sphincs.rs`,
`bindings/proved_sphincs/src/lib.rs`, `formal/lean_sig_asm/TCB.md` and the two Rust sources of the
proved build, `formal/lean_sig_asm/rustc/sphincs.rs` and `rustc/wrapper.rs`. A copy passes when every
five-digit number in it (`22320` or `22,320`) other than a size (`10002-byte`) is one of the four
Lean values, and the values it must state appear in it: both `wrapperStackSize` values, except in
`rustc/sphincs.rs`, which states both `sphincsStackSize` values. Lean docstrings are not checked:
they cite the constants instead of the numbers.

Before the check, a self-test plants a stale budget and a missing one in a temporary copy and
expects both rejected.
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
FIVE_DIGITS = re.compile(r"\b\d{2},?\d{3}\b(?!-byte)")


def lean_values(arch: str) -> tuple[int, int]:
    """`(sphincsStackSize, wrapperStackSize)` of `SphincsAsm.Statement.<arch>`. The x86-64 and the
    AArch64 statements cannot be imported together."""
    ns = f"SphincsAsm.Statement.{arch}"
    with tempfile.TemporaryDirectory() as td:
        f = Path(td) / "stack.lean"
        f.write_text(f'import {ns}\n#eval IO.println s!"{{{ns}.sphincsStackSize}} {{{ns}.wrapperStackSize}}"\n')
        out = subprocess.run(["lake", "env", "lean", str(f)], cwd=ROOT, capture_output=True, text=True, check=True)
    callee, wrapper = map(int, out.stdout.split())
    return callee, wrapper


def problems(text: str, allowed: set[int], wrappers: tuple[int, int]) -> list[str]:
    """What is wrong with the stack budget in `text`: a five-digit number that is no Lean value, or
    a value of `wrappers` (the values `text` must state) that does not appear."""
    found = {int(m.group().replace(",", "")) for m in FIVE_DIGITS.finditer(text)}
    out = [f"{n} is no Lean stack size" for n in sorted(found - allowed)]
    out += [f"stack size {w} is missing" for w in wrappers if w not in found]
    return out


def self_test(allowed: set[int], wrappers: tuple[int, int]) -> None:
    good = f"{wrappers[0]:,} on x86-64 and {wrappers[1]} on AArch64"
    assert problems(good, allowed, wrappers) == [], good
    sized = f"{good}, and 10002-byte records"
    assert problems(sized, allowed, wrappers) == [], sized
    stale = f"{wrappers[0] + 16} on x86-64 and {wrappers[1]} on AArch64"
    assert problems(stale, allowed, wrappers), stale
    missing = f"{wrappers[0]} on x86-64"
    assert problems(missing, allowed, wrappers), missing


def main() -> int:
    x64, arm = lean_values("X64"), lean_values("Arm")
    allowed = {*x64, *arm}
    wrappers = (x64[1], arm[1])
    self_test(allowed, wrappers)
    failed = False
    for rel in COPIES:
        required = (x64[0], arm[0]) if rel in CALLEE_ONLY else wrappers
        for p in problems((REPO / rel).read_text(), allowed, required):
            print(f"error: {rel}: {p}", file=sys.stderr)
            failed = True
    if failed:
        return 1
    print(f"stack budget: {len(COPIES)} copies match wrapperStackSize {wrappers[0]} (x86-64), {wrappers[1]} (AArch64)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
