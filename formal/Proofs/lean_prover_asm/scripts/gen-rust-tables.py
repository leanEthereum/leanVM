#!/usr/bin/env python3
"""Keccak-f's tables as the prover's crates write them, as Lean literals.

Reads `RC`, `RHO` and `PI` from `crates/keccak256/src/lib.rs` and `KECCAK_RC`, `KECCAK_RHO` and
`KECCAK_PI` from `crates/verifier/src/hash.rs`: the round constants and rotations from their array
literals, `PI` by evaluating its `const` loop (`p[i] = <expr>` over `i < STATE_LANES`, with
`let (x, y) = (<expr>, <expr>)` if the loop binds them). It writes them, and their equality to the
statement's `keccakRC`, `keccakRho` and `keccakPi`, into
`ProverAsm/Model/KeccakGkr/Verifier/RustTables.lean`.

Usage, from anywhere:
  scripts/gen-rust-tables.py            # writes RustTables.lean
  scripts/gen-rust-tables.py --check    # fails unless RustTables.lean is what the sources give
"""

import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
PKG = HERE.parent
REPO = PKG.parent.parent.parent
OUT = PKG / "ProverAsm/Model/KeccakGkr/Verifier/RustTables.lean"
SOURCES = [
    ("keccak256", REPO / "crates/keccak256/src/lib.rs", "RC", "RHO", "PI"),
    ("verifier", REPO / "crates/verifier/src/hash.rs", "KECCAK_RC", "KECCAK_RHO", "KECCAK_PI"),
]
STATE_LANES = 25


def fail(msg):
    sys.exit(f"gen-rust-tables: {msg}")


def const_body(src, name, path):
    """The text between `pub const NAME: ... = ` and the `;` that ends the item."""
    m = re.search(rf"pub const {name}\s*:[^=]*=\s*", src)
    if not m:
        fail(f"{path}: no `pub const {name}`")
    i, depth = m.end(), 0
    for j in range(i, len(src)):
        c = src[j]
        if c in "[{(":
            depth += 1
        elif c in "]})":
            depth -= 1
        elif c == ";" and depth == 0:
            return src[i:j].strip()
    fail(f"{path}: `{name}` does not end")


def int_array(body, name, path):
    if not (body.startswith("[") and body.endswith("]")):
        fail(f"{path}: `{name}` is not an array literal")
    items = [t.strip().replace("_", "") for t in body[1:-1].split(",") if t.strip()]
    try:
        return [int(t, 0) for t in items]
    except ValueError:
        fail(f"{path}: `{name}` has an entry that is not an integer literal")


EXPR = re.compile(r"^[\sixy0-9+*/%()]+$")


def eval_expr(expr, env, path):
    if not EXPR.match(expr):
        fail(f"{path}: `{expr}` is not an expression of `i`, `x`, `y` and integers")
    return eval(expr.replace("/", "//"), {"__builtins__": {}}, dict(env))


def pi_loop(body, name, path):
    """`PI`'s `const` block: an array of zeros, `i` from `0` while below `STATE_LANES`, the store."""
    lines = [l.strip() for l in body.strip("{} \n").splitlines() if l.strip()]
    pat = [
        r"let mut (\w+) = \[0(usize)?; STATE_LANES\];",
        r"let mut i = 0;",
        r"while i < STATE_LANES \{",
    ]
    for p, l in zip(pat, lines):
        if not re.fullmatch(p, l):
            fail(f"{path}: `{name}`'s loop line `{l}` is not of the expected form `{p}`")
    arr = re.fullmatch(pat[0], lines[0]).group(1)
    rest = lines[3:]
    bind = None
    if rest and rest[0].startswith("let (x, y)"):
        m = re.fullmatch(r"let \(x, y\) = \((.+), (.+)\);", rest[0])
        if not m:
            fail(f"{path}: `{name}`'s `let (x, y)` is not of the expected form")
        bind = (m.group(1), m.group(2))
        rest = rest[1:]
    m = re.fullmatch(rf"{arr}\[i\] = (.+);", rest[0]) if rest else None
    if not m or rest[1:] != ["i += 1;", "}", arr]:
        fail(f"{path}: `{name}`'s loop is not `{arr}[i] = <expr>; i += 1;` then `{arr}`")
    out = []
    for i in range(STATE_LANES):
        env = {"i": i}
        if bind:
            env["x"] = eval_expr(bind[0], env, path)
            env["y"] = eval_expr(bind[1], env, path)
        out.append(eval_expr(m.group(1), env, path))
    return out


def tables():
    out = []
    for crate, path, rc, rho, pi in SOURCES:
        src = path.read_text()
        rel = path.relative_to(REPO)
        rcs = int_array(const_body(src, rc, rel), rc, rel)
        rhos = int_array(const_body(src, rho, rel), rho, rel)
        pis = pi_loop(const_body(src, pi, rel), pi, rel)
        if len(rcs) != 24 or len(rhos) != STATE_LANES:
            fail(f"{rel}: `{rc}` or `{rho}` has the wrong length")
        out.append((crate, rel, (rc, rcs), (rho, rhos), (pi, pis)))
    return out


def lean(ts):
    def wrap(xs, fmt, per):
        rows = [", ".join(fmt(x) for x in xs[k:k + per]) for k in range(0, len(xs), per)]
        return "[\n  " + ",\n  ".join(rows) + "]"

    parts = []
    for crate, rel, (rc, rcs), (rho, rhos), (pi, pis) in ts:
        p = crate
        parts.append(f'''/-- `{rc}` (`{rel}`). -/
def {p}RC : List UInt64 := {wrap(rcs, lambda v: f"0x{v:016X}", 4)}

/-- `{rho}` (`{rel}`). -/
def {p}RHO : List Nat := {wrap(rhos, str, 25)}

/-- `{pi}` (`{rel}`), its `const` loop evaluated. -/
def {p}PI : List Nat := {wrap(pis, str, 25)}

theorem {p}RC_eq : {p}RC = keccakRC := by heavy_decide

theorem {p}RHO_eq : {p}RHO = keccakRho := by heavy_decide

theorem {p}PI_eq : ∀ i < 25, {p}PI.getD i 0 = keccakPi i := by heavy_decide
''')
    body = "\n".join(parts)
    return f'''-- Generated by `scripts/gen-rust-tables.py` from the crates' sources; do not edit.
module

public import Spec.Keccak
import ProverAsm.Heavy
public meta import Spec.Keccak

/-!
# Keccak-f's tables in the prover's crates are the statement's

`keccak256`'s `RC`, `RHO`, `PI` (which the witness build reads through `primitives::hash`) and the
verifier crate's `KECCAK_RC`, `KECCAK_RHO`, `KECCAK_PI`, as the crates write them, and their
equality to `keccakRC`, `keccakRho` and `keccakPi`. `scripts/gen-rust-tables.py --check` fails when
the sources change. The output and input words' windows (`OUTPUT_WINDOWS`, `INPUT_WINDOWS`) are
modelled from their `const` loops in `ProverAsm.Model.Layout.Verifier` (`outputWordWindowsRs_eq`,
`inputWordWindowsRs_eq`, `outputWordsCountRs_eq`, `inputWordsCountRs_eq`).
-/

namespace ProverAsm.Model.KeccakGkr.Verifier

open LeanVM.Parameters

@[expose] public section

{body}
end

end ProverAsm.Model.KeccakGkr.Verifier
'''


def main():
    args = sys.argv[1:]
    text = lean(tables())
    if args == []:
        OUT.write_text(text)
    elif args == ["--check"]:
        if not OUT.exists() or OUT.read_text() != text:
            fail(f"{OUT.relative_to(REPO)} is not what the crates' sources give: run scripts/gen-rust-tables.py")
    else:
        sys.exit("usage: scripts/gen-rust-tables.py [--check]")


if __name__ == "__main__":
    main()
