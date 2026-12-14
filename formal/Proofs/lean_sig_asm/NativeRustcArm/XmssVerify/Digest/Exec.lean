module

public import NativeRustcArm.XmssVerify.Blocks
public import Elf.Arm.Sym
public meta import Bridge.NativeRustcArm.Code.Xmss.XmssVerify

/-!
# The digest's block, run by the symbolic executor in five pieces

`b4` reads the raw signature (X21), the key (X20, X24), `FRAME` in rustc's data (its label) and
the message (X19). These may overlap one another, so `b4` runs in five pieces, each with the frame
as region 0 (SP its base, X29 the saved registers, X22 `1968`, X28 `3264`) and at most one of them
as region 1:

- `p1`: the randomizer's first 16 bytes to `1968`, X10 its last 2; X0, X1, X2 the call's
  arguments;
- `p2`: those 2 bytes to `1984`, `P` to `1986`, the root to `2004`, X8 `FRAME`'s address;
- `p3`: `FRAME`'s first 16 bytes to `2022`, `T147` to `2046`, X10 its bytes `16 .. 24`;
- `p4`: those 8 bytes to `2038`, the message to `2050`, the input's bytes `16 .. 24` to `3352`,
  X9 and X10 its bytes `24 .. 32` and `48 .. 56`;
- `p5`: the input's other bytes to `3336`, `BE32(e)` to `3454` and `28`, the call.
-/

namespace NativeRustcArm.XmssVerifyProof.Digest

open NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify

@[expose] public section

/-- The frame's registers every piece knows: X22 `1968`, X28 `3264`, X29 the saved registers. -/
def frameRegs : List (XReg × Sym) := [(.X22, .ptr 0 1968), (.X28, .ptr 0 3264), (.X29, .ptr 0 5088)]

/-- A piece's state: region 0 the frame (SP its base), region 1 `n` bytes, the registers `k`. -/
def pieceS (n : Nat) (k : List (XReg × Sym)) (labels : List (Label × Nat) := []) : SState :=
  init [(5184, true), (n, false)] (.ptr 0 0) (k ++ frameRegs) labels

def p1 : List Directive := b4.take 9
def p2 : List Directive := (b4.drop 9).take 13
def p3 : List Directive := (b4.drop 22).take 7
def p4 : List Directive := (b4.drop 29).take 13
def p5 : List Directive := b4.drop 42

/-- `p1`: region 1 the raw signature (X21). -/
def s1 : SState := pieceS 1894 [(.X21, .ptr 1 0)]
/-- `p2`: region 1 the key (X20, X24 its byte 18). -/
def s2 : SState := pieceS 36 [(.X24, .ptr 1 18), (.X20, .ptr 1 0)]
/-- `p3`: region 1 the first 24 bytes of `FRAME` (X8, its label). -/
def s3 : SState := pieceS 24 [(.X8, .label NativeRustcArm.XmssVerifyProof.framedContextLabel)]
  [(NativeRustcArm.XmssVerifyProof.framedContextLabel, 1)]
/-- `p4`: region 1 the message (X19). -/
def s4 : SState := pieceS 36 [(.X19, .ptr 1 0)]
/-- `p5`: the frame alone; X9, X10 the frame's bytes `1992` and `2016`. -/
def s5 : SState := init [(5184, true)] (.ptr 0 0)
  ([(.X9, .load 0 1992 8), (.X10, .load 0 2016 8)] ++ frameRegs)

end

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block run_p1 := exec p1 s1
sym_block run_p2 := exec p2 s2
sym_block run_p3 := exec p3 s3
sym_block run_p4 := exec p4 s4
sym_block run_p5 := exec p5 s5

end NativeRustcArm.XmssVerifyProof.Digest
