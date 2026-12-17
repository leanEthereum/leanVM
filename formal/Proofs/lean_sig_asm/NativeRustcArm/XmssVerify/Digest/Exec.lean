module

public import NativeRustcArm.XmssVerify.Blocks
public import Elf.Arm.Sym
public meta import Bridge.NativeRustcArm.Code.Xmss.XmssVerify

/-!
# The digest's block, run by the symbolic executor in nine pieces

`b4` reads the raw signature (X21, its randomizer from byte 4), the message (X19), the key (X20 its
public parameter, X22 its root) and `FRAME`'s first 16 bytes in rustc's data (X9, its label). The
key, the message and the signature may overlap one another, and the executor keeps its regions
apart, so `b4` runs in nine pieces, each with the frame as region 0 (SP its base, X26 `2856`, X29
the saved registers) and at most one other region as region 1, cut where the loads change region.
A register a piece loads stays in the next ones as itself (`Sym.reg`), and the glue says what it
holds.

- `p1`: `R`'s bytes `0 .. 16` loaded (X8, X9), X0 `4096`;
- `p2`: the message's bytes `0 .. 8` loaded (X12), `R`'s bytes `0 .. 8` to `2856`, X0 `6168`;
- `p3`: `P`'s bytes `0 .. 16` and `16 .. 20` loaded (X10, X8, then X8), `R`'s bytes `8 .. 16` to
  `2864`, the message's bytes `0 .. 8` to `2936`, `P`'s bytes `0 .. 16` to `2876`, X9 `FRAME`'s
  address, X1 `4456`, X2 `124`;
- `p4`: `R`'s bytes `16 .. 20` loaded (X10), `P`'s bytes `16 .. 20` to `2892`;
- `p5`: the root's bytes `0 .. 16` loaded (X11, X8), `R`'s bytes `16 .. 20` to `2872`, the
  message's bytes `0 .. 8` to `4536`, the root's bytes `8 .. 16` to `2904`;
- `p6`: `FRAME`'s bytes `0 .. 16` loaded (X8, X10);
- `p7`: the root's bytes `16 .. 20` loaded (X9), the root's bytes `0 .. 8` and `16 .. 20` to `2896`
  and `2912`, `BE32(e)` (X25) to `4576`, `FRAME`'s bytes `0 .. 16` to `2916`;
- `p8`: the message's bytes `8 .. 40` loaded (X11, X9, X8, X10), the immediate `1\0\0\0` to
  `2932`;
- `p9`: the frame alone: X19 `6168`, the message's bytes `8 .. 40` to `4544`, the scratch's first
  80 bytes copied to `4456`, the call.
-/

namespace NativeRustcArm.XmssVerifyProof.Digest

open NativeRustcArm.Sym NativeRustcArm.Xmss.XmssVerify

@[expose] public section

/-- The frame's registers every piece knows: X26 `2856`, X29 the saved registers. -/
def frameRegs : List (XReg × Sym) := [(.X26, .ptr 0 2856), (.X29, .ptr 0 6512)]

/-- A piece's state: region 0 the frame (SP its base), region 1 `n` bytes, the registers `k`. -/
def pieceS (n : Nat) (k : List (XReg × Sym)) (labels : List (Label × Nat) := []) : SState :=
  init [(6608, true), (n, false)] (.ptr 0 0) (k ++ frameRegs) labels

def p1 : List Directive := b4.take 3
def p2 : List Directive := (b4.drop 3).take 4
def p3 : List Directive := (b4.drop 7).take 10
def p4 : List Directive := (b4.drop 17).take 2
def p5 : List Directive := (b4.drop 19).take 4
def p6 : List Directive := (b4.drop 23).take 1
def p7 : List Directive := (b4.drop 24).take 7
def p8 : List Directive := (b4.drop 31).take 3
def p9 : List Directive := b4.drop 34

/-- `p1`: region 1 the raw signature (X21). -/
def s1 : SState := pieceS 2264 [(.X21, .ptr 1 0)]
/-- `p2`: region 1 the message (X19); X0 the frame's `4096`. -/
def s2 : SState := pieceS 40 [(.X19, .ptr 1 0), (.X0, .ptr 0 4096)]
/-- `p3`: region 1 the key (X20); X1 the frame's `4096`. -/
def s3 : SState := pieceS 40 [(.X20, .ptr 1 0), (.X1, .ptr 0 4096)]
/-- `p4`: region 1 the raw signature (X21). -/
def s4 : SState := pieceS 2264 [(.X21, .ptr 1 0)]
/-- `p5`: region 1 the key (X22 its byte 20). -/
def s5 : SState := pieceS 40 [(.X22, .ptr 1 20)]
/-- `p6`: region 1 the first 16 bytes of `FRAME` (X9, its label). -/
def s6 : SState := pieceS 16
  [(.X9, .label NativeRustcArm.XmssVerifyProof.framedContextLabel)]
  [(NativeRustcArm.XmssVerifyProof.framedContextLabel, 1)]
/-- `p7`: region 1 the key (X22 its byte 20). -/
def s7 : SState := pieceS 40 [(.X22, .ptr 1 20)]
/-- `p8`: region 1 the message (X19). -/
def s8 : SState := pieceS 40 [(.X19, .ptr 1 0)]
/-- `p9`: the frame alone; X0, X1, X2 the call's arguments. -/
def s9 : SState := init [(6608, true)] (.ptr 0 0)
  ([(.X0, .ptr 0 6168), (.X1, .ptr 0 4456), (.X2, .lit 124)] ++ frameRegs)

end

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block run_p1 := exec p1 s1
sym_block run_p2 := exec p2 s2
sym_block run_p3 := exec p3 s3
sym_block run_p4 := exec p4 s4
sym_block run_p5 := exec p5 s5
sym_block run_p6 := exec p6 s6
sym_block run_p7 := exec p7 s7
sym_block run_p8 := exec p8 s8
sym_block run_p9 := exec p9 s9

end NativeRustcArm.XmssVerifyProof.Digest
