module

public import ProverX64V3Clmul.Mle.EqEval.Contract
public import ProverX64V3Clmul.Mle.FillDbl.CtrlExec
public import ProverX64V3Clmul.Calib.Run

/-!
# `fill_eq_doubling`'s contract (x86-64)

`fill_eq_doubling(r, ONE, out)` (`primitives::multilinear`, the seed `ONE` inlined): `r` at RDI with
its length `n` in RSI, `out` at RDX with its length in RCX, each an array of `F192` (`EsAt`). It
reads three constants of `.rodata`: `ONE`'s low 16 bytes (`.Lanon….51`), `G_SPILL_256`
(`.LCPI758_0`, 32-aligned) and its first 16 bytes (`.LCPI758_1`, 16-aligned). It uses 152 bytes of
stack below the return address.

`FillDblPre`: `out`'s length is `2^n` (the callers' `assert`), every region does not wrap around, and
the regions it writes (`out`, the frame) are apart from those it reads (`out` from `r` only when `r`
is not empty).
`FillDblPost`: `out[x] = eq(r, x)` (`ProverAsm.Mle.eqWeight r x`, `fillEqDoubling_eq`'s value for the
seed `1`), memory the same but `out` and the frame, the callee-saved registers and the mapped bytes
kept.
-/

namespace ProverX64V3Clmul.Mle.FillDbl

open NativeRustcX64 LeanVM.Parameters
open ProverAsm.Runtime (WordAt addrOf)
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt spillWord)

@[expose] public section

/-- The 32 bytes of `.LCPI758_0`, little-endian: `G_SPILL_256`. -/
def spill32Word : Nat := (ProverAsm.FieldLanes64.gSpillTable .W256).toNat

/-- `fill_eq_doubling`'s precondition. -/
structure FillDblPre [Kraken.Labels] (r : List E) (m : MachineData) : Prop where
  rAt : EsAt m.dmem (reg m .rdi) r
  rsi : reg m .rsi = BitVec.ofNat 64 r.length
  nwR : NoWrap (reg m .rdi) (24 * r.length)
  rcx : reg m .rcx = BitVec.ofNat 64 (2 ^ r.length)
  out : Mapped m.dmem (reg m .rdx) (24 * 2 ^ r.length)
  nwO : NoWrap (reg m .rdx) (24 * 2 ^ r.length)
  one : WordAt m.dmem (addrOf oneConst) 16 1
  nwOne : NoWrap (addrOf oneConst) 16
  s32 : WordAt m.dmem (addrOf spill32) 32 spill32Word
  s32A : (addrOf spill32).toNat % 32 = 0
  nwS32 : NoWrap (addrOf spill32) 32
  s16 : WordAt m.dmem (addrOf spill16) 16 spillWord
  s16A : (addrOf spill16).toNat % 16 = 0
  nwS16 : NoWrap (addrOf spill16) 16
  stack : StackOk m 152
  apOF : Apart (reg m .rdx) (24 * 2 ^ r.length) (stackBelow m 152) 160
  apOR : 0 < r.length → Apart (reg m .rdx) (24 * 2 ^ r.length) (reg m .rdi) (24 * r.length)
  apFR : 0 < r.length → Apart (stackBelow m 152) 160 (reg m .rdi) (24 * r.length)
  apOOne : Apart (reg m .rdx) (24 * 2 ^ r.length) (addrOf oneConst) 16
  apOS32 : Apart (reg m .rdx) (24 * 2 ^ r.length) (addrOf spill32) 32
  apOS16 : Apart (reg m .rdx) (24 * 2 ^ r.length) (addrOf spill16) 16
  apFOne : Apart (stackBelow m 152) 160 (addrOf oneConst) 16
  apFS32 : Apart (stackBelow m 152) 160 (addrOf spill32) 32
  apFS16 : Apart (stackBelow m 152) 160 (addrOf spill16) 16

/-- `fill_eq_doubling`'s postcondition: `out[x] = eq(r, x)`. -/
def FillDblPost (r : List E) (m m' : MachineData) : Prop :=
  (∀ x < 2 ^ r.length,
    EAt m'.dmem (reg m .rdx + BitVec.ofNat 64 (24 * x)) (ProverAsm.Mle.eqWeight r x)) ∧
    SameOutside m.dmem m'.dmem
      (fun p ↦ InRange (reg m .rdx) (24 * 2 ^ r.length) p ∨ InRange (stackBelow m 152) 152 p) ∧
    Saved m m'

end

end ProverX64V3Clmul.Mle.FillDbl
