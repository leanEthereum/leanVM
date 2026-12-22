module

public import ProverAsm.Mle.Eq
public import Bridge.ProverAsm.Statement.Runtime.Pool
public import Bridge.Elf.X64.Spec.Mem

/-!
# `eq_eval`'s contract (x86-64)

`eq_eval(r, x) -> F192` (`primitives::multilinear`), the result returned through RDI: `r` at RSI
with its length in RDX, `x` at RCX with its length in R8, each an array of `F192`, three
little-endian words an element (`EsAt`). It reads two constants of `.rodata`: `ONE`'s low dword
(`.LCPI763_2`) and `G_SPILL_256`'s first 16 bytes (`.LCPI763_1`, 16-aligned, read by `vmovdqa`).

`EqEvalPost`: the 24 bytes at RDI hold the model's `eqEvalM r x` (`ProverAsm.Mle.eqEvalM`, the
specification's `eqEval`); memory is the same elsewhere; the callee-saved registers and the mapped
bytes are kept. It uses no stack but the return address, which the result must not overlap.
-/

namespace ProverX64V3Clmul.Mle.EqEval

open NativeRustcX64 LeanVM.Parameters
open ProverAsm.Runtime (WordAt addrOf)

@[expose] public section

/-- `ONE`'s low dword, which `vmovd` loads. -/
def oneConst : Label := ".LCPI763_2"

/-- `G_SPILL_256`'s first 16 bytes, which `vmovdqa` loads. -/
def spillConst : Label := ".LCPI763_1"

/-- The 16 bytes of `.LCPI763_1`, little-endian: `ProverAsm.FieldE.gSpill`. -/
def spillWord : Nat := ProverAsm.FieldE.gSpill.toNat

/-- `e`'s three limbs at `a`, little-endian words (`F192`'s layout). -/
def EAt (d : DataMem) (a : BitVec 64) (e : E) : Prop :=
  WordAt d a 8 (ProverAsm.Mle.F192.ofE e).c0.toNat ∧
    WordAt d (a + 8#64) 8 (ProverAsm.Mle.F192.ofE e).c1.toNat ∧
    WordAt d (a + 16#64) 8 (ProverAsm.Mle.F192.ofE e).c2.toNat

/-- The elements `xs` from `a`, 24 bytes each. -/
def EsAt (d : DataMem) (a : BitVec 64) (xs : List E) : Prop :=
  ∀ i (h : i < xs.length), EAt d (a + BitVec.ofNat 64 (24 * i)) xs[i]

/-- `eq_eval`'s precondition: the slices, the constants, the result's 24 bytes at RDI apart from the
return address. -/
def EqEvalPre [Kraken.Labels] (r x : List E) (m : MachineData) : Prop :=
  EsAt m.dmem (reg m .rsi) r ∧ reg m .rdx = BitVec.ofNat 64 r.length ∧
    (reg m .rsi).toNat + 24 * r.length < 2 ^ 64 ∧
    EsAt m.dmem (reg m .rcx) x ∧ reg m .r8 = BitVec.ofNat 64 x.length ∧
    (reg m .rcx).toNat + 24 * x.length < 2 ^ 64 ∧
    WordAt m.dmem (addrOf oneConst) 4 1 ∧ (addrOf oneConst).toNat + 4 ≤ 2 ^ 64 ∧
    WordAt m.dmem (addrOf spillConst) 16 spillWord ∧ (addrOf spillConst).toNat % 16 = 0 ∧
    (addrOf spillConst).toNat + 16 ≤ 2 ^ 64 ∧
    Mapped m.dmem (reg m .rdi) 24 ∧ NoWrap (reg m .rdi) 24 ∧ StackOk m 0 ∧
    Apart (reg m .rdi) 24 (rspOf m) 8

/-- `eq_eval`'s postcondition: `eqEvalM r x` at RDI. -/
def EqEvalPost (r x : List E) (m m' : MachineData) : Prop :=
  EAt m'.dmem (reg m .rdi) (ProverAsm.Mle.eqEvalM r x) ∧
    SameOutside m.dmem m'.dmem (InRange (reg m .rdi) 24) ∧ Saved m m'

end

end ProverX64V3Clmul.Mle.EqEval
