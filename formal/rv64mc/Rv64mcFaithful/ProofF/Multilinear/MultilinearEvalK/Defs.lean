/-
  Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalK.Defs

  **The contract of `verifier::multilinear::multilinear_eval::<K>` as the faithful image compiles it**
  (`MultilinearEvalKC`), adapted from the legacy `Spec.Multilinear.MultilinearEvalKV` (not the slice form
  `Spec.Multilinear.MultilinearEvalK`, which the image does not have). Its one call site, `walk`'s public-input claim
  (`multilinear_eval(&[K(low), K(high)], &[public_challenge])`), is specialized into it at O3: it takes the table's two
  `K`s by value (`a1`, `a2`) and the point's one `E` by its limbs (`a3`, `a4`), and writes the
  `Result<E, VerifierError>` (`GenF.Layouts.ResultE`) at `sret` (`a0`). The length check is folded away and nothing is
  called (`clmul` and `Scaler::mul`'s plain product are inlined), so it never stops and always returns `Ok`.

  The post is the Model's, two-sided: where `Model.multilinearEvalRust [eNew a1, eNew a2] [ofLimbsW (a3, a4)]` has a
  value (here always), the `Ok` tag and the value's limbs at the slot; where it fails, the `Err` tag.

  ## Main definitions

  * `SlotOk`, `ResultEAtH`, `MultilinearEvalKPost`, `MultilinearEvalKC`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Cut
import Rv64mc.Model.Multilinear
import Rv64mc.GenF.Layouts

namespace Rv64mc.ProofF.Multilinear.MultilinearEvalK

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.ProofF.BytecodeNew

/-- **The result's slot**: `GenF.Layouts.ResultE.byteSize` bytes at `a`, 8-aligned, writable by a callee whose stack
pointer is `sp` (`DstOk`: in the heap or in the caller's stack), in a window. -/
def SlotOk (env : EnvH) (sp a : Word) : Prop :=
  a.toNat % 8 = 0 ∧ DstOk env sp a GenF.Layouts.ResultE.byteSize ∧
    inWindow a GenF.Layouts.ResultE.byteSize = true

/-- **A `Result<E, VerifierError>` at `a`** (`GenF.Layouts.ResultE`) for the Model's `Option E`: `Ok` (tag `0`) with
the value's limbs, or the `Err` tag `1`. -/
def ResultEAtH (m : MachineState) (a : Word) : Option E → Prop
  | some v => m.getMem a = BitVec.ofNat 64 GenF.Layouts.ResultE.Ok.tag ∧
      m.getMem (a + BitVec.ofNat 64 GenF.Layouts.ResultE.Ok.f0) = (Model.limbs v).1 ∧
      m.getMem (a + BitVec.ofNat 64 (GenF.Layouts.ResultE.Ok.f0 + 8)) = (Model.limbs v).2
  | none => m.getMem a = BitVec.ofNat 64 GenF.Layouts.ResultE.Err.tag

/-- **`multilinear_eval::<K>`'s result**: `Model.multilinearEvalRust` over the two `K`s' `E` images and the point, at
the slot `a0`. -/
def MultilinearEvalKPost (regs : Reg → Word) (_m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  ResultEAtH m' (regs .x10) (Model.multilinearEvalRust [Model.eNew (regs .x11), Model.eNew (regs .x12)]
    [Model.ofLimbsW (regs .x13, regs .x14)])

/-- **`multilinear_eval::<K>` of the image**: from the slot (`SlotOk`), `MultilinearEvalKPost`; it writes only its
stack and the slot's 24 bytes, and never stops. -/
def MultilinearEvalKC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsTH env p i need (fun regs _ => SlotOk env (regs .x2) (regs .x10)) MultilinearEvalKPost
    (fun regs _ a => StackW env (regs .x2)
      (fun a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultE.byteSize) a)

end Rv64mc.ProofF.Multilinear.MultilinearEvalK
