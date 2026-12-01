/-
  Rv64mc.Spec.Multilinear.MultilinearEvalKV

  The contract of the image's `multilinear_eval::<K>` as compiled: its one call site, `walk`'s public-input claim
  (`multilinear_eval(&[K(low), K(high)], &[public_challenge])`, template steps 430 to 436 and 478 to 484), is
  specialized into it, so it takes the table's two `K`s by value (`a1`, `a2`) and the point's one `E` by its limbs
  (`a3`, `a4`) rather than slices, and its length check is folded away (it never returns `Err`). The result at
  `sret` (`a0`, a slot of `walk`'s frame) is `Model.multilinearEvalRust` over the two `K`s' `E` images and the point.
  `Spec.Multilinear.MultilinearEvalK.spec` reads slices from `a1` to `a4` and cannot be proved of this template.

  ## Main definitions

  * `Pre`, `Post`, `spec`
-/

import Rv64mc.Spec.Whir.Basic
import Rv64mc.Model.Multilinear

namespace Rv64mc.Spec.Multilinear.MultilinearEvalKV

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters

/-- The result's slot is the caller's. -/
def Pre (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  env.Owned m (regs .x2) (regs .x10) Layouts.ResultE.byteSize

/-- `Ok` with the line through `K(a1)` and `K(a2)` at the point `(a3, a4)`. -/
def Post (regs : Reg → Word) (_m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  Whir.ResultEAt m' (regs .x10) (Model.multilinearEvalRust [Model.eNew (regs .x11), Model.eNew (regs .x12)]
    [Model.ofLimbsW (regs .x13, regs .x14)])

/-- **The contract of the image's `multilinear_eval::<K>`**, function `i` of `p` with `need` bytes of stack. -/
def spec (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  Holds env p i need (Pre env) Post (Whir.SretOut Layouts.ResultE.byteSize)

end Rv64mc.Spec.Multilinear.MultilinearEvalKV
