/-
  Rv64mc.Spec.Runtime.ConcatVec

  The values of `<[Vec<E>] as Concat<E>>::concat` (`[a, b].concat()` on two vectors of `E`, the length the image's
  code fixes), as compiled: `sret` in `a0`, the two vectors' headers at `a1` and `a1 + 24`; the result a fresh `Vec`
  (`Spec.Multilinear.FreshVecE`) of the first vector's elements then the second's (`xs ++ ys`, the Rust's `concat`).
  The safety half of the precondition (each header a vector's, its buffer allocated before the call or empty) is
  `ConcatVecET.PreT`'s.

  ## Main definitions

  * `Holds`, `Pre`, `Post`
-/

import Rv64mc.Spec.Multilinear.Basic

namespace Rv64mc.Spec.Runtime.ConcatVec

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters

/-- The vector whose header is at `a` holds `xs`: its length and its buffer's elements. -/
def Holds (m : MachineState) (a : Word) (xs : List E) : Prop :=
  EListAt m (vecPtr m a) (xs.map Model.limbs) ∧ (vecLen m a).toNat = xs.length

/-- The first vector holds `xs`, the second `ys`. -/
def Pre (xs ys : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  Holds m (regs .x11) xs ∧ Holds m (regs .x11 + 24#64) ys

/-- A fresh `Vec` of `xs ++ ys`. -/
def Post (env : Env) (xs ys : List E) (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word)
    (m' : MachineState) : Prop :=
  Spec.Multilinear.FreshVecE env m m' (regs .x10) (xs ++ ys)

end Rv64mc.Spec.Runtime.ConcatVec
