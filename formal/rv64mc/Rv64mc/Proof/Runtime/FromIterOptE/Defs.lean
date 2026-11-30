/-
  Rv64mc.Proof.Runtime.FromIterOptE.Defs

  A second functional total contract of `Vec<Option<E>>`'s `spec_from_iter_nested` over `Some` (`FnT`):
  `FromIterOptW.FnT`'s, and for an empty source the result's pointer below `NEXT` (the code's dangling pointer).
  `verify_gkr_grand_products` passes that pointer to `sumcheck`, whose `Sumcheck.PreS` asks its equalities live (or
  static) even when there are none, and its point is empty at the first layer.

  ## Main definitions

  * `PostE`, `FnT`
-/

import Rv64mc.Proof.Runtime.FromIterOptW

namespace Rv64mc.Proof.Runtime.FromIterOptE

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime LeanVM.Parameters

/-- The postcondition: `FromIterOptW.PostF`, and for an empty source the result's pointer below `NEXT`. -/
def PostE (env : Env) (xs : List E) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  FromIterOptW.PostF env xs regs m r' m' ∧ (xs = [] → (vecPtr m' (regs .x10)).toNat ≤ (env.next m').toNat)

/-- **The functional total contract of `from_iter` over `Some`, the empty result placed**, for every source. -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ xs, HoldsT env p i need (FromIterOptW.PreF env xs) (PostE env xs) SretVecOut AbortStop

end Rv64mc.Proof.Runtime.FromIterOptE
