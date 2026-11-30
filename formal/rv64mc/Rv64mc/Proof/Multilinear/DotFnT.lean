/-
  Rv64mc.Proof.Multilinear.DotFnT

  `dot`'s functional total contract without ghosts (`dotFn`), beside `DotSafeT.dotSafe`: from `DotSafeT.PreS` (one
  length, slices owned, no elements stated), its result's limbs in `a0`, `a1` are the dot product of the elements the
  slices' bytes hold at the call (`val`). A caller that builds a slice in its own frame then reads its elements from
  its own stores, with no list to instantiate at the call (`verify_bus_balance::{closure#2}`).

  ## Main definitions

  * `val`, `PostS`

  ## Main results

  * `dotFn`
-/

import Rv64mc.Proof.Multilinear.DotSafeT

namespace Rv64mc.Proof.Multilinear.DotFnT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Proof.Multilinear
open Rv64mc.Proof.Multilinear.DotSafeT

/-- The dot product of the `n` elements at `a` and the `n` elements at `b`. -/
def val (m : MachineState) (a n b : Word) : E :=
  LeanVM.Protocol.Verifier.dot (elemsAt m a n.toNat) (elemsAt m b n.toNat)

/-- The result's limbs are `val`'s at the arguments `a0`, `a1`, `a2`. -/
def PostS (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (_m' : MachineState) : Prop :=
  r' .x10 = (Model.limbs (val m (regs .x10) (regs .x11) (regs .x12))).1 ∧
    r' .x11 = (Model.limbs (val m (regs .x10) (regs .x11) (regs .x12))).2

/-- **`dot`'s functional contract without ghosts**: from `PreS` its result is `val`, writing nothing outside its
    stack, or the run ends with `a0 = 2`. -/
theorem dotFn {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : DotOwnT.specT env p i need) :
    HoldsT env p i need (PreS env) PostS (Stop := AbortStop) :=
  fun Q ret top rest regs m ⟨⟨he, hs, hst, hn, hP, hal⟩, hW⟩ hstop hk =>
    h _ _ Q ret top rest regs m ⟨⟨he, hs, hst, hn, preT_of_preS hP, hal⟩, hW⟩ hstop
      fun r' m' ⟨⟨ha', hf, hs', hv⟩, hc⟩ => hk r' m' ⟨⟨ha', hf, hs',
        hv _ (Model.dotRust_eq (by rw [elemsAt_length, elemsAt_length]))⟩, hc⟩

end Rv64mc.Proof.Multilinear.DotFnT

/-- info: 'Rv64mc.Proof.Multilinear.DotFnT.dotFn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Multilinear.DotFnT.dotFn
