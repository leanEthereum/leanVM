/-
  Rv64mc.Proof.Bus.BusBalW.Head.GkrL

  A stronger functional contract of `verify_gkr_grand_products` (index 152) for `verify_bus_balance`'s head
  (`GkrL`): `GkrW.FnT`'s, and on the mirror's `some` the returned point's buffer allocated at the returned memory
  (`Env.Live`, `LivePt`), whatever its length. `GkrW.FnT`'s post gives it only for a nonempty point
  (`FreshVecE`: `cap = 0 ∨ Fresh`); at depth `0` the point is `Vec::new()`, whose dangling pointer is the constant
  `8` (`E`'s alignment), below `NEXT`. The head needs it because `C2InvF`'s `PtV` (and the spec's
  `BusResultAt.point`) asks the point's buffer `Live`. `GkrL` is a hypothesis of `Head.head_okFB`,
  proved from the GKR's template by `Proof.Bus.GkrL.total` (at the image `Table.BusP8P6g2.verifyGkrL`).

  ## Main definitions

  * `LivePt`, `GkrL`

  ## Main results

  * `GkrL.fnT`
-/

import Rv64mc.Proof.Bus.GkrW.Defs

namespace Rv64mc.Proof.Bus.BusBalW.Head

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime

/-- **The returned point's buffer allocated**: on the mirror's `some`, the point's `Vec` at the slot `a0` has its
    `16 * len` bytes below `NEXT`. -/
def LivePt (env : Env) (t : Model.TState) (regs : Reg → Word) (_m : MachineState) (_r' : Reg → Word)
    (m' : MachineState) : Prop :=
  match (Model.verifyGkrRust (regs .x11).toNat).run t with
  | some ((_, point, _), _) => env.Live m' (vecPtr m' (regs .x10)) (Layouts.E.byteSize * point.length)
  | none => True

/-- **`verify_gkr_grand_products`' contract for the head**: `GkrW.FnT`'s and `LivePt`. -/
def GkrL (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t, HoldsT env p i need (GkrW.PreF env t)
    (fun r m r' m' => GkrW.PostF env t r m r' m' ∧ LivePt env t r m r' m') GkrT.Out AbortStop

/-- `GkrL` gives `GkrW.FnT`. -/
theorem GkrL.fnT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : GkrL env p i need) :
    GkrW.FnT env p i need := fun t =>
  Isa.TContract.mono (h t) (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hst, hP, _⟩, hc⟩ => ⟨⟨ha, hf, hst, hP⟩, hc⟩) (fun _ _ _ _ _ _ _ h => h)

end Rv64mc.Proof.Bus.BusBalW.Head

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Head.GkrL.fnT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Head.GkrL.fnT
