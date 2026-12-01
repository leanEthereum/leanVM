/-
  Rv64mc.Proof.Whir.StackWeightEvaluateW

  `StackWeight::evaluate` computes `Model.StackWeightRust.evaluate` (`specW`): the windowed partial contract with
  `StackWeightEvaluateT.PreT` and `StackWeight.Pre`, from a functional total contract (`FnT`, `total`):
  `StackWeightEvaluateT`'s steps with functional callees (`EqEvalOwnT`, `EqAboveT`, `RingWeightEvaluateW.FnT`,
  `EMulT`), one variant at a time (`fn_eq`, `fn_ring`, `fn_placed`), the callees' ghosts fixed by the variant.

  ## Main definitions

  * `PreF`, `FnT`, `specW`

  ## Main results

  * `total`, `ofT`
-/

import Rv64mc.Proof.Whir.StackWeightEvaluateW.Eq
import Rv64mc.Proof.Whir.StackWeightEvaluateW.Ring
import Rv64mc.Proof.Whir.StackWeightEvaluateW.Placed

namespace Rv64mc.Proof.Whir.StackWeightEvaluateW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Whir Rv64mc.Spec.Whir.StackWeight
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Gen.Verifier.StackWeight.Evaluate (Link tmpl)

/-- The precondition: `StackWeightEvaluateT.PreT` and `StackWeight.Pre`. -/
def PreF (env : Env) (w : Model.StackWeightRust) (x : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  StackWeightEvaluateT.PreT env regs m ∧ Pre env w x regs m

/-- **`StackWeight::evaluate`'s functional total contract.** -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ w x, HoldsT env p i need (PreF env w x) (Post w x) (Stop := AbortStop)

/-- **`StackWeight::evaluate`'s windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ w x, HoldsW env p i need (PreF env w x) (Post w x) (fun _ _ _ => False)

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  fun w x => (h w x).holds_abort_code

/-- **`StackWeight::evaluate` computes `Model.StackWeightRust.evaluate`**, or ends the run with `a0 = 2`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR needE needA needM needF : Nat} (hnE : needE ≤ need) (hnA : 64 + needA ≤ need)
    (hnR : 64 + needR ≤ need) (hnM : needM ≤ need) (hnF : 64 + needF ≤ need)
    (hrw : RingWeightEvaluateW.FnT env p L.evaluate.idx needR)
    (heq : Multilinear.EqEvalOwnT.specT env p L.eqEval.idx needE)
    (hea : Multilinear.EqAboveT.specT env p L.eqAbove.idx needA)
    (hmul : Field.EMulT.specT env p L.mul.idx needM) (hsf : Aborts env p L.sliceIndexFail.idx needF) :
    FnT env p i need := fun w x =>
  have h : HoldsT env p i need (fun regs m => StackWeightEvaluateT.PreT env regs m ∧ ExtraS env w x regs m)
      (Post w x) (Stop := AbortStop) := by
    cases w with
    | eq pt => exact fn_eq env p i L hp hL hnE (by omega) pt x heq
    | ring w => exact fn_ring env p i L hp hL hnR w x hrw
    | placedRing pl w => exact fn_placed env p i L hp hL hnA hnR hnM hnF pl w x hrw hea hmul hsf
  Isa.TContract.mono h
    (fun _ _ _ _ ⟨⟨h1, h2, h3, h4, hP, h5⟩, hw⟩ => ⟨⟨h1, h2, h3, h4, ⟨hP.1, extraS.mpr hP.2⟩, h5⟩, hw⟩)
    (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Whir.StackWeightEvaluateW

/-- info: 'Rv64mc.Proof.Whir.StackWeightEvaluateW.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.StackWeightEvaluateW.total
