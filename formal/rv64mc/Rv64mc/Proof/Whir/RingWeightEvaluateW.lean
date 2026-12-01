/-
  Rv64mc.Proof.Whir.RingWeightEvaluateW

  `RingWeight::evaluate` computes `Model.RingWeightRust.evaluate` (`specW`): the windowed partial contract with
  `RingWeightEvaluateT.PreT` and `RingWeight.EvaluatePre`, from a functional total contract (`FnT`, `total`):
  `RingWeightEvaluateT`'s steps, the tail call through `ring_weight`'s functional total contract (`RingWeightW.FnT`),
  whose precondition the weight's vectors give (`slice_of_vecT` for the point's alignment).

  ## Main definitions

  * `PreF`, `FnT`, `specW`

  ## Main results

  * `total_raw`, `total`, `ofT`
-/

import Rv64mc.Proof.Whir.RingWeightW
import Rv64mc.Proof.Whir.RingWeightEvaluateT
import Rv64mc.Proof.Whir.Mem

namespace Rv64mc.Proof.Whir.RingWeightEvaluateW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime LeanVM.Parameters Rv64mc.Spec.Whir.RingWeight
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Whir.RingWeightEvaluateT (PreR preR_of_preT slice_of_vecT)
open Rv64mc.Gen.Verifier.RingSwitch.RingWeight.Evaluate (Link tmpl)

/-- The precondition: `RingWeightEvaluateT.PreT` and `RingWeight.EvaluatePre`. -/
def PreF (env : Env) (w : Model.RingWeightRust) (rp : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  RingWeightEvaluateT.PreT env regs m ∧ EvaluatePre env w rp regs m

/-- **`RingWeight::evaluate`'s functional total contract.** -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ w rp, HoldsT env p i need (PreF env w rp) (EvaluatePost w rp) (Stop := AbortStop)

/-- **`RingWeight::evaluate`'s windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ w rp, HoldsW env p i need (PreF env w rp) (EvaluatePost w rp) (fun _ _ _ => False)

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  fun w rp => (h w rp).holds_abort_code

/-- The value facts, sealed for the executor: `EvaluatePre`, the point's buffer aligned unless empty. -/
@[irreducible] def ExtraS (env : Env) (w : Model.RingWeightRust) (rp : List E) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  EvaluatePre env w rp regs m ∧ ((m.getMem (regs .x10 + 16#64)).toNat = 0 ∨ (m.getMem (regs .x10 + 8#64)).toNat % 8 = 0)

theorem extraS {env : Env} {w : Model.RingWeightRust} {rp : List E} {regs : Reg → Word} {m : MachineState} :
    ExtraS env w rp regs m ↔ EvaluatePre env w rp regs m ∧
      ((m.getMem (regs .x10 + 16#64)).toNat = 0 ∨ (m.getMem (regs .x10 + 8#64)).toNat % 8 = 0) := by
  unfold ExtraS; rfl

set_option rv_sym.heap true in
/-- The steps, over `PreR` and `ExtraS`. -/
theorem total_raw (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needR : Nat} (hnR : needR ≤ need) (hrw : RingWeightW.FnT env p L.ringWeight.idx needR)
    (w : Model.RingWeightRust) (rp : List E) :
    HoldsT env p i need (fun regs m => PreR env regs m ∧ ExtraS env w rp regs m) (EvaluatePost w rp)
      (Stop := AbortStop) := by
  have hrw' := hrw w.point rp w.coefficients
  rv_autoT hp with [hL] using [hrw']
  all_goals obtain ⟨⟨⟨⟨pp, pc, hvp, hlp⟩, ⟨cp, cc, hvc, hlc⟩⟩, ⟨hx12, hrpE⟩, hrpL⟩, hal⟩ := extraS.mp hpre_11
  all_goals have hp' := vec_fields hvp
  all_goals have hc' := vec_fields hvc
  all_goals simp only [Layouts.RingWeight.point, Layouts.RingWeight.coefficients, Layouts.Vec.ptr, Layouts.Vec.len,
    Layouts.Vec.cap, Nat.reduceAdd] at hp' hc'
  · exact hp'.2.1
  · rw [hp'.1]; exact hvp.elems
  · rw [hp'.1]; exact hlp
  · exact hx12
  · exact hrpE
  · exact hrpL
  · exact hc'.2.1
  · rw [hc'.1]; exact hvc.elems
  · rw [hc'.1]; exact hlc
  · exact hal
  · exact hret1_16

/-- **`RingWeight::evaluate` computes `Model.RingWeightRust.evaluate`**, or ends the run with `a0 = 2`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needR : Nat} (hnR : needR ≤ need) (hrw : RingWeightW.FnT env p L.ringWeight.idx needR) :
    FnT env p i need := fun w rp =>
  Isa.TContract.mono (total_raw env p i L hp hL hnR hrw w rp)
    (fun _ _ _ _ ⟨⟨h1, h2, h3, h4, hP, h5⟩, hw⟩ => ⟨⟨h1, h2, h3, h4,
      ⟨preR_of_preT h4 hP.1, extraS.mpr ⟨hP.2, (slice_of_vecT hP.1.1 h4).imp id fun h => h.2.2⟩⟩, h5⟩, hw⟩)
    (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Whir.RingWeightEvaluateW

/-- info: 'Rv64mc.Proof.Whir.RingWeightEvaluateW.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.RingWeightEvaluateW.total
