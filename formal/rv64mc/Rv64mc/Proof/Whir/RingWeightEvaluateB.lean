/-
  Rv64mc.Proof.Whir.RingWeightEvaluateB

  `RingWeight::evaluate(&self, r_prime)` never aborts where the weight's point and `r_prime` have one length and the
  heap at entry holds the point's copy (`specB`): `RingWeightEvaluateT`'s contract with no stopping set under `PreB`,
  over `ring_weight`'s no-abort contract (`RingWeightB`, its budget `rweBudget`). The weight's header and `r_prime`,
  unless empty, lie below `NEXT` or on the stack (`Placed`), for `HoldsT.within`; the coefficients' buffer is live.

  ## Main definitions

  * `rweBudget`, `PreB`, `specB`

  ## Main results

  * `total_raw`, `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Whir.RingWeightEvaluateT
import Rv64mc.Proof.Whir.RingWeightB

namespace Rv64mc.Proof.Whir.RingWeightEvaluateB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Whir.RingWeightEvaluateT
open Rv64mc.Gen.Verifier.RingSwitch.RingWeight.Evaluate (Link tmpl)

/-- `RingWeight::evaluate`'s heap: `ring_weight`'s, the point's copy (the point's length at `self + 16`). -/
def rweBudget (regs : Reg → Word) (m : MachineState) : Nat := 16 * (m.getMem (regs .x10 + 16#64)).toNat + 7

/-- The precondition with no abort: `PreT`, the point as long as `r_prime`, `Fits`, `r_prime` unless empty and the
    weight's header `Placed`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ m.getMem (regs .x10 + 16#64) = regs .x12 ∧ Fits env rweBudget regs m ∧
    ((regs .x12).toNat = 0 ∨ Placed env m (regs .x11) (16 * (regs .x12).toNat)) ∧ Placed env m (regs .x10) 48

/-- **`RingWeight::evaluate` with no abort.** -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (fun _ _ _ _ => True)

/-- `ring_weight`'s facts beyond `PreR`, at `self`'s fields: the point as long as `r_prime`, `Fits`, `r_prime` and the
    coefficients `Placed`, kept opaque to the stepping. -/
@[irreducible] def Extra (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  m.getMem (regs .x10 + 16#64) = regs .x12 ∧ Fits env rweBudget regs m ∧
    ((regs .x12).toNat = 0 ∨ Placed env m (regs .x11) (16 * (regs .x12).toNat)) ∧
    ((m.getMem (regs .x10 + 40#64)).toNat = 0 ∨
      Placed env m (m.getMem (regs .x10 + 32#64)) (16 * (m.getMem (regs .x10 + 40#64)).toNat))

set_option rv_sym.heap true in
/-- The steps, over `PreR` and `Extra`. -/
theorem total_raw (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needR : Nat} (hnR : needR ≤ need) (hrw : RingWeightB.specB env p L.ringWeight.idx needR) :
    HoldsT env p i need (fun regs m => PreR env regs m ∧ Extra env regs m) (fun _ _ _ _ => True) := by
  rv_autoT hp with [hL] using [hrw]
  all_goals
    have hX : Extra env regs m := hpre_11
    unfold Extra at hX
    obtain ⟨hl, hf, hpr, hpc⟩ := hX
  · exact hl
  · unfold Fits rweBudget at hf
    unfold RingWeightB.rwBudget
    simp only [Tactic.rf]
    exact hf
  · exact hpr
  · exact hpc

/-- **`RingWeight::evaluate` never aborts**: `total_raw`, `Extra` from `PreB` (the coefficients' buffer live). -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needR : Nat} (hnR : needR ≤ need) (hrw : RingWeightB.specB env p L.ringWeight.idx needR) :
    specB env p i need :=
  Isa.TContract.mono (total_raw env p i L hp hL hnR hrw)
    (fun _ _ _ _ ⟨⟨h1, h2, h3, h4, ⟨hP, hl, hf, hpr, _⟩, h5⟩, hw⟩ => ⟨⟨h1, h2, h3, h4, ⟨preR_of_preT h4 hP, by
      unfold Extra
      refine ⟨hl, hf, hpr, ?_⟩
      have hs := slice_of_vecT hP.2.1 h4
      rw [BitVec.add_assoc, BitVec.add_assoc] at hs
      exact hs.imp id fun h => .inl (by unfold Env.Live at h; exact h.1)⟩, h5⟩, hw⟩)
    (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h

variable {env : Env}

/-- `PreB` at the heap end `hE = NEXT + rweBudget`: the weight's header `Placed`, so its two vectors lower;
    `r_prime` `Placed`. -/
theorem preB_lower {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m) (hle : (env.next m).toNat + rweBudget regs m = hE.toNat) :
    PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨-, hs, -, hn, ⟨⟨hv0, hv24, hr⟩, hl, hf, hpr, hph⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  have hw := hv0.1.lt
  have e24 : (regs .x10 + 24#64).toNat = (regs .x10).toNat + 24 := toNat_add_ofNat (by
    have := hv24.1.lt; unfold InWin at *; omega)
  refine ⟨⟨Runtime.WinB.VecT.lower hv0 ?_ hn hge, Runtime.WinB.VecT.lower hv24 ?_ hn hge, ?_⟩, hl, ?_, hpr, hph⟩
  · unfold Placed at hph ⊢; simp only [Layouts.Vec.byteSize]; omega
  · unfold Placed at hph ⊢; simp only [Layouts.Vec.byteSize]; rw [e24]; omega
  · rcases hr with h0 | ⟨hw', ha⟩
    · exact .inl h0
    rcases hpr with h0 | hp'
    · exact .inl h0
    · exact .inr ⟨Runtime.WinB.InWin.lower hw' hp' hn hge, ha⟩
  · unfold Fits
    rw [Env.lowerHeap_heapEnd hhE]
    exact Nat.le_of_eq hle

/-- **`RingWeight::evaluate`'s heap use**: `NEXT` at most `rweBudget` higher (`HoldsT.within`). -/
theorem within {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specB env p i need)
    (hl : ∀ hE, specB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + rweBudget regs m) :=
  HoldsT.within (Pre := PreB) (B := rweBudget) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Whir.RingWeightEvaluateB

/-- info: 'Rv64mc.Proof.Whir.RingWeightEvaluateB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.RingWeightEvaluateB.total
