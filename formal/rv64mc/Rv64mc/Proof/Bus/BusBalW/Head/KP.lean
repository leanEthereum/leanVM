/-
  Rv64mc.Proof.Bus.BusBalW.Head.KP

  The transcript's proof kept by the mirror's steps the head of `verify_bus_balance` runs (`KP`: every successful run
  ends with the proof it started with), closed under `bind`: `grindCheck`, `sample`, `samples`, `nextScalar`,
  `nextScalars`, `sumcheck`, `require`, `whenChecked`, `ofOption`, the GKR's step and loop, `verifyGkrRust`.

  ## Main definitions

  * `KP`

  ## Main results

  * `KP.bind`, `kp_samples`, `kp_gkrLoop`, `kp_verifyGkr`
-/

import Rv64mc.Proof.Bus.GkrW.Layer
import Rv64mc.Proof.Bus.GkrW.EntryLem
import Rv64mc.Proof.Transcript.SumcheckW.Calls

namespace Rv64mc.Proof.Bus.BusBalW.Head

open Rv64mc.Model LeanVM.Parameters

/-- **Every successful run of `x` keeps the transcript's proof.** -/
def KP {α : Type} (x : TM α) : Prop := ∀ t a t', x.run t = some (a, t') → t'.proof = t.proof

theorem KP.pure {α : Type} (a : α) : KP (Pure.pure a : TM α) := fun t _ t' h => by
  cases h; rfl

theorem KP.bind {α β : Type} {x : TM α} {f : α → TM β} (hx : KP x) (hf : ∀ a, KP (f a)) : KP (x >>= f) := by
  intro t b t' h
  rw [StateT.run_bind] at h
  rcases hr : x.run t with _ | ⟨a, t1⟩
  · rw [hr] at h; cases h
  · rw [hr] at h
    exact (hf a t1 b t' h).trans (hx t a t1 hr)

theorem kp_grindCheck (b : ℕ) : KP (TM.grindCheck b) := fun _ _ _ h => Transcript.SumcheckW.grindCheck_proof h

theorem kp_sample : KP TM.sample := fun _ _ _ h => by cases h; rfl

theorem kp_samples : ∀ n, KP (TM.samples n)
  | 0 => KP.pure _
  | n + 1 => KP.bind kp_sample fun _ => KP.bind (kp_samples n) fun _ => KP.pure _

theorem kp_nextScalar : KP TM.nextScalar := fun _ _ _ h => GkrW.nextScalar_proof h

theorem kp_nextScalars (n : ℕ) : KP (TM.nextScalars n) := fun _ _ _ h => GkrW.nextScalars_proof' h

theorem kp_sumcheck (c : E) (n : ℕ) (eqs : List (Option E)) : KP (TM.sumcheck c n eqs) :=
  fun _ _ _ h => GkrW.sumcheck_proof h

theorem kp_require (c : Prop) [Decidable c] : KP (TM.require c) := fun t _ t' h => by
  simp only [TM.require, StateT.run] at h
  split at h
  · cases h; rfl
  · cases h

theorem kp_whenChecked {body : TM Unit} (h : KP body) : KP (TM.whenChecked body) := by
  unfold TM.whenChecked
  refine KP.bind (fun t _ t' h' => by cases h'; rfl) fun c => ?_
  cases c
  · exact KP.pure _
  · exact h

theorem kp_ofOption {α : Type} (o : Option α) : KP (TM.ofOption o) := by
  cases o
  · intro _ _ _ h; cases h
  · exact KP.pure _

theorem kp_gkrStep (layer : ℕ) (values point : List E) : KP (gkrStepRust layer values point) := by
  unfold gkrStepRust
  exact KP.bind (kp_grindCheck _) fun _ => KP.bind kp_sample fun _ => KP.bind (kp_sumcheck _ _ _) fun _ =>
    KP.bind (kp_nextScalars _) fun _ => KP.bind (kp_nextScalars _) fun _ => KP.bind (kp_nextScalars _) fun _ =>
    KP.bind (kp_whenChecked (kp_require _)) fun _ => KP.bind (kp_grindCheck _) fun _ =>
    KP.bind (kp_samples _) fun _ => KP.bind (kp_ofOption _) fun _ => KP.pure _

theorem kp_gkrLoop (layer : ℕ) : ∀ (values point : List E), KP (gkrLoopRust layer values point) := by
  induction layer using Nat.strong_induction_on with
  | _ layer ih =>
    intro values point
    rw [gkrLoopRust]
    split
    · exact KP.bind (kp_gkrStep _ _ _) fun r => ih _ (by split <;> omega) _ _
    · exact KP.pure _

theorem kp_verifyGkr (depth : ℕ) : KP (verifyGkrRust depth) := by
  unfold verifyGkrRust
  exact KP.bind kp_nextScalar fun _ => KP.bind kp_nextScalar fun _ =>
    KP.bind (kp_gkrLoop _ _ _) fun _ => KP.pure _

end Rv64mc.Proof.Bus.BusBalW.Head

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Head.kp_verifyGkr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Head.kp_verifyGkr
