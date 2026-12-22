module

public import ProverAsm.Model.RingSwitch.Target

/-!
# The ring switch's prover, as the Rust runs it

The ring switch's part of `open_batch_mixed_whir_stacked` (`crates/prover/pcs/src/stack_open.rs`)
with `crates/prover/pcs/src/ring_switch.rs`: `prove_prepare` keeps the slices the Keccak reduction
bound and the point (`provePrepare`), `sample_map_challenges` draws the sixteen challenges, and
`build_coordinate_weights` tabulates the map; after the opening's batching challenge `λ`,
`prove_finish_deferred` gives the target `λ·Σ_w Φ(b_w)·t_w` and the map's weights scaled by `λ`.

`ringSwitchProve` is that run up to the batching challenge, its result read as the specification's
`RingOut` (the target, the point and the challenges `f`, `g`); `ringSwitchProve_eq` proves it
`ringFast` for 64 slices. `proveFinishDeferred_claim` and `proveFinishDeferred_apply` give the
deferred output in the specification's terms: `λ` times the target, and `λ·Φ` as the weight.

Not modeled: `prove_prepare`'s other arm, which folds the slices out of the witness
(`fold_1b_rows`); the prover always passes the Keccak reduction's slices
(`keccak_gkr/src/open.rs`).
-/

@[expose] public section

namespace ProverAsm.Model.RingSwitch

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover

/-- `RingSwitchProveState`: the 64 slices `s_hat_v` and the claim's point. -/
structure RingSwitchProveState where
  sHatV : Array E
  point : List E

/-- `prove_prepare(packed_witness, suffix_point, Some(s_hat_v))`: the slices and the point, kept. -/
def provePrepare (suffixPoint sHatV : List E) : RingSwitchProveState := ⟨sHatV.toArray, suffixPoint⟩

/-- `sample_map_challenges`: sixteen challenges, in order. -/
def sampleMapChallenges : Script (List E) := Script.sampleN mapChallenges

/-- `DeferredRingSwitchOutput`: the batched target and the weight, `RingWeight { weights, point }`. -/
structure DeferredRingSwitchOutput where
  batchedSumcheckClaim : E
  weights : Array E
  point : List E

/-- `prove_finish_deferred(state, coordinate_weights, λ)`: `λ` times the target, and the weights
scaled by `λ`. -/
def proveFinishDeferred (state : RingSwitchProveState) (coordinateWeights : Array E) (lam : E) :
    DeferredRingSwitchOutput :=
  ⟨lam * sumcheckClaim state.sHatV coordinateWeights, coordinateWeights.map (lam * ·), state.point⟩

/-- **The ring switch's prover**, up to the batching challenge: prepare the claim, draw the map's
challenges and build its weights; the target that `prove_finish_deferred` computes from them, the
point, and the challenges split at `MAP_CHALLENGES / 2`. -/
def ringSwitchProve (point slices : List E) : Script RingOut := do
  let state := provePrepare point slices
  let challenges ← sampleMapChallenges
  let coordinateWeights := buildCoordinateWeights challenges
  return ⟨sumcheckClaim state.sHatV coordinateWeights, state.point,
    challenges.take (mapChallenges / 2), challenges.drop (mapChallenges / 2)⟩

/-! ## Scripts -/

theorem Script.bind_assoc {α β γ : Type} (s : Script α) (f : α → Script β) (k : β → Script γ) :
    (s.bind f).bind k = s.bind fun a ↦ (f a).bind k := by
  induction s with
  | ret a => rfl
  | send x s ih => exact congrArg (Script.send x) ih
  | sample s ih => exact congrArg Script.sample (funext ih)
  | grind s ih => exact congrArg Script.grind ih
  | commit w s ih => exact congrArg (Script.commit w) ih
  | query s ih => exact congrArg Script.query (funext ih)

/-- Two continuations of `n` samples that agree on every list of `n` challenges. -/
theorem sampleN_bind_congr {β : Type} :
    ∀ (n : Nat) (k₁ k₂ : List E → Script β), (∀ xs, xs.length = n → k₁ xs = k₂ xs) →
      (Script.sampleN n).bind k₁ = (Script.sampleN n).bind k₂
  | 0, _, _, h => h [] rfl
  | n + 1, k₁, k₂, h => by
    show Script.sample (fun x ↦ ((Script.sampleN n).bind fun xs ↦ Script.ret (x :: xs)).bind k₁) =
      Script.sample (fun x ↦ ((Script.sampleN n).bind fun xs ↦ Script.ret (x :: xs)).bind k₂)
    refine congrArg Script.sample (funext fun x ↦ ?_)
    rw [Script.bind_assoc, Script.bind_assoc]
    exact sampleN_bind_congr n _ _ fun xs hxs ↦ h (x :: xs) (by rw [List.length_cons, hxs])

/-! ## The equivalence -/

/-- **The ring switch's prover is the specification's `ringFast`**, for the 64 slices. -/
theorem ringSwitchProve_eq (point slices : List E) (hs : slices.length = 64) :
    ringSwitchProve point slices = ringFast point slices := by
  refine sampleN_bind_congr _ _ _ fun challenges hc ↦ ?_
  have h := sumcheckClaim_eq slices.toArray challenges (by rw [List.size_toArray, hs])
    (by rw [hc]; rfl)
  rw [List.toList_toArray] at h
  show Script.ret _ = Script.ret _
  rw [provePrepare, h]
  rfl

/-- `prove_finish_deferred`'s target is `λ` times the specification's. -/
theorem proveFinishDeferred_claim (point slices challenges : List E) (lam : E)
    (hs : slices.length = 64) (hc : challenges.length = 16) :
    (proveFinishDeferred (provePrepare point slices) (buildCoordinateWeights challenges)
        lam).batchedSumcheckClaim =
      lam * ringTarget slices (challenges.take ringMapWidth) (challenges.drop ringMapWidth) := by
  have h := sumcheckClaim_eq slices.toArray challenges (by rw [List.size_toArray, hs]) hc
  rw [List.toList_toArray] at h
  exact congrArg (lam * ·) h

/-- `prove_finish_deferred`'s weight is `λ·Φ`. -/
theorem proveFinishDeferred_apply (state : RingSwitchProveState) (challenges : List E) (lam v : E) :
    RingWeight.apply (proveFinishDeferred state (buildCoordinateWeights challenges) lam).weights v =
      lam * ringPhi (challenges.take ringMapWidth) (challenges.drop ringMapWidth) v :=
  RingWeight.apply_scaled lam challenges v

end ProverAsm.Model.RingSwitch

end
