/-
  Rv64mc.Proof.Keccak.VerifyLayerW.RunB

  `afterCheck` (`VerifyLayerW/Model`) cut where `verify_layer`'s functional proof cuts it from the first grind on:
  the sample (`afterGrind`), then `afterSample` (the weights `mu`, `kappa`, the product's value and the first
  `sumcheck`), then `afterSc1` (from the second `sumcheck` to the end). Each piece is the model's own text
  (`afterCheck_eq`, `afterSample_eq`, by `rfl`); the run lemmas step the run past one call; `sumcheck`'s point has
  one coordinate per equality (`sumcheck_length`). `MuW`: a vector of `E`s at a frame word, allocated, and its keep
  lemma `muW_keep`.

  ## Main definitions

  * `afterSc1`, `afterSample`, `afterGrind`, `MuW`

  ## Main results

  * `afterCheck_eq`, `afterSample_eq`, `run_gc_none`, `run_gc_some`, `run_sample`, `run_sc1_none`, `run_sc1_some`,
    `sumcheck_length`
  * `muW_keep`
-/

import Rv64mc.Proof.Keccak.VerifyLayerW.Check

namespace Rv64mc.Proof.Keccak.VerifyLayerW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
open Rv64mc.Model

/-- `verify_layer` after the first `sumcheck` (its point and value), `mu` and `kappa` computed. -/
def afterSc1 (claim : KeccakClaim) (mu : List E) (kappa : E) (point : List E) (value : E) : TM KeccakClaim := do
  let (localPt, value) ← TM.sumcheck value 4 (List.replicate 11 none)
  let t ← TM.nextScalars 3
  let eqZ := eqKernelRust (localPt.take 6)
  let eqLane := eqKernelRust (localPt.drop 6)
  TM.whenChecked (do
    let atLocal ← TM.ofOption (atLocalRust claim.weights eqZ eqLane)
    TM.require (atLocal * (kappa * t.getD 0 0 + (kappa + t.getD 1 0) * t.getD 2 0) = value))
  TM.grindCheck (grindingBitsRust (BitVec.ofNat 128 2))
  let beta ← TM.sample
  let weights ← TM.ofOption (linearTransposeRust (nextWeightsRust eqZ eqLane beta))
  Pure.pure ⟨t.getD 0 0 + beta * (t.getD 1 0 + beta * t.getD 2 0), mu, point, weights⟩

/-- `verify_layer` after the first sample `s`. -/
def afterSample (claim : KeccakClaim) (product : List E) (s : E) : TM KeccakClaim := do
  let (point, value) ← TM.sumcheck (polyEvalRust product s) 3 (claim.point.map some)
  afterSc1 claim (instanceWeightsRust s) (sumRust (instanceWeightsRust s)) point value

/-- `verify_layer` after the first grind. -/
def afterGrind (claim : KeccakClaim) (product : List E) : TM KeccakClaim := do
  let s ← TM.sample
  afterSample claim product s

theorem afterCheck_eq (claim : KeccakClaim) (product : List E) :
    afterCheck claim product = (TM.grindCheck (grindingBitsRust (BitVec.ofNat 128 46)) >>= fun _ ↦
      afterGrind claim product) := rfl

theorem afterSample_eq (claim : KeccakClaim) (product : List E) (s : E) :
    afterSample claim product s = (TM.sumcheck (polyEvalRust product s) 3 (claim.point.map some) >>= fun r ↦
      afterSc1 claim (instanceWeightsRust s) (sumRust (instanceWeightsRust s)) r.1 r.2) := rfl

theorem run_gc_none {claim : KeccakClaim} {product : List E} {t : TState}
    (h : (TM.grindCheck (grindingBitsRust (BitVec.ofNat 128 46))).run t = none) :
    (afterCheck claim product).run t = none := by
  rw [afterCheck_eq, StateT.run_bind, h]; rfl

theorem run_gc_some {claim : KeccakClaim} {product : List E} {t t' : TState}
    (h : (TM.grindCheck (grindingBitsRust (BitVec.ofNat 128 46))).run t = some ((), t')) :
    (afterCheck claim product).run t = (afterGrind claim product).run t' := by
  rw [afterCheck_eq, StateT.run_bind, h]; rfl

theorem run_sample {claim : KeccakClaim} {product : List E} {t : TState} :
    (afterGrind claim product).run t =
      (afterSample claim product t.sponge.sample.1).run { t with sponge := t.sponge.sample.2 } := rfl

theorem run_sc1_none {claim : KeccakClaim} {product : List E} {s : E} {t : TState}
    (h : (TM.sumcheck (polyEvalRust product s) 3 (claim.point.map some)).run t = none) :
    (afterSample claim product s).run t = none := by
  rw [afterSample_eq, StateT.run_bind, h]; rfl

theorem run_sc1_some {claim : KeccakClaim} {product : List E} {s : E} {t t' : TState} {point : List E} {value : E}
    (h : (TM.sumcheck (polyEvalRust product s) 3 (claim.point.map some)).run t = some ((point, value), t')) :
    (afterSample claim product s).run t =
      (afterSc1 claim (instanceWeightsRust s) (sumRust (instanceWeightsRust s)) point value).run t' := by
  rw [afterSample_eq, StateT.run_bind, h]; rfl

/-- **`sumcheck`'s point has one coordinate per equality.** -/
theorem sumcheck_length (claim : E) (count : ℕ) (eqs : List (Option E)) :
    Returns (TM.sumcheck claim count eqs) fun r ↦ r.1.length = eqs.length := by
  suffices h : ∀ (eqs : List (Option E)) (acc : List E × E),
      Returns (eqs.foldlM (TM.sumcheckRound count) acc) fun r ↦ r.1.length = acc.1.length + eqs.length by
    simpa [TM.sumcheck] using h eqs ([], claim)
  intro eqs
  induction eqs with
  | nil => intro acc; exact Returns.pure (by simp)
  | cons e es ih =>
    intro acc
    rw [List.foldlM_cons]
    refine Returns.bind (R := fun b ↦ b.1.length = acc.1.length + 1) ?_ fun b hb ↦ ?_
    · unfold TM.sumcheckRound
      exact Returns.bindAll fun _ ↦ Returns.bindAll fun _ ↦ Returns.pure (by simp)
    · refine fun t a t' h ↦ ?_
      have := ih b t a t' h
      simp only [List.length_cons] at this ⊢
      omega

/-- A vector of `E`s holding `xs` at `a`, its buffer allocated. -/
abbrev MuW (env : Env) (M : MachineState) (a : Word) (xs : List E) : Prop :=
  LiveVecAt env Layouts.E.byteSize EListAt M a (xs.map limbs)

/-- **`MuW` kept** by a memory agreeing below `NEXT` and on the header's `24` bytes, `NEXT` not lower. -/
theorem muW_keep {env : Env} {M M' : MachineState} {a : Word} {xs : List E} (h : MuW env M a xs)
    (ha : a.toNat + 24 < 2 ^ 64) (hn : (env.next M).toNat ≤ (env.next M').toNat)
    (hk : ∀ b : Word, b.toNat < (env.next M).toNat ∨ (a.toNat ≤ b.toNat ∧ b.toNat < a.toNat + 24) →
      M'.getMem b = M.getMem b) : MuW env M' a xs :=
  LiveVecAt.keep' ⟨hn, fun b hb => hk b (.inl hb)⟩ h ha (fun b hb => hk b (.inr hb))
    fun ptr hl he => he.keep fun b hb => hk b (.inl (by
      unfold Env.Live at hl; unfold InRange at hb
      simp only [List.length_map, Layouts.E.byteSize] at hl hb; omega))

end Rv64mc.Proof.Keccak.VerifyLayerW

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.muW_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.muW_keep
