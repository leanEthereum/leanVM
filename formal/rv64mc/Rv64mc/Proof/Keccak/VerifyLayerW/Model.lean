/-
  Rv64mc.Proof.Keccak.VerifyLayerW.Model

  `Model.verifyLayerRust` cut where `verify_layer`'s functional proof cuts it (`Proof/Keccak/VerifyLayerW`): the
  product polynomial's `next_scalars(47)`, then `afterProduct` (the checked product sum `checkProd` when the
  transcript is checked, then `afterCheck`); each piece is the model's own text (`verifyLayerRust_eq`, by `rfl`).
  `Rest` is the invariant every part carries: the transcript at `tk`, and the whole run at `t` equal to the run of
  what is left (`k`) at `tk`.

  ## Main definitions

  * `checkProd`, `afterCheck`, `afterProduct`, `Rest`

  ## Main results

  * `verifyLayerRust_eq`, `run_none`, `run_some`, `afterProduct_checked`, `afterProduct_unchecked`
-/

import Rv64mc.Spec.Keccak.VerifyLayer

namespace Rv64mc.Proof.Keccak.VerifyLayerW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
open Rv64mc.Model

/-- Step 1's check: the projected sum plus `iota` times `sum(mu)` is the claim's value. -/
def checkProd (shape : KeccakShape) (step : ℕ) (claim : KeccakClaim) (product : List E) : TM Unit :=
  TM.require (projectedRust claim.mu product + iotaRust shape step claim * sumRust claim.mu = claim.value)

/-- `verify_layer` after the check: the grind to the next claim. -/
def afterCheck (claim : KeccakClaim) (product : List E) : TM KeccakClaim := do
  TM.grindCheck (grindingBitsRust (BitVec.ofNat 128 46))
  let s ← TM.sample
  let mu := instanceWeightsRust s
  let kappa := sumRust mu
  let value := polyEvalRust product s
  let (point, value) ← TM.sumcheck value 3 (claim.point.map some)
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

/-- `verify_layer` after the product polynomial. -/
def afterProduct (shape : KeccakShape) (step : ℕ) (claim : KeccakClaim) (product : List E) : TM KeccakClaim := do
  TM.whenChecked (checkProd shape step claim product)
  afterCheck claim product

theorem verifyLayerRust_eq (shape : KeccakShape) (step : ℕ) (claim : KeccakClaim) :
    verifyLayerRust shape step claim = TM.nextScalars 47 >>= afterProduct shape step claim := rfl

/-- **What is left to run**: the transcript at `a` is `tk`, and the whole run from `t` is `k`'s from `tk`. -/
def Rest (env : Env) (m : MachineState) (a : Word) (t : TState) (shape : KeccakShape) (step : ℕ)
    (claim : KeccakClaim) (k : TM KeccakClaim) (tk : TState) : Prop :=
  (verifyLayerRust shape step claim).run t = k.run tk ∧ TranscriptAt env m a tk

theorem run_none {shape : KeccakShape} {step : ℕ} {claim : KeccakClaim} {t : TState}
    (h : (TM.nextScalars 47).run t = none) : (verifyLayerRust shape step claim).run t = none := by
  rw [verifyLayerRust_eq, StateT.run_bind, h]; rfl

theorem run_some {shape : KeccakShape} {step : ℕ} {claim : KeccakClaim} {t t1 : TState} {pr : List E}
    (h : (TM.nextScalars 47).run t = some (pr, t1)) :
    (verifyLayerRust shape step claim).run t = (afterProduct shape step claim pr).run t1 := by
  rw [verifyLayerRust_eq, StateT.run_bind, h]; rfl

theorem afterProduct_unchecked {shape : KeccakShape} {step : ℕ} {claim : KeccakClaim} {pr : List E} {t : TState}
    (h : t.checked = false) :
    (afterProduct shape step claim pr).run t = (afterCheck claim pr).run t := by
  simp only [afterProduct, TM.whenChecked, StateT.run_bind]
  rw [show StateT.run TM.checked t = some (t.checked, t) from rfl]
  simp [h]

theorem afterProduct_checked {shape : KeccakShape} {step : ℕ} {claim : KeccakClaim} {pr : List E} {t : TState}
    (h : t.checked = true) :
    (afterProduct shape step claim pr).run t =
      ((checkProd shape step claim pr).run t).bind fun u ↦ (afterCheck claim pr).run u.2 := by
  simp only [afterProduct, TM.whenChecked, StateT.run_bind]
  rw [show StateT.run TM.checked t = some (t.checked, t) from rfl]
  simp [h]

end Rv64mc.Proof.Keccak.VerifyLayerW
