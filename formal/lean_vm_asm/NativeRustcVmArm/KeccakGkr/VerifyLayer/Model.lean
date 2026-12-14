module

public import NativeVm.Model.KeccakGkr

/-!
# `verifyKeccakLayer` step by step

The product's read, the check against its projection and ι, the cubic challenge point, the
equality-mode and plain sumchecks, the three values, and the factorized local check and reduction.
-/

namespace NativeRustcVmArm.KeccakGkr.VerifyLayer

open NativeVm.Model LeanVM.Parameters LeanVM.Protocol.Verifier

@[expose] public section

/-- A squeeze of the transcript's sponge: the challenge and the next state. -/
def sqS (s : TState) : EW × TState := (s.sponge.squeeze.1, { s with sponge := s.sponge.squeeze.2 })

/-- The sampled challenge lifted to a generator of the cubic extension. -/
def layerS (s : TState) : EW := keccakLayerPoint (sqS s).1

/-- The local point's slice equality weights. -/
def sliceEq (p : Array EW) : Array EW := eqKernel (p.extract 0 6)

/-- The local point's lane equality weights. -/
def laneEq (p : Array EW) : Array EW := eqKernel (p.extract 6 p.size)

/-- The instance weights' part `mask` selects at bit `i`. -/
def maskedOf (mu : Array EW) (i : Nat) : EW :=
  sumE ((mu.zip rmfeProjectW).filterMap fun (m, mask) ↦ if testBitW mask i then some m else none)

/-- The product's projection. -/
def projectedOf (mu product : Array EW) : EW :=
  sumE ((Array.range productBits).map fun i ↦ maskedOf mu i * product.getD i 0)

/-- The bit weights the round constant `k` selects. -/
def bitsOf (weights : Array EW) (k : UInt64) : EW :=
  sumE ((Array.range 64).filterMap fun z ↦ if testBitW k z then some (weights.getD z 0) else none)

/-- ι's part of the claim. -/
def iotaOf (logSteps step : Nat) (c : KeccakClaimW) : EW :=
  let segments := eqKernel (c.point.extract (logSteps - 4) c.point.size)
  sumE ((Array.range keccakSegments).map fun segment ↦
    segments.getD segment 0 *
      bitsOf c.weights (keccakRCW.getD (keccakDepth * (segment + 1) - step - 1) 0))

/-- The first check. -/
def checkA (logSteps step : Nat) (c : KeccakClaimW) (product : Array EW) : Bool :=
  projectedOf c.mu product + iotaOf logSteps step c * sumE c.mu == c.value

/-- The second check: `t` the three values, `kappa` the instance weights' sum. -/
def checkB (c : KeccakClaimW) (kappa : EW) (localPoint t : Array EW) (value : EW) : Bool :=
  keccakLocalDot (laneEq localPoint) (sliceEq localPoint) c.weights *
    (kappa * t.getD 0 0 + (kappa + t.getD 1 0) * t.getD 2 0) == value

/-- The layer's weights before the transpose. -/
def layerWeights (localPoint : Array EW) (beta : EW) : Array EW :=
  keccakChiWeights (laneEq localPoint) (sliceEq localPoint) beta

/-- The new claim. -/
def newClaim (s : EW) (point localPoint t : Array EW) (beta : EW) : KeccakClaimW :=
  ⟨t.getD 0 0 + beta * (t.getD 1 0 + beta * t.getD 2 0), keccakInstanceWeights s, point,
    keccakLinearTranspose (layerWeights localPoint beta)⟩

theorem sampleChallenge_run (s : TState) : sampleChallenge.run s = some (sqS s) := rfl

private theorem require_run_bind {α : Type} (b : Bool) (s : TState) (f : Unit × TState → Option α) :
    ((require b).run s).bind f = if b then f ((), s) else none := by cases b <;> rfl

/-- **The layer, step by step.** -/
theorem run_eq (logSteps step : Nat) (c : KeccakClaimW) (s : TState) :
    (verifyKeccakLayer logSteps step c).run s =
      ((readScalars productBits).run s).bind fun p ↦
        if checkA logSteps step c p.1 then
          ((sumcheck (polyEval p.1 (layerS p.2)) 3 (c.point.map some)).run (sqS p.2).2).bind fun r ↦
            ((sumcheckPlain r.1.2 4 keccakLocalBits).run r.2).bind fun u ↦
              ((readScalars 3).run u.2).bind fun v ↦
                if checkB c (sumE (keccakInstanceWeights (layerS p.2))) u.1.1 v.1 u.1.2 then
                  some (newClaim (layerS p.2) r.1.1 u.1.1 v.1 (sqS v.2).1, (sqS v.2).2)
                else none
        else none := by
  simp only [NativeVm.Model.verifyKeccakLayer, StateT.run_bind, sampleChallenge_run, Option.bind_eq_bind,
    require_run_bind, Option.bind_some, StateT.run_pure]
  rfl

end

end NativeRustcVmArm.KeccakGkr.VerifyLayer
