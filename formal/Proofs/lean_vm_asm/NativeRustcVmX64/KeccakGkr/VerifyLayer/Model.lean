module

public import NativeVm.Model.KeccakGkr

/-! Model cuts for `verify_layer`: project and check the product, sample a cubic point,
run the two sumchecks, check the last equality with factored lane/slice weights, then sample
`β` and transpose the factored weights. Neither check consumes a grind. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyLayer

open NativeVm.Model LeanVM.Parameters LeanVM.Protocol.Verifier

@[expose] public section

/-- A squeeze of the transcript's sponge: the challenge and the next state. -/
def sqS (s : TState) : EW × TState := (s.sponge.squeeze.1, { s with sponge := s.sponge.squeeze.2 })

/-- The instance weights selected by bit `i` of the projection masks. -/
def maskedOf (mu : Array EW) (i : Nat) : EW :=
  sumE ((mu.zip rmfeProjectW).filterMap fun (m, mask) ↦ if testBitW mask i then some m else none)

/-- The product's projection. -/
def projectedOf (mu product : Array EW) : EW :=
  sumE ((Array.range productBits).map fun i ↦ maskedOf mu i * product.getD i 0)

/-- The bit weights the round constant `k` selects. -/
def bitsOf (weights : Array EW) (k : UInt64) : EW :=
  sumE ((Array.range 64).filterMap fun z ↦ if testBitW k z then some (weights.getD z 0) else none)

/-- The ι contribution to the claim. -/
def iotaOf (logSteps step : Nat) (c : KeccakClaimW) : EW :=
  let segments := eqKernel (c.point.extract (logSteps - 4) c.point.size)
  sumE ((Array.range keccakSegments).map fun segment ↦
    segments.getD segment 0 *
      bitsOf c.weights (keccakRCW.getD (keccakDepth * (segment + 1) - step - 1) 0))

/-- The projected product and ι must give the running claim. -/
def checkA (logSteps step : Nat) (c : KeccakClaimW) (product : Array EW) : Bool :=
  projectedOf c.mu product + iotaOf logSteps step c * sumE c.mu == c.value

/-- Low six coordinates select the bit within a lane. -/
def sliceEq (localPoint : Array EW) : Array EW := eqKernel (localPoint.extract 0 6)

/-- The remaining five coordinates select the lane. -/
def laneEq (localPoint : Array EW) : Array EW := eqKernel (localPoint.extract 6 localPoint.size)

/-- The last equality uses one dot product per lane and one lane factor per dot product. -/
def checkB (c : KeccakClaimW) (kappa : EW) (localPoint t : Array EW) (value : EW) : Bool :=
  keccakLocalDot (laneEq localPoint) (sliceEq localPoint) c.weights *
      (kappa * t.getD 0 0 + (kappa + t.getD 1 0) * t.getD 2 0) == value

/-- The weights written before the transpose are the batched lanes times the slice factors. -/
def layerWeights (localPoint : Array EW) (beta : EW) : Array EW :=
  keccakChiWeights (laneEq localPoint) (sliceEq localPoint) beta

/-- The next claim, after the two checks and the sample of `β`. -/
def newClaim (ch : EW) (point localPoint t : Array EW) (beta : EW) : KeccakClaimW :=
  ⟨t.getD 0 0 + beta * (t.getD 1 0 + beta * t.getD 2 0), keccakInstanceWeights ch, point,
    keccakLinearTranspose (layerWeights localPoint beta)⟩

theorem sampleChallenge_run (s : TState) : sampleChallenge.run s = some (sqS s) := rfl

/-- After the last equality, sample `β` and build the next claim. -/
def rest6 (ch : EW) (pt lp t : Array EW) (s : TState) : Option (KeccakClaimW × TState) :=
  some (newClaim ch pt lp t (sqS s).1, (sqS s).2)

/-- After the plain sumcheck, read the three values and check the equality. -/
def rest5 (c : KeccakClaimW) (ch : EW) (pt lp : Array EW) (val : EW) (s : TState) :
    Option (KeccakClaimW × TState) :=
  ((readScalars 3).run s).bind fun v ↦
    if checkB c (sumE (keccakInstanceWeights ch)) lp v.1 val then rest6 ch pt lp v.1 v.2 else none

/-- The plain sumcheck follows the equality-mode one. -/
def rest4 (c : KeccakClaimW) (ch : EW) (pt : Array EW) (val : EW) (s : TState) :
    Option (KeccakClaimW × TState) :=
  ((sumcheckPlain val 4 keccakLocalBits).run s).bind fun u ↦ rest5 c ch pt u.1.1 u.1.2 u.2

/-- After sampling and converting the cubic point, run the equality-mode sumcheck. -/
def rest3 (c : KeccakClaimW) (p : Array EW) (ch : EW) (s : TState) :
    Option (KeccakClaimW × TState) :=
  ((sumcheck (polyEval p ch) 3 (c.point.map some)).run s).bind fun r ↦ rest4 c ch r.1.1 r.1.2 r.2

/-- Sample the cubic point from the state immediately after the first check. -/
def rest2 (c : KeccakClaimW) (p : Array EW) (s : TState) : Option (KeccakClaimW × TState) :=
  rest3 c p (keccakLayerPoint (sqS s).1) (sqS s).2

/-- Check the product's projection against the old claim. -/
def rest1 (logSteps step : Nat) (c : KeccakClaimW) (p : Array EW) (s : TState) :
    Option (KeccakClaimW × TState) :=
  if checkA logSteps step c p then rest2 c p s else none

private theorem require_run_bind {α : Type} (b : Bool) (s : TState)
    (f : Unit × TState → Option α) :
    ((require b).run s).bind f = if b then f ((), s) else none := by
  cases b <;> rfl

/-- The layer reads the product and continues with the first check. -/
theorem run_rest (logSteps step : Nat) (c : KeccakClaimW) (s : TState) :
    (verifyKeccakLayer logSteps step c).run s =
      ((readScalars productBits).run s).bind fun p ↦ rest1 logSteps step c p.1 p.2 := by
  simp only [NativeVm.Model.verifyKeccakLayer, StateT.run_bind, sampleChallenge_run,
    Option.bind_eq_bind, require_run_bind, Option.bind_some, StateT.run_pure]
  rfl

end
end NativeRustcVmX64.KeccakGkr.VerifyLayer
