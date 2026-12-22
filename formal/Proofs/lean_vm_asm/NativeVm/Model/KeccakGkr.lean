module

public import NativeVm.Model.PublicInput
public import Spec.Verifier.Lib
/-!
# Phase 6: `KECCAK`'s validity, by GKR over its rounds

The table's claims on output and input words are batched by the powers of one challenge. The output
word windows give the bit weights of the first claim. Each layer reduces the claim on a round's
output to a claim on its input. The final sumcheck batches the states reached by GKR, the committed
outputs and the input word windows. It leaves one point and the slices of `q_keccak` there.
-/

@[expose] public section

namespace NativeVm.Model

open LeanVM.Parameters LeanVM.Protocol.Verifier

/-- `RMFE_EMBED`, as words. -/
def rmfeEmbedW : Array UInt64 := rmfeEmbed.toArray.map (·.toUInt64)

/-- `RMFE_PROJECT`, as words. -/
def rmfeProjectW : Array UInt64 := rmfeProject.toArray.map (·.toUInt64)

/-- `KECCAK_RC`. -/
def keccakRCW : Array UInt64 := keccakRC.toArray

/-- `KECCAK_RHO`. -/
def keccakRhoW : Array Nat := keccakRho.toArray

/-- Bit `b` of a word. -/
def testBitW (w : UInt64) (b : Nat) : Bool := (w >>> b.toUInt64) &&& 1 == 1

/-- `Claim` (`KeccakClaim`): the value, the instance weights, the point, the bit weights. -/
structure KeccakClaimW where
  value : EW
  mu : Array EW
  point : Array EW
  weights : Array EW
  deriving Inhabited

/-- `linear_transpose(w)`: the transpose of θ, ρ, π on weight vectors. -/
def keccakLinearTranspose (w : Array EW) : Array EW :=
  let g : Array EW := (List.range 25).foldl (fun g lane ↦ (List.range 64).foldl (fun g z ↦
    g.setIfInBounds (64 * lane + z)
      (w.getD (64 * keccakPi lane + (z + keccakRhoW.getD lane 0) % 64) 0)) g)
    (Array.replicate keccakBits 0)
  let columns : Array EW := (Array.range 5).flatMap fun x ↦ (Array.range 64).map fun z ↦
    sumE ((Array.range 5).map fun y ↦ g.getD (64 * (x + 5 * y) + z) 0)
  (Array.range 25).flatMap fun lane ↦ (Array.range 64).map fun z ↦
    g.getD (64 * lane + z) 0 + columns.getD (64 * ((lane % 5 + 1) % 5) + z) 0 +
      columns.getD (64 * ((lane % 5 + 4) % 5) + (z + 1) % 64) 0

/-- `instance_weights(s)`: each unit vector's embedding at `s`. -/
def keccakInstanceWeights (s : EW) : Array EW :=
  let sPowers := powers s embedBits
  rmfeEmbedW.map fun e ↦
    sumE ((Array.range embedBits).filterMap fun b ↦
      if testBitW e b then some (sPowers.getD b 0) else none)

/-- Convert the sampled challenge to a point generating the cubic field. -/
def keccakLayerPoint (t : EW) : EW :=
  (t.square + t + EW.ofNat (2 ^ 61)) * ⟨1, 0, 1⟩

/-- Evaluate the bit weights using separate equality tables for lanes and slices. -/
def keccakLocalDot (eqLane eqZ weights : Array EW) : EW :=
  Nat.fold 25 (fun lane _ acc ↦
    let sliceSum := Nat.fold 64 (fun z _ acc ↦
      acc + eqZ.getD z 0 * weights.getD (64 * lane + z) 0) 0
    acc + eqLane.getD lane 0 * sliceSum) 0

/-- Shift and batch the lane weights before multiplying by the shared slice weights. -/
def keccakChiWeights (eqLane eqZ : Array EW) (beta : EW) : Array EW :=
  let laneWeights := (Array.range 25).map fun lane ↦
    let shifted := fun k ↦ eqLane.getD (keccakAlong (64 * lane) k / 64) 0
    eqLane.getD lane 0 + beta * (shifted 4 + beta * shifted 3)
  (Array.range keccakBits).map fun j ↦ laneWeights.getD (j / 64) 0 * eqZ.getD (j % 64) 0

/-- `verify_layer(transcript, shape, step, claim)`. -/
def verifyKeccakLayer (logSteps step : Nat) (claim : KeccakClaimW) : VM KeccakClaimW := do
  let packBits := logSteps - 4
  let product ← readScalars productBits
  let projected := sumE ((Array.range productBits).map fun c ↦
    sumE ((claim.mu.zip rmfeProjectW).filterMap fun (m, mask) ↦
      if testBitW mask c then some m else none) * product.getD c 0)
  let segments := eqKernel (claim.point.extract packBits claim.point.size)
  let iota := sumE ((Array.range keccakSegments).map fun segment ↦
    let constant := keccakRCW.getD (keccakDepth * (segment + 1) - step - 1) 0
    segments.getD segment 0 * sumE ((Array.range 64).filterMap fun z ↦
      if testBitW constant z then some (claim.weights.getD z 0) else none))
  require (projected + iota * sumE claim.mu == claim.value)
  let s := keccakLayerPoint (← sampleChallenge)
  let mu := keccakInstanceWeights s
  let kappa := sumE mu
  let (point, value) ← sumcheck (polyEval product s) 3 (claim.point.map some)
  let (localPoint, value) ← sumcheckPlain value 4 keccakLocalBits
  let t ← readScalars 3
  let eqZ := eqKernel (localPoint.extract 0 6)
  let eqLane := eqKernel (localPoint.extract 6 localPoint.size)
  let t0 := t.getD 0 0
  let t1 := t.getD 1 0
  let t2 := t.getD 2 0
  require (keccakLocalDot eqLane eqZ claim.weights * (kappa * t0 + (kappa + t1) * t2) == value)
  let beta ← sampleChallenge
  pure ⟨t0 + beta * (t1 + beta * t2), mu, point,
    keccakLinearTranspose (keccakChiWeights eqLane eqZ beta)⟩

/-- The layers, `step` from `0` to `KECCAK_DEPTH - 1`. -/
def keccakLayers (logSteps : Nat) (claim : KeccakClaimW) : VM KeccakClaimW :=
  (List.range keccakDepth).foldlM (fun claim step ↦ verifyKeccakLayer logSteps step claim) claim

/-- The weight on each slice from the selected segment states, at the slot equality table. -/
def keccakSlotRow (logSteps : Nat) (claim : KeccakClaimW) (first count : Nat)
    (slots : Array EW) : Array EW :=
  let segments := eqKernel (claim.point.extract (logSteps - 4) claim.point.size)
  (Array.range 64).map fun z ↦ sumE ((Array.range count).flatMap fun segment ↦
    (Array.range 25).map fun lane ↦ segments.getD segment 0 *
      slots.getD (25 * (first + segment) + lane) 0 * claim.weights.getD (64 * lane + z) 0)

/-- The first `n` additions in one word window. -/
def windowPrefix (row : Array EW) (base outBit n : Nat) (scale : EW) : Array EW :=
  (List.range n).foldl
    (fun row z ↦ row.modify (base + z) (· + scale * EW.ofNat (2 ^ (outBit + z)))) row

/-- Add the selected windows of one word, in order. -/
def addWindows (row : Array EW) (windows : List Window) (base : Window → Nat)
    (scale : Window → EW) : Array EW :=
  windows.foldl (fun row win ↦ windowPrefix row (base win) win.toBit win.len (scale win)) row

/-- The first `n` words' windows, added to an existing row. -/
def wordsPrefix (row : Array EW) (n : Nat) (windows : Nat → List Window)
    (base : Window → Nat) (scale : Nat → Window → EW) : Array EW :=
  (List.range n).foldl (fun row w ↦ addWindows row (windows w) base (scale w)) row

/-- The weights on the output states' bits from the output word windows. -/
def keccakOutputWeights (words : Array EW) : Array EW :=
  wordsPrefix (Array.replicate keccakBits 0) keccakOutputWords outputWordWindows
    (fun win ↦ 64 * win.slot + win.fromBit) (fun w _ ↦ words.getD w 0)

/-- The weights on the slices from the input word windows, at the slot equality table. -/
def keccakInputSliceWeights (rho slots : Array EW) : Array EW :=
  wordsPrefix (Array.replicate 64 0) keccakInputWords inputWordWindows (·.fromBit)
    (fun v win ↦ rho.getD v 0 * slots.getD win.slot 0)

/-- The claim on every segment's output at `inst` and `segment`. -/
def keccakFirstClaim (inst segment : Array EW) (output : Array EW × EW)
    (committed : EW) : KeccakClaimW :=
  let last := (eqKernel segment).getD (keccakSegments - 1) 0 * output.2
  ⟨committed + last, eqKernel (inst.extract 0 4), inst.extract 4 inst.size ++ segment, output.1⟩

/-- One opening of the committed states and the input words, batched by powers of `gamma`. -/
def keccakOpen (logSteps : Nat) (inst : Array EW) (first claim : KeccakClaimW)
    (committed : EW) (inputs : Array EW × EW) : VM (Array EW × Array EW) := do
  let gamma ← sampleChallenge
  let (point, value) ← sumcheckPlain (claim.value + gamma * (committed + gamma * inputs.2)) 3
    (logSteps + qkeccakSlotBits)
  let slices ← readScalars kBits
  let step := point.extract 0 logSteps
  let slots := eqKernel (point.extract logSteps point.size)
  let onInputs := multilinearEval claim.mu (step.extract 0 4) *
    eqEval (claim.point.extract 0 (logSteps - 4)) (step.extract 4 step.size)
  let onInstance := eqEval inst step
  let inputsRow := keccakSlotRow logSteps claim 0 keccakSegments slots
  let committedRow := keccakSlotRow logSteps first 1 (keccakSegments - 1) slots
  let wordsRow := keccakInputSliceWeights inputs.1 slots
  let weights := (Array.range kBits).map fun z ↦ onInputs * inputsRow.getD z 0 +
    onInstance * gamma * (committedRow.getD z 0 + gamma * wordsRow.getD z 0)
  require (dot weights slices == value)
  pure (point, slices)

/-- `verify_keccak`: the GKR reduction of the table's claims and the final opening. -/
def verifyKeccak (logSteps : Nat) (inst : Array EW) (output inputs : Array EW × EW) :
    VM (Array EW × Array EW) := do
  let segment ← sampleChallenges keccakSegmentBits
  let committed ← readScalar
  let first := keccakFirstClaim inst segment output committed
  let claim ← keccakLayers logSteps first
  keccakOpen logSteps inst first claim committed inputs

/-- Batch the table's output word evaluations, then its input ones, by one challenge's powers. -/
def keccakClaims (out input : Array EW) : VM ((Array EW × EW) × (Array EW × EW)) := do
  let weights := powers (← sampleChallenge) (keccakOutputWords + keccakInputWords)
  let outputWeights := weights.extract 0 keccakOutputWords
  let inputWeights := weights.extract keccakOutputWords (keccakOutputWords + keccakInputWords)
  pure ((keccakOutputWeights outputWeights, dot outputWeights out),
    (inputWeights, dot inputWeights input))

/-- **Phase 6**: reduce the `KECCAK` table's word claims to a single opening of `q_keccak`. -/
def keccakPhase (layout : LayoutW) (evaluations : Array (Array EW × Array EW)) :
    VM (Array EW × Array EW) := do
  let (point, values) := evaluations.getD opKeccak (#[], #[])
  let (output, inputs) ← keccakClaims
    ((Array.range keccakOutputWords).map fun w ↦ values.getD (keccakOut + w) 0)
    ((Array.range keccakInputWords).map fun v ↦ values.getD (keccakInw + v) 0)
  verifyKeccak (layout.tableLogHeights.getD opKeccak 0) point output inputs

end NativeVm.Model
