
import Executable.Prover.Fast.Copy
import Executable.Prover.Fast.Arith
import Spec.Zkvm.Verifier.Lib
import Spec.Pcs.Parameters
import Zkvm.Facts.Verifier

/-!
# The sponge's permutation input, compiled once per permutation

`duplexInput` reads each of the sixteen rate lanes from the list of the waiting scalars' lanes,
rebuilt for each; `duplexInput.fast` builds it once, as an array.
-/

namespace LeanVM.Protocol.Compile

open Common.Transcript

open LeanVM.Semantics Common

/-- `duplexInput`, the waiting scalars' lanes built once. -/
def duplexInput.fast (sp : Sponge) : KeccakState :=
  let lanes := (pendingLanes sp.pending).toArray
  Vector.ofFn fun i ↦ if i.val < 16 then lanes.getD i 0 else Keccak.lane sp.state i

/-- **`duplexInput` compiles with the lanes built once.** -/
@[csimp] theorem duplexInput.fast_eq : @duplexInput = @duplexInput.fast := by
  funext sp
  simp [duplexInput, duplexInput.fast, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

end LeanVM.Protocol.Compile

/-!
# The verifier, compiled with `E`'s word-level arithmetic

The verifier's definitions (`Spec/Pcs/Parameters.lean`, `Spec/Zkvm/Verifier/`) that multiply
in `E`, or call one that does, copied (`Copy.lean`), callee-first; the prover's copies
(`Prover.lean`) call them. Two are written by hand first, so that the copies call them:
`verifyKeccakLayer.fast`, the layer with its kernel `eq` read from an array (the statement reads
it from a list, `3 · 1600` reads of up to `1600` steps each, per layer), and `keccakLayers.fast`,
the recursive loop over the layers, which the copier leaves alone. `verify.fast` is the deployed
verifier `LeanVM.Protocol.Verifier.verify` (`Zkvm/Facts/Verifier.lean`) restated here, so that
its program compiles as the copies. Each is `@[csimp]`; `leanvm-verify` runs them.
-/

open Iop

namespace LeanVM.Protocol.Verifier

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile Common.Grinding Common.Parameters

theorem getD_toArray {α : Type} (l : List α) (n : ℕ) (d : α) : l.toArray.getD n d = l.getD n d := by
  simp [Array.getD, List.getD_eq_getElem?_getD]
  split <;> simp_all

/-- `verifyKeccakLayer`, its kernel `eq` read from an array. -/
def verifyKeccakLayer.fast (logSteps step : ℕ) (claim : KeccakClaim) :
    VerifierProgram KeccakClaim := do
  let packBits := logSteps - 4
  -- 1] The product polynomial: the claim's weighted sum of the packs' unprojected chi.
  let product ← VerifierProgram.readScalars productBits
  let projected := sumE ((List.range productBits).map fun c ↦
    sumE ((List.zip claim.mu rmfeProject).filterMap fun (m, mask) ↦
      if mask.testBit c then some m else none) * product.getD c 0)
  -- iota flips known positions of lane 0 in every instance.
  let segments := eqKernel (claim.point.drop packBits)
  let iota := sumE ((List.range keccakSegments).map fun segment ↦
    let constant := keccakRC.getD (keccakDepth * (segment + 1) - step - 1) 0
    segments.getD segment 0 * sumE ((List.range 64).filterMap fun z ↦
      if constant.toNat.testBit z then some (claim.weights.getD z 0) else none))
  VerifierProgram.require (projected + iota * sumE claim.mu = claim.value)
  -- 2] At a random point a pack is one field element, and the polynomial's value a sumcheck
  -- claim. The polynomial has degree `productBits - 1`.
  VerifierProgram.grindProofOfWork (grindingBits (productBits - 1))
  let s ← VerifierProgram.sampleChallenge
  let mu := keccakInstanceWeights s
  let kappa := sumE mu
  -- 3] The pack and the segment: an equality-mode round per coordinate of the claim's point.
  let (point, value) ← sumcheck (polyEval product s) 3 (claim.point.map some)
  -- 4] The bit position: `Σ_j w[j] (κ T[j] + (κ + T[j + 1]) T[j + 2])`.
  let (localPoint, value) ← sumcheck value 4 (List.replicate keccakLocalBits none)
  let t ← VerifierProgram.readScalars 3
  let eq := eqKernel localPoint
  let t0 := t.getD 0 0
  let t1 := t.getD 1 0
  let t2 := t.getD 2 0
  VerifierProgram.require
    (dot (eq.take keccakBits) claim.weights * (kappa * t0 + (kappa + t1) * t2) = value)
  -- 5] `t[k] = Σ_j eq[j] T[j + k]`: one claim on the state before chi, then on the round's
  -- input through the linear map. The next claim is quadratic in `beta`.
  VerifierProgram.grindProofOfWork (grindingBits 2)
  let beta ← VerifierProgram.sampleChallenge
  let eqA := eq.toArray
  let weights := (List.range keccakBits).map fun j ↦
    eqA.getD j 0 + beta * (eqA.getD (keccakAlong j 4) 0 + beta * eqA.getD (keccakAlong j 3) 0)
  return ⟨t0 + beta * (t1 + beta * t2), mu, point, keccakLinearTranspose weights⟩

@[csimp] theorem verifyKeccakLayer.fast_eq : @verifyKeccakLayer = @verifyKeccakLayer.fast := by
  funext logSteps step claim
  simp only [verifyKeccakLayer, verifyKeccakLayer.fast, getD_toArray]

/-- `keccakLayers`, calling `verifyKeccakLayer.fast`. -/
def keccakLayers.fast (logSteps : ℕ) : List ℕ → KeccakClaim → VerifierProgram KeccakClaim
  | [], claim => return claim
  | step :: steps, claim => do
    let claim ← verifyKeccakLayer logSteps step claim
    keccakLayers.fast logSteps steps claim

@[csimp] theorem keccakLayers.fast_eq : @keccakLayers = @keccakLayers.fast := by
  funext logSteps steps
  induction steps with
  | nil => funext claim; simp [keccakLayers, keccakLayers.fast]
  | cons step steps ih => funext claim; simp only [keccakLayers, keccakLayers.fast, ih]

end LeanVM.Protocol.Verifier

open LeanVM.Parameters LeanVM.Prover.Fast Common.Parameters

fast_copy_modules_final Spec.Pcs.Parameters Spec.Common.Grinding Spec.Iop.Multilinear
  Spec.Iop.Sumcheck Spec.Pcs.Whir Spec.Pcs.RingSwitch Spec.Zkvm.Verifier

namespace LeanVM.Protocol.Verifier

open Common

open LeanVM.Protocol.Compile Snark Common.KeccakHash LeanVM.Semantics Common

/-- `verify`, restated to compile with the copies. -/
def verify.fast (bytecode : List K) (publicInput : Digest256) (π : Proof) : Bool :=
  Id.run (runProofWithHash (m := Id) keccak256 keccakF1600 (leanVmVerifierProgram bytecode
      publicInput)
    (seed bytecode publicInput) π)

@[csimp] theorem verify.fast_eq : @verify = @verify.fast := rfl

end LeanVM.Protocol.Verifier
