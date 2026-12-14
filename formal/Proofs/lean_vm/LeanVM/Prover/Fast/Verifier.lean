
import Common.Fast.Schemes
import Spec.Verifier.Lib
import Spec.LeanVmVerifier
import LeanVM.Facts.Verifier

-- What the two definitions written by hand below call, first: their copies' callers wait.
fast_copy_modules Spec Security
  holding LeanVM.Protocol.Compile.duplexInput LeanVM.Protocol.Verifier.verifyKeccakLayer

/-!
# The sponge's permutation input, compiled once per permutation

`duplexInput` reads each of the sixteen rate lanes from the list of the waiting scalars' lanes,
rebuilt for each; `duplexInput.fast` builds it once, as an array.
-/

namespace LeanVM.Protocol.Compile

open LeanVM.Semantics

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

The verifier's definitions (`Spec/LeanVmVerifier.lean`, `Spec/Verifier/`) that multiply
in `E`, reach a fast form, or call one that does, copied (`Copy.lean`), callee-first; the prover's
copies (`Prover.lean`) call them. Two are written by hand first, so that the copies call them:
`duplexInput.fast` above and `verifyKeccakLayer.fast`, the layer with its kernel `eq` read from an
array (the statement reads it from a list, `3 · 1600` reads of up to `1600` steps each, per
layer). The deployed verifier `LeanVM.Protocol.Verifier.verify` (`LeanVM/Facts/Verifier.lean`)
and its program (`LeanVM/Protocol/RunWithHash.lean`) are copied with them. Each is `@[csimp]`;
`leanvm-verify` runs them.
-/

namespace LeanVM.Protocol.Verifier

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile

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
  -- claim.
  let s := keccakLayerPoint (← VerifierProgram.sampleChallenge)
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
  -- input through the linear map.
  let beta ← VerifierProgram.sampleChallenge
  let eqA := eq.toArray
  let weights := (List.range keccakBits).map fun j ↦
    eqA.getD j 0 + beta * (eqA.getD (keccakAlong j 4) 0 + beta * eqA.getD (keccakAlong j 3) 0)
  return ⟨t0 + beta * (t1 + beta * t2), mu, point, keccakLinearTranspose weights⟩

@[csimp] theorem verifyKeccakLayer.fast_eq : @verifyKeccakLayer = @verifyKeccakLayer.fast := by
  funext logSteps step claim
  simp only [verifyKeccakLayer, verifyKeccakLayer.fast, getD_toArray]

end LeanVM.Protocol.Verifier

open LeanVM.Parameters LeanVM.Prover.Fast

fast_copy_modules_complete Spec Security LeanVM.Protocol.RunWithHash LeanVM.Facts.Verifier
