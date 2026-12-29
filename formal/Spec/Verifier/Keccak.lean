module

public import Spec.Verifier.Bus

/-!
# Keccak, by GKR over its rounds

The protocol is `doc/leanvm/body/c-keccak-gkr.tex`; the round constants, rotations and lane
permutation are `keccakRC`, `keccakRho`, `keccakPi` of `Keccak.lean`. A claim is a weighted sum of
the bits of one state per segment, the weight of bit `j` of instance `i` of pack `y` (sixteen
consecutive steps) in segment `m` being `eq(point, (y, m)) · weights[j] · mu[i]`; each layer turns
a claim on the states after a round into one on the states before it. The claim on the output
weighs its bits; the VM's weighs its words (`outputWords`, `Layout.lean`): the `25` lanes, the
piece of its bytes `16` to `19`, then the value windows a placed write writes.
-/

@[expose] public section

namespace LeanVM.Protocol.Verifier

open LeanVM.Parameters
open LeanVM.Semantics
open LeanVM.Protocol.Compile

/-! ### Constants -/

/-- A pack's bits embed in a polynomial of `24` coefficients. -/
def embedBits : Nat := 24

/-- `2 · embedBits − 1`: the product of two embeddings has `47` coefficients. -/
def productBits : Nat := 2 * embedBits - 1

/-! ### The embedding -/

/-- Sixteen bits embed in a binary polynomial of degree at most `23`,
bit `i` of a number the coefficient of `x^i`; entry `i` is the embedding of unit vector `i`. -/
def rmfeEmbed : List Nat :=
  [0x40c50b, 0x7f79f2, 0x4b4e0a, 0x72740c, 0x5357da, 0x1d1c9e, 0x04be6e, 0x785246, 0x097cdc,
    0x109e7e, 0x1f1454, 0x213cfc, 0x4cfcc8, 0x775770, 0x187386, 0x818a16]

/-- A product of two embeddings projects to the AND of what they embed; bit `i` of the projection
is the parity of the product's coefficients in mask `i`. -/
def rmfeProject : List Nat :=
  [0x1, 0x7fffffffffff, 0x274e9d3a74e9, 0x1d3a74e9d3a7, 0x65cb972e5cb9, 0x5cb972e5cb97,
    0x6690aec7cd21, 0x5d8f9a42bb1f, 0x73485763e690, 0x3750967c6ea1, 0x12cf8dd4259f,
    0x1ba84b3e3750, 0x0ad0c9f715a1, 0x064fb8ad0c9f, 0x456864fb8ad0, 0x400000000000]

/-! ### Claims and the round's linear map -/

structure KeccakClaim where
  value : E
  /-- The weight of each instance of a pack. -/
  mu : List E
  /-- Its point: a pack index, then a segment index. -/
  point : List E
  /-- The weight of each bit position. -/
  weights : List E
  deriving Inhabited

/-- The position `k` columns along from `j`, in the same row and slice. -/
def keccakAlong (j k : Nat) : Nat :=
  let lane := j / 64
  let z := j % 64
  64 * ((lane % 5 + k) % 5 + 5 * (lane / 5)) + z

/-- The transpose of θ, ρ, π on weight vectors, `⟨w, L(a)⟩ = ⟨Lᵀ(w), a⟩`. `g` is the weight each
position of θ's output carries. -/
def keccakLinearTranspose (w : List E) : List E :=
  let w := w.toArray
  let g : Array E := (List.range 25).foldl (fun g lane ↦ (List.range 64).foldl (fun g z ↦
    g.setIfInBounds (64 * lane + z)
      (w.getD (64 * keccakPi lane + (z + keccakRho.getD lane 0) % 64) 0)) g)
    (Array.replicate keccakBits 0)
  let columns : Array E := ((List.range 5).flatMap fun x ↦ (List.range 64).map fun z ↦
    sumE ((List.range 5).map fun y ↦ g.getD (64 * (x + 5 * y) + z) 0)).toArray
  (List.range 25).flatMap fun lane ↦ (List.range 64).map fun z ↦
    g.getD (64 * lane + z) 0 + columns.getD (64 * ((lane % 5 + 1) % 5) + z) 0 +
      columns.getD (64 * ((lane % 5 + 4) % 5) + (z + 1) % 64) 0

/-- The instance weights of a claim made at the polynomial point `s`, each unit vector's
embedding at `s`. -/
def keccakInstanceWeights (s : E) : List E :=
  let sPowers := powers s embedBits
  rmfeEmbed.map fun e ↦
    sumE ((List.range embedBits).filterMap fun b ↦
      if e.testBit b then some (sPowers.getD b 0) else none)

/-- `x^61`, the first power of `x` of absolute trace one. -/
def keccakPointOffset : E := eOfNat (2 ^ 61)

/-- `1 / y = 1 + y^2`. -/
def yInv : E := ⟨1, 0, 1⟩

/-- A layer's point `s = (t^2 + t + x^61) / y` from its challenge `t`, a two-to-one map
(`doc/leanvm`, Annex C, "2. Random point"). `y s` has absolute trace one, while `y u` has trace
zero for `u` in `K` or `GF(2^96)`, which hold every proper subfield of `E`; so `s` generates `E`. -/
def keccakLayerPoint (t : E) : E := (t * t + t + keccakPointOffset) * yInv

/-! ### A layer -/

/-- A layer: a claim on the states `step` layers below the committed outputs becomes one on the
states a layer further down. -/
def verifyKeccakLayer (logSteps step : Nat) (claim : KeccakClaim) :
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
  let weights := (List.range keccakBits).map fun j ↦
    eq.getD j 0 + beta * (eq.getD (keccakAlong j 4) 0 + beta * eq.getD (keccakAlong j 3) 0)
  return ⟨t0 + beta * (t1 + beta * t2), mu, point, keccakLinearTranspose weights⟩

/-- The layers, `step` from `0` to `keccakDepth - 1`. -/
def keccakLayers (logSteps : Nat) : List Nat → KeccakClaim → VerifierProgram KeccakClaim
  | [], claim => return claim
  | step :: steps, claim => do
    let claim ← verifyKeccakLayer logSteps step claim
    keccakLayers logSteps steps claim

/-! ### Opening `q_keccak` -/

/-- The weight a claim puts on each of the `64` slices at the slot point whose equality table is
`slots`: the segment's eq times the claim's position weight, on the slots of the states the claim
speaks of. Segment `m` holds lane `l` at slot `25·(first + m) + l`, for the first `count`
segments. -/
def keccakSlotRow (logSteps : Nat) (claim : KeccakClaim) (first count : Nat) (slots : List E) :
    List E :=
  let segments := eqKernel (claim.point.drop (logSteps - 4))
  let weights := claim.weights.toArray
  (List.range 64).map fun z ↦ sumE ((List.range count).flatMap fun segment ↦
    (List.range 25).map fun lane ↦ segments.getD segment 0 *
      slots.getD (25 * (first + segment) + lane) 0 * weights.getD (64 * lane + z) 0)

/-- The bit weights of a claim combining the output words by `words`: bit `z` of a word weighs
`x^z`, at the bit of the output its window reads (`outputWordWindows`). -/
def keccakOutputWeights (words : List E) : List E :=
  let weights := (List.range keccakOutputWords).foldl (fun (acc : Array E) w ↦
    (outputWordWindows w).foldl (fun acc win ↦
      (List.range win.len).foldl (fun acc z ↦
        acc.modify (64 * win.slot + win.fromBit + z)
          (· + words.getD w 0 * eOfNat (2 ^ (win.toBit + z)))) acc) acc)
    (Array.replicate keccakBits 0)
  weights.toList

/-- The weight a claim combining the input words by `rho` puts on each of the `64` slices at the
slot point whose equality table is `slots`: bit `z` of an input word weighs `x^z`, at the bit of
the slot its window reads (`inputWordWindows`). -/
def keccakInputSliceWeights (rho slots : List E) : List E :=
  let row := (List.range keccakInputWords).foldl (fun (acc : Array E) v ↦
    (inputWordWindows v).foldl (fun acc win ↦
      let scale := rho.getD v 0 * slots.getD win.slot 0
      (List.range win.len).foldl (fun acc z ↦
        acc.modify (win.fromBit + z) (· + scale * eOfNat (2 ^ (win.toBit + z)))) acc) acc)
    (Array.replicate 64 0)
  row.toList

/-- The first claim of `verifyKeccak`, on every segment's output at `inst` and the segment
`segment`: the last segment's output is the permutation's, weighed by `output.1` and claimed by
`output.2`; the other segments' outputs are committed, their part `committed`. `segment` has
`keccakSegmentBits` coordinates, as `verifyKeccak` samples it: a shorter one gives the last
segment the weight `0`, and the claim then does not depend on `output`. -/
def keccakFirstClaim (inst segment : List E) (output : List E × E) (committed : E) :
    KeccakClaim :=
  ⟨committed + (eqKernel segment).getD (keccakSegments - 1) 0 * output.2, eqKernel (inst.take 4),
    inst.drop 4 ++ segment, output.1⟩

/-- **The reduction**: a claim on every segment's output at `inst`, `keccakDepth` layers down to the
committed states, then one opening of them. Of the two segments (`keccakSegments`), the last's
output is the permutation's, `output.1` weighing its bits (bit `j` is bit `j % 64` of lane `j / 64`)
and `output.2` claiming the weighted sum at `inst`; the first's is committed, its part `committed`.
`inputs.1` weighs the input words (`inputWords`) and `inputs.2` claims their weighted sum at `inst`.
It returns the opening's point and its slices (for ring switching). The `KECCAK` table's point and
claims (`keccakClaims`) always have the shape the reduction needs, the table's log-height at least
`keccakMinStepsLog`, so the shape is not checked. -/
def verifyKeccak (logSteps : Nat) (inst : List E) (output inputs : List E × E) :
    VerifierProgram (List E × List E) := do
  let packBits := logSteps - 4
  -- The first claim, at a random segment, is multilinear in it.
  let segment ← VerifierProgram.sampleChallenges keccakSegmentBits
  let committed ← VerifierProgram.readScalar
  let first := keccakFirstClaim inst segment output committed
  let claim ← keccakLayers logSteps (List.range keccakDepth) first
  -- Three claims, batched by the powers of `gamma`; each round of the sumcheck has degree `2`.
  let gamma ← VerifierProgram.sampleChallenge
  let (point, value) ← sumcheck (claim.value + gamma * (committed + gamma * inputs.2)) 3
    (List.replicate (logSteps + qkeccakSlotBits) none)
  let slices ← VerifierProgram.readScalars kBits
  let step := point.take logSteps
  let slots := eqKernel (point.drop logSteps)
  let onInputs := multilinearEval claim.mu (step.take 4) *
    eqEval (claim.point.take packBits) (step.drop 4)
  let onInstance := eqEval inst step
  let inputsRow := keccakSlotRow logSteps claim 0 keccakSegments slots
  let committedRow := keccakSlotRow logSteps first 1 (keccakSegments - 1) slots
  let wordsRow := keccakInputSliceWeights inputs.1 slots
  let weights := (List.range kBits).map fun z ↦ onInputs * inputsRow.getD z 0 +
    onInstance * gamma * (committedRow.getD z 0 + gamma * wordsRow.getD z 0)
  VerifierProgram.require (dot weights slices = value)
  return (point, slices)

end LeanVM.Protocol.Verifier

end
