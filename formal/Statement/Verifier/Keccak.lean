module

public import Statement.Verifier.Bus

/-!
# Keccak, by GKR over its rounds

The protocol is `doc/leanvm/body/c-keccak-gkr.tex`; the round constants, rotations and lane
permutation are `keccakRC`, `keccakRho`, `keccakPi` of `Keccak.lean`. The claim on the output
weighs its words (`keccakOutputWord`): the `25` lanes, then the pieces of its six `18`-byte values
(`keccakValueOffsets`) that `KECCAK` windows write. A claim is a weighted sum of the bits of one
state, the weight of bit `j` of instance `i` of pack `y` (sixteen consecutive steps) being
`eq(point, y) · weights[j] · mu[i]`; each layer turns a claim on the states after a round into one
on the states before it.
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
  /-- Its point: a pack index. -/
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

/-! ### A layer -/

/-- A layer: a claim on the states `step` layers below the output becomes one on the states a
layer further down. -/
def verifyKeccakLayer (step : Nat) (claim : KeccakClaim) : VerifierProgram KeccakClaim := do
  -- 1] The product polynomial: the claim's weighted sum of the packs' unprojected chi.
  let product ← VerifierProgram.readScalars productBits
  let projected := sumE ((List.range productBits).map fun c ↦
    sumE ((List.zip claim.mu rmfeProject).filterMap fun (m, mask) ↦
      if mask.testBit c then some m else none) * product.getD c 0)
  -- iota flips known positions of lane 0 in every instance.
  let constant := keccakRC.getD (24 - step - 1) 0
  let iota := sumE ((List.range 64).filterMap fun z ↦
    if constant.toNat.testBit z then some (claim.weights.getD z 0) else none)
  VerifierProgram.require (projected + iota * sumE claim.mu = claim.value)
  -- 2] At a random point a pack is one field element, and the polynomial's value a sumcheck
  -- claim. The polynomial has degree `productBits - 1`.
  VerifierProgram.grindProofOfWork (grindingBits (productBits - 1))
  let s ← VerifierProgram.sampleChallenge
  let mu := keccakInstanceWeights s
  let kappa := sumE mu
  -- 3] The pack: an equality-mode round per coordinate of the claim's point.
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
  let weights := (List.range keccakBits).map fun j ↦
    eq.getD j 0 + beta * (eq.getD (keccakAlong j 4) 0 + beta * eq.getD (keccakAlong j 3) 0)
  return ⟨t0 + beta * (t1 + beta * t2), mu, point, keccakLinearTranspose weights⟩

/-- The layers `steps`, in order. -/
def keccakLayers : List Nat → KeccakClaim → VerifierProgram KeccakClaim
  | [], claim => return claim
  | step :: steps, claim => do
    let claim ← verifyKeccakLayer step claim
    keccakLayers steps claim

/-! ### Opening `q_keccak` -/

/-- The weight a claim puts on each slice `z < 64` of `q_keccak` at the slot point `slot`: lane
`l`'s row of position weights scaled by `eq(slot, l)`. The slots past the lanes, which carry
`KECCAK` columns, weigh nothing. -/
def keccakSlotWeights (slot weights : List E) : List E :=
  let slots := eqKernel slot
  (List.range 64).map fun z ↦
    sumE ((List.range 25).map fun lane ↦ slots.getD lane 0 * weights.getD (64 * lane + z) 0)

/-- The first claim of `verifyKeccak`, on the permutation's output at `inst`: the table's claims
`output` on the output words combined at `wordPoint`, bit `z` of a word weighing `x^z`, so that bit
`j` weighs its lane's `eq(wordPoint, ⌊j/64⌋) x^(j mod 64)` and, within a value, its piece `p`'s
(`keccakPieceOfBit`) `eq(wordPoint, 25 + p) x^(j mod 16)`. -/
def keccakFirstClaim (inst wordPoint output : List E) : KeccakClaim :=
  let words := eqKernel wordPoint
  let piece := fun j ↦ match keccakPieceOfBit j with
    | some p => words.getD (25 + p) 0 * eOfNat (2 ^ (j % 16))
    | none => 0
  let weights := (List.range keccakBits).map fun j ↦
    words.getD (j / 64) 0 * eOfNat (2 ^ (j % 64)) + piece j
  ⟨dot (words.take keccakOutputWords) output, eqKernel (inst.take 4), inst.drop 4, weights⟩

/-- The reduction: a random claim on the permutation's output at `inst`, its words
(`keccakOutputWord`) claimed by the table's `output` there, one layer per round down to the
committed inputs. It leaves a point of `q_keccak` and the column's `64` slices there, for ring
switching. The `KECCAK` table's point and output words always have the shape the reduction needs,
its log-height at least `keccakMinStepsLog`, so the shape is not checked. -/
def verifyKeccak (inst output : List E) : VerifierProgram (List E × List E) := do
  -- The first claim is multilinear in the output word.
  VerifierProgram.grindProofOfWork (grindingBits keccakOutputWordBits)
  let wordPoint ← VerifierProgram.sampleChallenges keccakOutputWordBits
  let claim ← keccakLayers (List.range 24) (keccakFirstClaim inst wordPoint output)
  -- The inputs: the instances of a pack first, then the slot.
  let (low, value) ← sumcheck claim.value 3 (List.replicate 4 none)
  let (slot, value) ← sumcheck value 3 (List.replicate keccakLaneBits none)
  let slices ← VerifierProgram.readScalars kBits
  VerifierProgram.require
    (multilinearEval claim.mu low * dot (keccakSlotWeights slot claim.weights) slices = value)
  return (low ++ claim.point ++ slot, slices)

end LeanVM.Protocol.Verifier

end
