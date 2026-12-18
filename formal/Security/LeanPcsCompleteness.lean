module

public import Spec.Schemes.LeanPcsProver
public import Security.Probability

/-!
# leanPCS: completeness

The end statement on leanPCS's honest prover (`Spec/Schemes/LeanPcsProver.lean`) in the
random-permutation model (`Probability.lean`), `LeanPcs.Completeness`, and the honest prover's
uniform coins and opening, which the zero-knowledge statement (`LeanPcsZeroKnowledge.lean`) also
runs. The honest prover, its coins uniform, commits to words and opens at a point an adversary
chooses after seeing the commitment, and the verifier accepts the proof, except with the bound's
probability.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-! ## The honest prover's coins -/

/-- A uniform word of `K`, from one coin with `2^64` answers. -/
def uniformWord : Rpm.Coins K := (fun i ↦ K.ofBits i.val) <$> Rpm.coin (2 ^ 64 - 1)

/-- `count` draws, in order. -/
def draws {A : Type} (count : Nat) (draw : Rpm.Coins A) : Rpm.Coins (List A) :=
  (List.replicate count draw).mapM id

/-- A uniform element `c_0 + c_1 y + c_2 y²` of `E`, its three words drawn in order. -/
def uniformElement : Rpm.Coins E := do
  let c0 ← uniformWord
  let c1 ← uniformWord
  let c2 ← uniformWord
  return E.ofLimbs c0 c1 c2

/-- **The seeds and the mask coefficients of a level**, uniform and independent: for each seed index
from `0` to `ω_i`, one cell for each lane in increasing lane order, then `σ_0, ..., σ_(ℓ_i)`. -/
def sampleLaneRandomness {A : Type} (level : Level) (draw : Rpm.Coins A) :
    Rpm.Coins (Prover.LaneRandomness A) := do
  let cells ← draws level.seedLen (draws (2 ^ level.fold) draw)
  let sigma ← draws (level.fold + 1) (draws level.maskLen draw)
  let seeds := (List.range (2 ^ level.fold)).map fun u ↦ cells.filterMap (·[u]?)
  return ⟨seeds, sigma⟩

/-- **The coins of `commit`**, in `K`: the seeds and the mask coefficients of level `0`. With no
level the two lists are empty. -/
def sampleCommitRandomness (shape : Shape) : Rpm.Coins (Prover.LaneRandomness K) :=
  match ladder shape.n shape.logInvRate with
  | some (first :: _) => sampleLaneRandomness first uniformWord
  | _ => pure ⟨[], []⟩

/-- **The coins of `prove`**, in `E`: for each code switch in order, the pad, the seeds and the mask
coefficients of the next level, and the mask lane `g` if the next level is the last. -/
def sampleProveRandomness (shape : Shape) : Rpm.Coins (List Prover.SwitchRandomness) :=
  let levels := (ladder shape.n shape.logInvRate).getD []
  (levels.zip levels.tail).zipIdx.mapM fun ((level, next), i) ↦ do
    let pad ← draws level.padLen uniformElement
    let nextRandomness ← sampleLaneRandomness next uniformElement
    let baseCaseMask ← if i + 2 = levels.length then draws next.laneLen uniformElement
      else pure []
    return ⟨pad, nextRandomness, baseCaseMask⟩

/-- **The nonce candidates of a grind**, as many as leanVM's honest prover tries. -/
def proverFuel : Nat := 2 ^ 25

/-- **The honest opening** of `words` at a shape, over `π`: commit with fresh coins, hand the
commitment to `choosePoint`, open at the point it returns with fresh coins. None if `commit` or
`prove` gives none. -/
def honestOpening (shape : Shape) (words : Vector K (2 ^ shape.n))
    (choosePoint : Commitment → Rpm.Comp (Vector E shape.n)) :
    Rpm.Comp (Option (Commitment × PcsClaim shape.n × Proof)) := do
  let randomness ← Rpm.liftCoins (sampleCommitRandomness shape)
  match ← Prover.commit Rpm.queryPermutation shape words randomness with
  | none => pure none
  | some committed =>
    let point ← choosePoint committed.commitment
    let coins ← Rpm.liftCoins (sampleProveRandomness shape)
    match ← Prover.prove Rpm.queryPermutation committed point coins proverFuel with
    | none => pure none
    | some proof => pure (some (committed.commitment, committed.claimAt point, proof))

/-! ## Completeness -/

/-- **A completeness choice**: a shape, the words, and how to choose the point from the
commitment. -/
structure CompletenessChoice where
  shape : Shape
  words : Vector K (2 ^ shape.n)
  choosePoint : Commitment → Rpm.Comp (Vector E shape.n)

/-- A completeness adversary in the random-permutation model: a computation of the model that
outputs its choice. -/
abbrev CompletenessAdversary : Type := Rpm.Comp CompletenessChoice

/-- **A completeness adversary makes at most `Q` calls of `π` and `π⁻¹` on every path**, in its
choice and in its choice of the point together (`Rpm.Free.QueryCostWithin`). -/
def CompletenessAdversary.CallsAtMost (adversary : CompletenessAdversary) (Q : Nat) : Prop :=
  adversary.QueryCostWithin Rpm.permutationCallCost Q fun choice rest ↦
    ∀ commitment, (choice.choosePoint commitment).QueryCostAtMost Rpm.permutationCallCost rest

/-- **The completeness experiment**: the adversary's choice, then the honest opening
(`honestOpening`), then the verifier over the same `π` on its proof; false if no proof was made.
The outcome is whether the shape is valid, and the verdict. -/
def completenessExperiment (adversary : CompletenessAdversary) : Rpm.Comp (Bool × Bool) := do
  let choice ← adversary
  let accepted ← match ← honestOpening choice.shape choice.words choice.choosePoint with
    | none => pure false
    | some (commitment, claim, proof) =>
      verifyWith Rpm.queryPermutation choice.shape commitment claim proof
  return (decide choice.shape.Valid, accepted)

/-- **The completeness bound** for `Q` calls of `π` and `π⁻¹`: `2^-188` for each call of the
adversary and each of the at most `2^52` of the honest prover and the verifier, which covers a code
switch whose pad weights are all zero (`2^-192` for each code switch) and a proof of work whose
`2^25` nonces all fail, and `(Q + 2^82)² · 2^-508` for building Keccak-256 and Keccak-f[1600] from
one permutation: `(Q + 2^52) / 2^188 + (Q + 2^82)² / 2^508`. -/
def completenessBound (Q : Nat) : Rat :=
  ((Q : Rat) + 2 ^ 52) / 2 ^ 188 + ((Q : Rat) + 2 ^ 82) ^ 2 / 2 ^ 508

/-- **Completeness in the random-permutation model**: an adversary of at most `Q` calls of `π` and
`π⁻¹` on every path (`CompletenessAdversary.CallsAtMost`, its coins free) chooses a shape, the words
and, from the commitment, the point; against the lazily sampled permutation, the shape is valid
and yet the honest prover's opening is rejected, or none is made, with probability at most
`completenessBound Q`. -/
def Completeness : Prop :=
  ∀ (adversary : CompletenessAdversary) (Q : Nat), adversary.CallsAtMost Q →
    Rpm.Pr (Rpm.run (completenessExperiment adversary))
        (fun outcome ↦ outcome.1 = true ∧ outcome.2 = false) ≤
      completenessBound Q

end LeanPcs

end
