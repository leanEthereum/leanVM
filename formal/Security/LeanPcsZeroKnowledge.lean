module

public import Security.LeanPcsCompleteness

/-!
# leanPCS: zero knowledge

The end statement on the zero knowledge of leanPCS's honest prover (`Spec/Schemes/LeanPcsProver.lean`)
in the random-permutation model (`Probability.lean`), `LeanPcs.ZeroKnowledge`.

A distinguisher chooses a shape and `2^n` words, sees the honest commitment to them, chooses a
point, sees the honest opening there, and outputs a bit; it queries `π` and `π⁻¹` throughout. In the
ideal world a simulator answers every one of its calls of `π` and `π⁻¹`, and makes the commitment's
root and the proof without the words: it is given the shape, the commitment's two values and the
claim's value, which the words fix. The out-of-domain points are computed from the root over the
simulator's `π`: the distinguisher can compute them too, so they must look uniform, as in the real
world. The two worlds' probabilities of the bit `true` differ by at most the bound. The statement
covers one opening of a commitment.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-! ## The distinguisher -/

/-- **A distinguisher's choice**: a shape and the words; from the commitment, the point and how to
decide from the opening, `none` when the honest prover made no proof. -/
structure ZeroKnowledgeChoice where
  shape : Shape
  words : Vector K (2 ^ shape.n)
  choosePoint : Commitment → Rpm.Comp (Vector E shape.n × (Option Proof → Rpm.Comp Bool))

/-- A distinguisher in the random-permutation model: a computation of the model that outputs its
choice. -/
abbrev ZeroKnowledgeDistinguisher : Type := Rpm.Comp ZeroKnowledgeChoice

/-- **The distinguisher makes at most `Q` calls of `π` and `π⁻¹` on every path**, over its three
phases together: its choice, the choice of the point, and the decision. -/
def ZeroKnowledgeDistinguisher.CallsAtMost (distinguisher : ZeroKnowledgeDistinguisher)
    (Q : Nat) : Prop :=
  distinguisher.QueryCostWithin Rpm.permutationCallCost Q fun choice rest ↦
    ∀ commitment, (choice.choosePoint commitment).QueryCostWithin Rpm.permutationCallCost rest
      fun (_, decide) left ↦ ∀ proof, (decide proof).QueryCostAtMost Rpm.permutationCallCost left

/-! ## The real world -/

/-- **The real world**: the distinguisher's choice; for a valid shape, the honest commitment to the
words with fresh coins, the distinguisher's point, the honest opening there with fresh coins, and
the distinguisher's bit, all over `π` (`Rpm.queryPermutation`). False for an invalid shape. -/
def realWorld (distinguisher : ZeroKnowledgeDistinguisher) : Rpm.Comp Bool := do
  let choice ← distinguisher
  if choice.shape.Valid then
    let randomness ← Rpm.liftCoins (sampleCommitRandomness choice.shape)
    match ← Prover.commit Rpm.queryPermutation choice.shape choice.words randomness with
    | none => pure false
    | some committed =>
      let (point, decide) ← choice.choosePoint committed.commitment
      let coins ← Rpm.liftCoins (sampleProveRandomness choice.shape)
      decide (← Prover.prove Rpm.queryPermutation committed point coins proverFuel)
  else
    pure false

/-! ## The ideal world -/

/-- **A simulator**: its state, from `start`; how it answers a call of `π` or `π⁻¹`; the root of a
commitment at a shape; and the opening proof of a claim on a commitment, or none. Each step flips
coins and updates the state. It never sees the words. -/
structure Simulator where
  State : Type
  start : State
  answer : State → Rpm.PermutationQuery → Rpm.Coins (KeccakState × State)
  commit : State → Shape → Rpm.Coins (Digest256 × State)
  prove : State → (shape : Shape) → Commitment → PcsClaim shape.n → Rpm.Coins (Option Proof × State)

/-- The ideal world's queries: a coin flipped, a call of `π` or `π⁻¹` answered by the simulator. -/
def Simulator.handle (simulator : Simulator) :
    (q : Rpm.Query) → StateT simulator.State Rpm.Coins q.Answer
  | .coin n => StateT.lift (Rpm.coin n)
  | .permutation q => fun state ↦ simulator.answer state q

/-- `π` as the simulator answers it. -/
def Simulator.permutation (simulator : Simulator) (x : KeccakState) :
    StateT simulator.State Rpm.Coins KeccakState :=
  fun state ↦ simulator.answer state (.forward x)

/-- **The ideal world**: the distinguisher's choice, its calls of `π` and `π⁻¹` answered by the
simulator; for a valid shape, the simulator's root, the commitment of that root with the values
of the words' multilinear extension `f` at its out-of-domain points (`oodPointsWith`, over the
simulator's `π`), the distinguisher's point, the simulator's proof of the claim of `f`'s value
there, and the distinguisher's bit. False for an invalid shape: a valid shape has levels, so the
real world's `commit` gives none only for an invalid one. -/
def idealWorld (simulator : Simulator) (distinguisher : ZeroKnowledgeDistinguisher) :
    Rpm.Coins Bool :=
  let run : StateT simulator.State Rpm.Coins Bool := do
    let choice ← distinguisher.interp simulator.handle
    if choice.shape.Valid then
      let root ← fun state ↦ simulator.commit state choice.shape
      let oodPoints ← oodPointsWith simulator.permutation choice.shape root
      let table := choice.words.toList.map ofK
      let commitment : Commitment :=
        ⟨root, (multilinearEval table oodPoints.1, multilinearEval table oodPoints.2)⟩
      let (point, decide) ← (choice.choosePoint commitment).interp simulator.handle
      let claim : PcsClaim choice.shape.n := ⟨point, multilinearEval table point.toList⟩
      let proof ← fun state ↦ simulator.prove state choice.shape commitment claim
      (decide proof).interp simulator.handle
    else
      pure false
  run.run' simulator.start

/-! ## Zero knowledge -/

/-- **The zero-knowledge bound** for `Q` calls of `π` and `π⁻¹`: `2^-128` for each call of the
distinguisher and each of the at most `2^52` calls of the honest prover, and `(Q + 2^82)² · 2^-508`
for building Keccak-256 and Keccak-f[1600] from one permutation:
`(Q + 2^52) / 2^128 + (Q + 2^82)² / 2^508`. -/
def zeroKnowledgeBound (Q : Nat) : Rat :=
  ((Q : Rat) + 2 ^ 52) / 2 ^ 128 + ((Q : Rat) + 2 ^ 82) ^ 2 / 2 ^ 508

/-- **Zero knowledge in the random-permutation model**, for the simulator `simulator`: for a
distinguisher of at most `Q` calls of `π` and `π⁻¹` on every path (`CallsAtMost`, its coins free),
the probabilities that it outputs `true` in the real world, against the lazily sampled permutation,
and in the ideal world differ by at most `zeroKnowledgeBound Q`. -/
def ZeroKnowledge (simulator : Simulator) : Prop :=
  ∀ (distinguisher : ZeroKnowledgeDistinguisher) (Q : Nat),
    distinguisher.CallsAtMost Q →
    Rpm.Pr (Rpm.run (realWorld distinguisher)) (· = true) -
        Rpm.Pr (idealWorld simulator distinguisher) (· = true) ≤ zeroKnowledgeBound Q ∧
      Rpm.Pr (idealWorld simulator distinguisher) (· = true) -
        Rpm.Pr (Rpm.run (realWorld distinguisher)) (· = true) ≤ zeroKnowledgeBound Q

end LeanPcs

end
