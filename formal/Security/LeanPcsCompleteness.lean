module

public import Spec.Schemes.LeanPcsProver
public import Security.Probability

/-!
# leanPCS: completeness

The end statements on leanPCS's honest prover (`Spec/Schemes/LeanPcsProver.lean`) in the
random-permutation model (`Probability.lean`): `LeanPcs.Completeness` and, for the zero-knowledge
layout, `LeanPcs.ZkCompleteness`. The honest prover commits to words and opens at a point an
adversary chooses after seeing the commitment, and the verifier accepts the proof, except with the
bound's probability. In the zero-knowledge layout the prover's coins are uniform, and the bound
counts the cases in which it gives no opening.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-! ## The honest prover -/

/-- **The nonce candidates of a grind**, as many as leanVM's honest prover tries. -/
def proverFuel : Nat := 2 ^ 25

/-- **The honest opening** of `words` at a shape, over `π`: commit, hand the commitment to
`choosePoint`, open at the point it returns. None if `commit` or `prove` gives none. -/
def honestOpening (shape : Shape) (words : Vector K (2 ^ shape.n))
    (choosePoint : Commitment → Rpm.Comp (Vector E shape.n)) :
    Rpm.Comp (Option (Commitment × PcsClaim shape.n × Proof)) := do
  match ← Prover.commit Rpm.queryPermutation shape words with
  | none => pure none
  | some committed =>
    let point ← choosePoint committed.commitment
    match ← Prover.prove Rpm.queryPermutation committed point proverFuel with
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
adversary and each of the at most `2^52` of the honest prover and the verifier, which covers a
proof of work whose `2^25` nonces all fail, and `(Q + 2^82)² · 2^-508` for building Keccak-256,
SHAKE256-320 and Keccak-f[1600] from one permutation:
`(Q + 2^52) / 2^188 + (Q + 2^82)² / 2^508`. -/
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

/-! ## The zero-knowledge layout: the prover's coins -/

/-- A uniform word of `K`, from one coin with `2^64` answers. -/
def uniformWord : Rpm.Coins K := (fun i ↦ K.ofBits i.val) <$> Rpm.coin (2 ^ 64 - 1)

/-- `count` draws, in order. -/
def draws {A : Type} (count : Nat) (draw : Rpm.Coins A) : Rpm.Coins (List A) :=
  (List.replicate count draw).mapM id

/-- A table of `2^m` uniform words of `K`, drawn in order. -/
def uniformTable (m : Nat) : Rpm.Coins (Vector K (2 ^ m)) :=
  (fun words ↦ Vector.ofFn fun i ↦ words.getD i.val 0) <$> draws (2 ^ m) uniformWord

/-- **The commitments the honest prover tries** in the zero-knowledge layout before it gives up:
each is refused with probability at most `2^-123`. -/
def zkAttempts : Nat := 2

/-- **The data size and the rate exponent admit the zero-knowledge layout**: the table of
`2^(n+2)` words has a valid shape and at least `2^Zk.minVariables` words. -/
def ZkValid (n logInvRate : Nat) : Prop :=
  Shape.Valid ⟨n + 2, logInvRate⟩ ∧ Zk.minVariables ≤ n + 2

instance {n logInvRate : Nat} : Decidable (ZkValid n logInvRate) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- **The honest opening in the zero-knowledge layout** of `data` at a rate exponent, over `π`:
commit with `zkAttempts` fresh tables of uniform words (`Prover.Zk.commit`), hand the commitment to
`choosePoint`, open at the data point it returns (`Prover.Zk.prove`). None if the commitment or the
opening gives none. The claim is on the table, at `Zk.point`. -/
def zkHonestOpening {n : Nat} (logInvRate : Nat) (data : Vector K (2 ^ n))
    (choosePoint : Commitment → Rpm.Comp (Vector E n)) :
    Rpm.Comp (Option (Commitment × PcsClaim (n + 2) × Proof)) := do
  let masks ← Rpm.liftCoins (draws zkAttempts (uniformTable (n + 2)))
  match ← Prover.Zk.commit Rpm.queryPermutation logInvRate data masks with
  | none => pure none
  | some committed =>
    let p ← choosePoint committed.commitment
    match ← Prover.Zk.prove Rpm.queryPermutation committed p proverFuel with
    | none => pure none
    | some proof => pure (some (committed.commitment, committed.claimAt (Zk.point p), proof))

/-! ## Completeness in the zero-knowledge layout -/

/-- **A completeness choice in the zero-knowledge layout**: the number of variables of the data,
a rate exponent, the data, and how to choose the data point from the commitment. -/
structure ZkCompletenessChoice where
  n : Nat
  logInvRate : Nat
  data : Vector K (2 ^ n)
  choosePoint : Commitment → Rpm.Comp (Vector E n)

/-- A completeness adversary in the zero-knowledge layout. -/
abbrev ZkCompletenessAdversary : Type := Rpm.Comp ZkCompletenessChoice

/-- **The adversary makes at most `Q` calls of `π` and `π⁻¹` on every path**, in its choice and
in its choice of the point together. -/
def ZkCompletenessAdversary.CallsAtMost (adversary : ZkCompletenessAdversary) (Q : Nat) : Prop :=
  adversary.QueryCostWithin Rpm.permutationCallCost Q fun choice rest ↦
    ∀ commitment, (choice.choosePoint commitment).QueryCostAtMost Rpm.permutationCallCost rest

/-- **What the experiment in the zero-knowledge layout outputs**: whether the layout is admitted,
whether the chosen point hides the data, whether the verifier accepted the opening, and whether
the accepted claim is the value of the data at the chosen point. -/
structure ZkCompletenessOutcome where
  valid : Bool
  hides : Bool
  accepted : Bool
  claimsData : Bool

/-- **The completeness experiment in the zero-knowledge layout**: the adversary's choice, the
honest opening with the point recorded (`zkHonestOpening`), then the verifier over the same `π`
on the claim on the table, at the shape of the table. -/
def zkCompletenessExperiment (adversary : ZkCompletenessAdversary) :
    Rpm.Comp ZkCompletenessOutcome := do
  let choice ← adversary
  let shape : Shape := ⟨choice.n + 2, choice.logInvRate⟩
  let masks ← Rpm.liftCoins (draws zkAttempts (uniformTable (choice.n + 2)))
  let valid := decide (ZkValid choice.n choice.logInvRate)
  match ← Prover.Zk.commit Rpm.queryPermutation choice.logInvRate choice.data masks with
  | none => return ⟨valid, true, false, false⟩
  | some committed =>
    let p ← choice.choosePoint committed.commitment
    let claim := committed.claimAt (Zk.point p)
    let claimsData :=
      decide (claim.value = multilinearEval (choice.data.toList.map ofK) p.toList)
    match ← Prover.Zk.prove Rpm.queryPermutation committed p proverFuel with
    | none => return ⟨valid, Zk.hides p, false, claimsData⟩
    | some proof =>
      let accepted ← verifyWith Rpm.queryPermutation shape committed.commitment claim proof
      return ⟨valid, Zk.hides p, accepted, claimsData⟩

/-- **The completeness bound in the zero-knowledge layout** for `Q` calls of `π` and `π⁻¹`:
`completenessBound Q`, and `2^-120` for the commitments and the opening that the prover refuses
(a coordinate of the out-of-domain point or of a fold challenge of level `0` in `K`). -/
def zkCompletenessBound (Q : Nat) : Rat :=
  completenessBound Q + 1 / 2 ^ 120

/-- **Completeness in the zero-knowledge layout**: an adversary of at most `Q` calls of `π` and
`π⁻¹` on every path chooses the data and, from the commitment, the data point; against the lazily
sampled permutation, the layout is admitted and the point hides the data, and yet no opening is
made, or it is rejected, or its claim is not the value of the data at the point, with probability
at most `zkCompletenessBound Q`. -/
def ZkCompleteness : Prop :=
  ∀ (adversary : ZkCompletenessAdversary) (Q : Nat), adversary.CallsAtMost Q →
    Rpm.Pr (Rpm.run (zkCompletenessExperiment adversary))
        (fun outcome ↦ outcome.valid = true ∧ outcome.hides = true ∧
          ¬ (outcome.accepted = true ∧ outcome.claimsData = true)) ≤
      zkCompletenessBound Q

end LeanPcs

end
