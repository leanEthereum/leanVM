module

public import Spec.Schemes.LeanPcsProver
public import Security.Probability

/-!
# leanPCS

Everything that is proved of leanPCS, in the random-permutation model (`Probability.lean`): the end
statements are the fields of `Security.LeanPcsTheorems`, at the end of the file.

* **Extraction** (`LeanPcs.Extraction`), on the verifier (`Spec/Schemes/LeanPcsVerifier.lean`): the
  commitment binds a polynomial. Its definitions name no honest prover.
* **Completeness** (`LeanPcs.Completeness`, and `LeanPcs.ZkCompleteness` in the zero-knowledge
  layout), on the honest prover (`Spec/Schemes/LeanPcsProver.lean`).
* **Zero knowledge** (`LeanPcs.ZeroKnowledge`), on the honest prover in the zero-knowledge layout.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-! ## Extraction

The rate exponent is fixed before the game, as the claim's bytes do not hold it (`verifyBytesWith`).
An adversary commits, then opens its commitment at a point it chooses afterwards. A straight-line
extractor reads the commitment and the queries the adversary asked before committing, and outputs
words. Except with the bound's probability, every opening the verifier accepts is a claim that holds
of these words. The words are fixed before the point is chosen, so the statement says the
commitment binds a polynomial; a claim alone, with no such order, holds of some words whatever its
point and value. -/

/-- **A claim holds of the words** if the multilinear extension of the words at the point is the
value, the word of index `t` at the bits of `t`, bit `0` first. -/
def PcsClaim.Holds {n : Nat} (claim : PcsClaim n) (words : Vector K (2 ^ n)) : Prop :=
  multilinearEval (words.toList.map ofK) claim.point.toList = claim.value

/-- **An adversary's commitment**: the number of variables `n` and a commitment, and its opening
phase, a computation of the model that outputs a claim on the commitment and a proof. -/
structure CommitmentAndOpening where
  n : Nat
  commitment : Commitment
  opening : Rpm.Comp (PcsClaim n × Proof)

/-- **An adversary against extraction**: a computation of the model (coins, `π` and `π⁻¹`) that
commits, its output the commitment and the opening phase. -/
abbrev ExtractionAdversary : Type := Rpm.Comp CommitmentAndOpening

/-- **An extraction adversary makes at most `Q` calls of `π` and `π⁻¹` on every path**, before and
after it commits together (`Rpm.Free.QueryCostWithin`). -/
def ExtractionAdversary.CallsAtMost (adversary : ExtractionAdversary) (Q : Nat) : Prop :=
  adversary.QueryCostWithin Rpm.permutationCallCost Q fun output rest ↦
    output.opening.QueryCostAtMost Rpm.permutationCallCost rest

/-- **What the extraction experiment outputs**: the shape, the commitment, the queries asked before
committing, the claim, the proof and the verdict. -/
structure ExtractionOutcome where
  shape : Shape
  commitment : Commitment
  /-- The queries the adversary asked before it committed, and their answers (`Rpm.Log`). -/
  commitLog : Rpm.Log
  claim : PcsClaim shape.n
  proof : Proof
  /-- The verifier accepted the opening. -/
  accepted : Bool

/-- **The extraction experiment** at the rate exponent `logInvRate`: the adversary until it commits,
each of its queries recorded (`Rpm.recordQuery`) from an empty log; then its opening phase; then
the verifier over `π` (`Rpm.queryPermutation`) on the opening, at the shape of the adversary's `n`
and `logInvRate`. -/
def extractionExperiment (logInvRate : Nat) (adversary : ExtractionAdversary) :
    Rpm.Comp ExtractionOutcome := do
  let (output, commitLog) ← (adversary.interp Rpm.recordQuery).run []
  let (claim, proof) ← output.opening
  let shape : Shape := ⟨output.n, logInvRate⟩
  let accepted ← verifyWith Rpm.queryPermutation shape output.commitment claim proof
  return ⟨shape, output.commitment, commitLog, claim, proof, accepted⟩

/-- **A straight-line extractor**: from a shape, a commitment and the queries asked before it was
output (`Rpm.Log`), the `2^n` committed words, or none. It reads neither the claim nor the proof,
and neither queries `π` nor runs the adversary again. -/
abbrev CommitmentExtractor : Type :=
  (shape : Shape) → Commitment → Rpm.Log → Option (Vector K (2 ^ shape.n))

/-- **The adversary breaks extraction**: the verifier accepts its opening, and the claim does not
hold of the words the extractor extracts from the commitment and the commit log (no words, `none`,
is a break). -/
def BreaksExtraction (extractor : CommitmentExtractor) (outcome : ExtractionOutcome) : Prop :=
  outcome.accepted ∧ ¬ ∃ words, extractor outcome.shape outcome.commitment outcome.commitLog =
    some words ∧ outcome.claim.Holds words

/-- **The extraction bound** for `Q` calls of `π` and `π⁻¹`: `2^-160` for each call of the adversary
and each of the at most `2^15` of the verifier, and a quadratic term:
`(Q + 2^15) / 2^160 + (Q + 2^15)² / 2^319`. -/
def extractionBound (Q : Nat) : Rat :=
  ((Q : Rat) + 2 ^ 15) / 2 ^ 160 + ((Q : Rat) + 2 ^ 15) ^ 2 / 2 ^ 319

/-- **Extraction in the random-permutation model**, for the extractor `extractor`: at every rate
exponent, an adversary of at most `Q` calls of `π` and `π⁻¹` on every path
(`ExtractionAdversary.CallsAtMost`, its coins free) breaks extraction, against the lazily sampled
permutation, with probability at most `extractionBound Q`. -/
def Extraction (extractor : CommitmentExtractor) : Prop :=
  ∀ (logInvRate : Nat) (adversary : ExtractionAdversary) (Q : Nat), adversary.CallsAtMost Q →
    Rpm.Pr (Rpm.run (extractionExperiment logInvRate adversary)) (BreaksExtraction extractor) ≤
      extractionBound Q

/-! ## Completeness

The honest prover commits to words and opens at a point an adversary chooses after seeing the
commitment, and the verifier accepts the proof, except with the bound's probability. In the
zero-knowledge layout the prover's coins are uniform, and the bound counts the cases in which it
gives no opening. -/

/-! ### The honest prover -/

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

/-! ### Completeness -/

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

/-! ### The zero-knowledge layout: the prover's coins -/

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

/-! ### Completeness in the zero-knowledge layout -/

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

/-! ## Zero knowledge

A distinguisher chooses the data, sees the honest commitment to it in the layout, chooses a data
point, sees the honest opening there, and outputs a bit; it queries `π` and `π⁻¹` throughout. In
the ideal world a simulator answers every one of its calls of `π` and `π⁻¹`, and makes the
commitment and the proof without the data: it is given the size of the data, the rate exponent,
the point and the claim's value, which the data fixes. The two worlds' probabilities of the bit
`true` differ by at most the bound. The statement covers one opening of a commitment. -/

/-! ### The distinguisher -/

/-- **A distinguisher's choice**: the number of variables of the data, a rate exponent and the
data; from the commitment, the data point and how to decide from the opening, `none` when the
honest prover made no proof. -/
structure ZeroKnowledgeChoice where
  n : Nat
  logInvRate : Nat
  data : Vector K (2 ^ n)
  choosePoint : Commitment → Rpm.Comp (Vector E n × (Option Proof → Rpm.Comp Bool))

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

/-! ### The real world -/

/-- **The real world**: the distinguisher's choice; if the layout is admitted (`ZkValid`), the
honest commitment to the data with fresh uniform tables (`Prover.Zk.commit`), the distinguisher's
point, the honest opening there (`Prover.Zk.prove`), and the distinguisher's bit, all over `π`
(`Rpm.queryPermutation`). False if the layout is not admitted or no commitment is made. -/
def realWorld (distinguisher : ZeroKnowledgeDistinguisher) : Rpm.Comp Bool := do
  let choice ← distinguisher
  if ZkValid choice.n choice.logInvRate then
    let masks ← Rpm.liftCoins (draws zkAttempts (uniformTable (choice.n + 2)))
    match ← Prover.Zk.commit Rpm.queryPermutation choice.logInvRate choice.data masks with
    | none => pure false
    | some committed =>
      let (p, decide) ← choice.choosePoint committed.commitment
      decide (← Prover.Zk.prove Rpm.queryPermutation committed p proverFuel)
  else
    pure false

/-! ### The ideal world -/

/-- **A simulator**: its state, from `start`; how it answers a call of `π` or `π⁻¹`; the
commitment to data of `2^n` words at a rate exponent; and the opening proof of the claim that the
data takes a value at a point, or none. Each step flips coins and updates the state. It never sees
the data. -/
structure Simulator where
  State : Type
  start : State
  answer : State → Rpm.PermutationQuery → Rpm.Coins (KeccakState × State)
  commit : State → (n logInvRate : Nat) → Rpm.Coins (Commitment × State)
  prove : State → (n logInvRate : Nat) → Commitment → Vector E n → E →
    Rpm.Coins (Option Proof × State)

/-- The ideal world's queries: a coin flipped, a call of `π` or `π⁻¹` answered by the simulator. -/
def Simulator.handle (simulator : Simulator) :
    (q : Rpm.Query) → StateT simulator.State Rpm.Coins q.Answer
  | .coin n => StateT.lift (Rpm.coin n)
  | .permutation q => fun state ↦ simulator.answer state q

/-- **The ideal world**: the distinguisher's choice, its calls of `π` and `π⁻¹` answered by the
simulator; if the layout is admitted, the simulator's commitment, the distinguisher's point, the
simulator's proof of the claim of the data's value there, and the distinguisher's bit. False if
the layout is not admitted. -/
def idealWorld (simulator : Simulator) (distinguisher : ZeroKnowledgeDistinguisher) :
    Rpm.Coins Bool :=
  let run : StateT simulator.State Rpm.Coins Bool := do
    let choice ← distinguisher.interp simulator.handle
    if ZkValid choice.n choice.logInvRate then
      let commitment ← fun state ↦ simulator.commit state choice.n choice.logInvRate
      let (p, decide) ← (choice.choosePoint commitment).interp simulator.handle
      let value := multilinearEval (choice.data.toList.map ofK) p.toList
      let proof ← fun state ↦
        simulator.prove state choice.n choice.logInvRate commitment p value
      (decide proof).interp simulator.handle
    else
      pure false
  run.run' simulator.start

/-! ### Zero knowledge -/

/-- **The zero-knowledge bound** for `Q` calls of `π` and `π⁻¹`: `2^-189` for each call of the
distinguisher, `2^-154` whatever it calls, and `(Q + 2^82)² · 2^-508` for building Keccak-256,
SHAKE256-320 and Keccak-f[1600] from one permutation:
`(Q + 2^35) / 2^189 + (Q + 2^82)² / 2^508`. -/
def zeroKnowledgeBound (Q : Nat) : Rat :=
  ((Q : Rat) + 2 ^ 35) / 2 ^ 189 + ((Q : Rat) + 2 ^ 82) ^ 2 / 2 ^ 508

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

/-! ## The end theorems -/

namespace Security

/-- **leanPCS's end theorems**, for its commitment extractor and its zero-knowledge simulator, two
Lean functions, not cost-machine programs. -/
structure LeanPcsTheorems (extractor : LeanPcs.CommitmentExtractor)
    (simulator : LeanPcs.Simulator) : Prop where
  /-- The commitment binds the words the extractor reads from the commit log. -/
  extraction : LeanPcs.Extraction extractor
  /-- The honest prover's openings are accepted. -/
  completeness : LeanPcs.Completeness
  /-- In the zero-knowledge layout, the honest prover's opening at a point that hides the data
  is made and accepted, and claims the value of the data. -/
  zkCompleteness : LeanPcs.ZkCompleteness
  /-- In the zero-knowledge layout, the honest prover's commitment and opening are simulated
  from the data's size, the point and the claim's value. -/
  zeroKnowledge : LeanPcs.ZeroKnowledge simulator

end Security

end
