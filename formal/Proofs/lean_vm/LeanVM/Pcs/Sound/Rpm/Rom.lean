module

public import LeanVM.Pcs.Sound.Rpm.Transfer
public import LeanVM.Pcs.Sound.OodBind
import LeanVM.Protocol.Rpm.RomRelabel
import VCVio.EvalDist.Monad.Basic

/-!
# leanPCS's extraction in the random-oracle model, the commit phase kept

`detRun_le_romCommit` bounds the random-permutation experiment by the random-oracle game of the
transfer, which still flips the indifferentiability simulator's coins. Here the coins are removed
phase by phase, as `exists_det_twoPhase` does in the random-permutation model, and the game is
put in the form the out-of-domain bounds read (`LeanPcs.commitExperiment`,
`Pcs/Sound/OodBind.lean`): a deterministic commit phase `A₁` against the two random oracles over
one ordered log, then the opening phase `romOpening` and the verifier, recording the length `k` of
the log at the commitment.

* The commit phase's output (`RomCommit`) holds `n`, the commitment, the commit transcript and the
  deterministic opening, so the commitment is fixed when the commit phase ends.
* The event carries what the extractor reads: the Keccak-256 evaluations of the commit transcript
  are the hash answers of the log's first `k` entries (`lookH (ℓ.take k)`), the form
  `extract_of_static` asks for (`commitEvals_transcriptOfVcv` reads the statement's commit log
  this way).

`detRun_le_commitExperiment` concludes, at the cost `rpmError (Q + 2^14)` of the transfer.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv

/-! ## The commit phase's output -/

/-- **A deterministic commit phase's output** in the random-oracle model: `n`, the commitment,
the commit transcript and the opening, a computation of the two calls of at most `Q` queries. -/
structure RomCommit (Q : Nat) where
  n : Nat
  commitment : Commitment
  transcript : PermutationTranscript
  opening : OracleComp KeccakCalls (PcsClaim n × Proof)
  bound : opening.IsTotalQueryBound Q

/-- The opening phase of a commit phase's output: its opening, read as the verifier's input at the
rate exponent `logInvRate`. -/
def romOpening (logInvRate : Nat) {Q : Nat} (c : RomCommit Q) :
    OracleComp KeccakCalls ExtractionInput :=
  (fun r ↦ ⟨⟨c.n, logInvRate⟩, c.commitment, c.transcript, r.1, r.2⟩) <$> c.opening

/-- **What the extractor reads is the log's prefix at the commitment**: the Keccak-256 evaluations
of the commit transcript are the hash answers of the log's first `k` entries. -/
def CommitPrefix {Q : Nat} (c : RomCommit Q) (k : Nat) (ℓ : Rom.Log) : Prop :=
  lookupEvaluation (keccakEvaluationsOfTranscript c.transcript) = Rom.lookH (ℓ.take k)

/-! ## The game with coins, on lanes -/

/-- The commit phase of the transfer's random-oracle adversary, on lanes, with coins. -/
noncomputable def romCommitPhase (A : ExtractionAdversaryDet) :
    OracleComp CSpec ((CommitmentAndOpeningDet × PermutationTranscript) × KSim) :=
  simulateQ ofRHF ((simulateQ (Common.advImpl2 Common.keccakPadding) (advRG A)).run
    (Common.SimState.init Common.KState.zero))

/-- The opening phase of the transfer's random-oracle adversary, on lanes, with coins, from the
commit phase's output `x` and the simulator's state `σ`. -/
noncomputable def romOpenPhase (x : CommitmentAndOpeningDet × PermutationTranscript) (σ : KSim) :
    OracleComp CSpec (PcsClaim x.1.n × Proof) :=
  simulateQ ofRHF (Prod.fst <$> (simulateQ (Common.advImpl2 Common.keccakPadding)
    ((simulateQ logRel x.1.opening).run x.2)).run' σ)

/-- The verifier's input from the commit phase's output and the opening. -/
def buildInput (logInvRate : Nat) (x : CommitmentAndOpeningDet × PermutationTranscript)
    (r : PcsClaim x.1.n × Proof) : ExtractionInput :=
  ⟨⟨x.1.n, logInvRate⟩, x.1.commitment, x.2, r.1, r.2⟩

/-- What follows the opening in the random-oracle game: the verifier from the cache `c'`, and the
cache `c` at the commitment kept. -/
noncomputable def romVerify (logInvRate n : Nat) (commitment : Commitment)
    (T : PermutationTranscript) (c : KeccakCalls.QueryCache) (r : PcsClaim n × Proof)
    (c' : KeccakCalls.QueryCache) : ProbComp ((ExtractionInput × Bool) × KeccakCalls.QueryCache) :=
  (fun v ↦ ((⟨⟨n, logInvRate⟩, commitment, T, r.1, r.2⟩, v), c)) <$>
    (simulateQ KeccakCalls.randomOracle (pcsV ⟨⟨n, logInvRate⟩, commitment, T, r.1, r.2⟩)).run' c'

/-- **The random-oracle game with coins**: the commit phase, then the opening, then the verifier,
the cache at the commitment kept. -/
noncomputable def romGameCoins (logInvRate : Nat) (A : ExtractionAdversaryDet) :
    ProbComp ((ExtractionInput × Bool) × KeccakCalls.QueryCache) :=
  (simulateQ KeccakCalls.romImpl (romCommitPhase A)).run ∅ >>= fun p ↦
    (simulateQ KeccakCalls.romImpl (romOpenPhase p.1.1 p.1.2)).run p.2 >>= fun q ↦
      romVerify logInvRate p.1.1.1.n p.1.1.1.commitment p.1.1.2 p.2 q.1 q.2

/-! ## The game with coins is the transfer's -/

/-- **The transfer's random-oracle game is the game with coins on lanes**, for every event of the
verifier's input and verdict. -/
theorem romGameCoins_eq (logInvRate : Nat) (A : ExtractionAdversaryDet)
    (E : ExtractionInput × Bool → Prop) :
    Pr{let z ← commitRom A >>= fun y ↦ openRom logInvRate y.1.1 y.1.2 y.2}[E z] =
      Pr{let z ← romGameCoins logInvRate A}[E z.1] := by
  sorry

/-- **What the extractor reads in the game with coins**: at the end of the commit phase, the
Keccak-256 evaluations of the commit transcript are the cache's hash answers. -/
theorem commitPrefix_coins (A : ExtractionAdversaryDet)
    {p : ((CommitmentAndOpeningDet × PermutationTranscript) × KSim) × KeccakCalls.QueryCache}
    (hp : p ∈ support ((simulateQ KeccakCalls.romImpl (romCommitPhase A)).run ∅)) :
    lookupEvaluation (keccakEvaluationsOfTranscript p.1.1.2) = fun m ↦ p.2 (.inl m) := by
  sorry

/-- The game with coins makes at most the adversary's queries over both phases. -/
theorem romPhases_cost (logInvRate : Nat) {A : ExtractionAdversaryDet} {Q : Nat}
    (hA : A.CallsAtMost Q) :
    Common.QueryCostAtMost (romCommitPhase A >>= fun y ↦ (fun _ ↦ ()) <$> romOpenPhase y.1 y.2)
      hashCalls Q := by
  sorry

/-! ## Coins removed phase by phase -/

/-- **Derandomization of the two phases** against the random oracles: a commit phase and an opening
with coins, of at most `B ≤ Q` oracle queries together, do no better than a deterministic commit
phase whose output holds a deterministic opening, of at most `B` queries together, for any
continuation `h` and any event. -/
theorem exists_det_twoPhaseRom {γ : Type}
    (h : (n : Nat) → Commitment → PermutationTranscript → KeccakCalls.QueryCache →
      PcsClaim n × Proof → KeccakCalls.QueryCache → ProbComp γ) (E : γ → Prop) (Q : Nat) :
    ∀ (X : OracleComp CSpec ((CommitmentAndOpeningDet × PermutationTranscript) × KSim))
      (B : Nat), B ≤ Q →
      Common.QueryCostAtMost (X >>= fun y ↦ (fun _ ↦ ()) <$> romOpenPhase y.1 y.2) hashCalls B →
      ∀ c : KeccakCalls.QueryCache, ∃ A : OracleComp KeccakCalls (RomCommit Q),
        (A >>= fun d ↦ (fun _ ↦ ()) <$> d.opening).IsTotalQueryBound B ∧
        Pr{let y ← (simulateQ KeccakCalls.romImpl X).run c >>= fun p ↦
            (simulateQ KeccakCalls.romImpl (romOpenPhase p.1.1 p.1.2)).run p.2 >>= fun q ↦
              h p.1.1.1.n p.1.1.1.commitment p.1.1.2 p.2 q.1 q.2}[E y] ≤
          Pr{let y ← (simulateQ KeccakCalls.randomOracle A).run c >>= fun p ↦
            (simulateQ KeccakCalls.randomOracle p.1.opening).run p.2 >>= fun q ↦
              h p.1.n p.1.commitment p.1.transcript p.2 q.1 q.2}[E y] := by
  sorry

/-! ## The logged form -/

/-- **The deterministic game is the commit experiment**, the cache's hash answers at the
commitment read as the log's first `k` entries. -/
theorem det_le_commitExperiment (logInvRate : Nat) {Q : Nat}
    (A₁ : OracleComp KeccakCalls (RomCommit Q)) (E : ExtractionInput × Bool → Prop) :
    Pr{let y ← (simulateQ KeccakCalls.randomOracle A₁).run ∅ >>= fun p ↦
        (simulateQ KeccakCalls.randomOracle p.1.opening).run p.2 >>= fun q ↦
          romVerify logInvRate p.1.n p.1.commitment p.1.transcript p.2 q.1 q.2}[
        E y.1 ∧ lookupEvaluation (keccakEvaluationsOfTranscript y.1.1.commitTranscript) =
          fun m ↦ y.2 (.inl m)] ≤
      Pr{let z ← commitExperiment A₁ (romOpening logInvRate) pcsV}[
        E (z.1.2.1, z.1.2.2) ∧ CommitPrefix z.1.1 z.2.1 z.2.2] := by
  sorry

/-! ## The transfer -/

/-- **leanPCS's extraction experiment against a deterministic two-phase adversary, in the
random-oracle model**: every event of `detRun (twoPhase logInvRate A) pcsV` has at most the
probability of the same event, together with `CommitPrefix`, in the commit experiment of a
deterministic commit phase `A₁` of at most `Q` queries, its openings of at most `Q` queries each
(`RomCommit.bound`), plus `rpmError (Q + 2^14)`. -/
theorem detRun_le_commitExperiment (logInvRate : Nat) {A : ExtractionAdversaryDet} {Q : Nat}
    (hA : A.CallsAtMost Q) (E : ExtractionInput × Bool → Prop) :
    ∃ A₁ : OracleComp KeccakCalls (RomCommit Q), A₁.IsTotalQueryBound Q ∧
      Pr{let z ← detRun (twoPhase logInvRate A) pcsV}[E z] ≤
        Pr{let z ← commitExperiment A₁ (romOpening logInvRate) pcsV}[
          E (z.1.2.1, z.1.2.2) ∧ CommitPrefix z.1.1 z.2.1 z.2.2] +
          rpmError (Q + verifierCallBound) := by
  obtain ⟨A₁, hA₁, hle⟩ := exists_det_twoPhaseRom (romVerify logInvRate)
    (fun y ↦ E y.1 ∧ lookupEvaluation (keccakEvaluationsOfTranscript y.1.1.commitTranscript) =
      fun m ↦ y.2 (.inl m)) Q (romCommitPhase A) Q le_rfl (romPhases_cost logInvRate hA) ∅
  refine ⟨A₁, hA₁.of_bind_left, (detRun_le_romCommit logInvRate hA E).trans
    (add_le_add ?_ le_rfl)⟩
  rw [romGameCoins_eq]
  refine le_trans ?_ (hle.trans (det_le_commitExperiment logInvRate A₁ E))
  unfold romGameCoins
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun p hp ↦ ?_
  refine prEvent_mono_of_support _ _ _ fun z hz hE ↦ ⟨hE, ?_⟩
  rw [mem_support_bind_iff] at hz
  obtain ⟨q, -, hz⟩ := hz
  simp only [romVerify, support_map, Set.mem_image] at hz
  obtain ⟨v, -, rfl⟩ := hz
  exact commitPrefix_coins A hp

end LeanPcs

end
