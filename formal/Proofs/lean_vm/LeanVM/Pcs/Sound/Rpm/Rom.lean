module

public import LeanVM.Pcs.Sound.Rpm.Transfer
public import LeanVM.Pcs.Sound.Rpm.Commit
import VCVio.EvalDist.Monad.Basic

/-!
# leanPCS's extraction in the random-oracle model, the commit phase kept

`detRun_le_romCommit` bounds the random-permutation experiment by the random-oracle game of the
transfer, which still flips the indifferentiability simulator's coins. Here the coins are removed
phase by phase, as `exists_det_twoPhase` does in the random-permutation model, and the game is
put in the form the out-of-domain bounds read (`commitExperiment`, `Rpm/Commit.lean`): a
deterministic commit phase `A₁` against the two random oracles over one ordered log, then the
opening phase `romOpening` and the verifier, recording the length `k` of the log at the
commitment.

* The commit phase's output (`RomCommit`) holds `n`, the commitment, the commit transcript and the
  deterministic opening, so the commitment is fixed when the commit phase ends.
* The event carries what the extractor reads (`CommitPrefix`): the hash evaluations of the commit
  transcript (`pcsEvaluations`) are the hash answers of the log's first `k` entries
  (`Rom.lookL (ℓ.take k)`).

`detRun_le_commitExperiment` concludes, at the cost `rpmError (Q + QV)` of the transfer, for a
verifier `W` over leanPCS's calls (`PcsVerifier`). The two phases together make at most the
adversary's `Q` queries.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv

variable {QV : Nat} (W : PcsVerifier QV)

/-! ## The commit phase's output -/

/-- **A deterministic commit phase's output** in the random-oracle model: `n`, the commitment,
the commit transcript and the opening, a computation of the two calls of at most `Q` queries. -/
structure RomCommit (Q : Nat) where
  n : Nat
  commitment : Commitment
  transcript : PermutationTranscript
  opening : OracleComp PcsCalls (PcsClaim n × Proof)
  bound : opening.IsTotalQueryBound Q

/-- The opening phase of a commit phase's output: its opening, read as the verifier's input at the
rate exponent `logInvRate`. -/
def romOpening (logInvRate : Nat) {Q : Nat} (c : RomCommit Q) :
    OracleComp PcsCalls ExtractionInput :=
  (fun r ↦ ⟨⟨c.n, logInvRate⟩, c.commitment, c.transcript, r.1, r.2⟩) <$> c.opening

/-- **What the extractor reads is the log's prefix at the commitment**: the hash evaluations
of the commit transcript are the hash answers of the log's first `k` entries. -/
def CommitPrefix {Q : Nat} (c : RomCommit Q) (k : Nat) (ℓ : PcsLog) : Prop :=
  lookupEval (pcsEvaluations c.transcript) = Rom.lookL (ℓ.take k)

/-! ## The game with coins, on lanes -/

/-- The commit phase of the transfer's random-oracle adversary, on lanes, with coins. -/
noncomputable def romCommitPhase (A : ExtractionAdversaryDet) :
    OracleComp (CSpecOf Digest320) ((CommitmentAndOpeningDet × PermutationTranscript) × PcsSim) :=
  simulateQ pcsKit.ofRHF ((simulateQ (Common.advImpl2 pcsKit.pad) (pcsKit.advRG A)).run
    (Common.SimState.init pcsKit.iv))

/-- The opening phase of the transfer's random-oracle adversary, on lanes, with coins, from the
commit phase's output `x` and the simulator's state `σ`. -/
noncomputable def romOpenPhase (x : CommitmentAndOpeningDet × PermutationTranscript) (σ : PcsSim) :
    OracleComp (CSpecOf Digest320) (PcsClaim x.1.n × Proof) :=
  simulateQ pcsKit.ofRHF (Prod.fst <$> (simulateQ (Common.advImpl2 pcsKit.pad)
    ((simulateQ pcsKit.logRel x.1.opening).run x.2)).run' σ)

/-- The verifier's input from the commit phase's output and the opening. -/
def buildInput (logInvRate : Nat) (x : CommitmentAndOpeningDet × PermutationTranscript)
    (r : PcsClaim x.1.n × Proof) : ExtractionInput :=
  ⟨⟨x.1.n, logInvRate⟩, x.1.commitment, x.2, r.1, r.2⟩

/-- What follows the opening in the random-oracle game: the verifier from the cache `c'`, and the
cache `c` at the commitment kept. -/
noncomputable def romVerify (logInvRate n : Nat) (commitment : Commitment)
    (T : PermutationTranscript) (c : PcsCalls.QueryCache) (r : PcsClaim n × Proof)
    (c' : PcsCalls.QueryCache) : ProbComp ((ExtractionInput × Bool) × PcsCalls.QueryCache) :=
  (fun v ↦ ((⟨⟨n, logInvRate⟩, commitment, T, r.1, r.2⟩, v), c)) <$>
    (simulateQ PcsCalls.randomOracle (W.V ⟨⟨n, logInvRate⟩, commitment, T, r.1, r.2⟩)).run' c'

/-- **The random-oracle game with coins**: the commit phase, then the opening, then the verifier,
the cache at the commitment kept. -/
noncomputable def romGameCoins (logInvRate : Nat) (A : ExtractionAdversaryDet) :
    ProbComp ((ExtractionInput × Bool) × PcsCalls.QueryCache) :=
  (simulateQ PcsCalls.romImpl (romCommitPhase A)).run ∅ >>= fun p ↦
    (simulateQ PcsCalls.romImpl (romOpenPhase p.1.1 p.1.2)).run p.2 >>= fun q ↦
      romVerify W logInvRate p.1.1.1.n p.1.1.1.commitment p.1.1.2 p.2 q.1 q.2

/-! ## The game with coins is the transfer's -/

/-- **The transfer's random-oracle game is the game with coins on lanes**, for every event of the
verifier's input and verdict. -/
theorem romGameCoins_eq (logInvRate : Nat) (A : ExtractionAdversaryDet)
    (E : ExtractionInput × Bool → Prop) :
    Pr{let z ← commitRom A >>= fun y ↦ openRom W logInvRate y.1.1 y.1.2 y.2}[E z] =
      Pr{let z ← romGameCoins W logInvRate A}[E z.1] := by
  have key : (fun z ↦ z.1) <$> romGameCoins W logInvRate A =ᵈ
      commitRom A >>= fun y ↦ openRom W logInvRate y.1.1 y.1.2 y.2 := by
    have h1 := pcsKit.run_ofRHF ((simulateQ (Common.advImpl2 pcsKit.pad) (pcsKit.advRG A)).run
      (Common.SimState.init pcsKit.iv)) ∅
    rw [SpongeKit.cmap_empty] at h1
    rw [romGameCoins, map_bind, romCommitPhase]
    refine (EvalDistEq.bind_left h1 _).trans ?_
    rw [bind_map_left, commitRom]
    refine EvalDistEq.bind_right _ fun y ↦ ?_
    simp only [Prod.map_fst, Prod.map_snd, id, romOpenPhase, map_bind]
    refine (EvalDistEq.bind_left (pcsKit.run_ofRHF _ y.2) _).trans ?_
    rw [bind_map_left]
    simp only [openRom, twoPhaseRest, simulateQ_map, StateT.run'_eq, StateT.run_map,
      simulateQ_bind, StateT.run_bind, bind_map_left, map_bind, Functor.map_map, bind_assoc,
      pure_bind, simulateQ_pure, StateT.run_pure, map_pure]
    refine EvalDistEq.bind_right _ fun a ↦ ?_
    simp only [romVerify, SpongeKit.postG, simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map,
      Prod.map_fst, Prod.map_snd, id]
    have h := ((pcsKit.run'_toRHF (W.V ⟨⟨y.1.1.1.n, logInvRate⟩, y.1.1.1.commitment, y.1.1.2, a.1.1.1.1,
      a.1.1.1.2⟩) a.2).map fun v ↦ ((⟨⟨y.1.1.1.n, logInvRate⟩, y.1.1.1.commitment, y.1.1.2,
        a.1.1.1.1, a.1.1.1.2⟩ : ExtractionInput), v)).symm
    simp only [StateT.run'_eq, Functor.map_map] at h
    exact h
  rw [← key.prEvent_eq, prEvent_map]

/-- **What the extractor reads in the game with coins**: at the end of the commit phase, the
hash evaluations of the commit transcript are the cache's hash answers. -/
theorem commitPrefix_coins (A : ExtractionAdversaryDet)
    {p : ((CommitmentAndOpeningDet × PermutationTranscript) × PcsSim) × PcsCalls.QueryCache}
    (hp : p ∈ support ((simulateQ PcsCalls.romImpl (romCommitPhase A)).run ∅)) :
    lookupEval (pcsEvaluations p.1.1.2) = fun m ↦ p.2 (.inl m) := by
  have h := pcsKit.run_ofRHF ((simulateQ (Common.advImpl2 pcsKit.pad) (pcsKit.advRG A)).run
    (Common.SimState.init pcsKit.iv)) ∅
  rw [SpongeKit.cmap_empty] at h
  rw [romCommitPhase, OracleComp.support_eq_of_evalDistEq h, support_map] at hp
  obtain ⟨z, hz, rfl⟩ := hp
  exact (commitEvals_eq_prefix A (z := z) (by exact hz)).trans rfl

/-- The game with coins makes at most the adversary's queries over both phases. -/
theorem romPhases_cost (logInvRate : Nat) {A : ExtractionAdversaryDet} {Q : Nat}
    (hA : A.CallsAtMost Q) :
    Common.QueryCostAtMost (romCommitPhase A >>= fun y ↦ (fun _ ↦ ()) <$> romOpenPhase y.1 y.2)
      oracleCalls Q := by
  have h := pcsKit.isWeightBound_romAdvG (callsAtMost_isTotalQueryBound logInvRate hA)
  rw [← queryCostAtMost_map_iff _ (fun _ ↦ ())] at h
  convert h using 1
  unfold SpongeKit.romAdvG
  rw [advRG_twoPhase, Common.advS2]
  simp only [StateT.run'_eq, simulateQ_bind, StateT.run_bind, simulateQ_map, Functor.map_map,
    map_bind, romCommitPhase, romOpenPhase, twoPhaseRest, simulateQ_pure]
  refine bind_congr fun y ↦ ?_
  simp only [map_eq_bind_pure_comp, Function.comp_def]
  rfl

/-! ## Coins removed phase by phase -/

/-- **Derandomization of the two phases** against the random oracles: a commit phase and an opening
with coins, of at most `B ≤ Q` oracle queries together, do no better than a deterministic commit
phase whose output holds a deterministic opening, of at most `B` queries together, for any
continuation `h` and any event. -/
theorem exists_det_twoPhaseRom {γ : Type}
    (h : (n : Nat) → Commitment → PermutationTranscript → PcsCalls.QueryCache →
      PcsClaim n × Proof → PcsCalls.QueryCache → ProbComp γ) (E : γ → Prop) (Q : Nat) :
    ∀ (X : OracleComp (CSpecOf Digest320) ((CommitmentAndOpeningDet × PermutationTranscript) × PcsSim))
      (B : Nat), B ≤ Q →
      Common.QueryCostAtMost (X >>= fun y ↦ (fun _ ↦ ()) <$> romOpenPhase y.1 y.2) oracleCalls B →
      ∀ c : PcsCalls.QueryCache, ∃ A : OracleComp PcsCalls (RomCommit Q),
        (A >>= fun d ↦ (fun _ ↦ ()) <$> d.opening).IsTotalQueryBound B ∧
        Pr{let y ← (simulateQ PcsCalls.romImpl X).run c >>= fun p ↦
            (simulateQ PcsCalls.romImpl (romOpenPhase p.1.1 p.1.2)).run p.2 >>= fun q ↦
              h p.1.1.1.n p.1.1.1.commitment p.1.1.2 p.2 q.1 q.2}[E y] ≤
          Pr{let y ← (simulateQ PcsCalls.randomOracle A).run c >>= fun p ↦
            (simulateQ PcsCalls.randomOracle p.1.opening).run p.2 >>= fun q ↦
              h p.1.n p.1.commitment p.1.transcript p.2 q.1 q.2}[E y] := by
  have hcoin : ∀ (n : Nat) (c : PcsCalls.QueryCache),
      ∀ z ∈ support ((PcsCalls.romImpl (.inl n)).run c), z.2 = c := by
    intro n c z hz
    rw [romImpl_inl_run, support_map] at hz
    obtain ⟨u, -, rfl⟩ := hz
    rfl
  intro X
  induction X using OracleComp.inductionOn with
  | pure y =>
    intro B hB hX c
    rw [pure_bind, queryCostAtMost_map_iff] at hX
    obtain ⟨O, hO, hle⟩ := exists_det_ro (fun q ↦ h y.1.1.n y.1.1.commitment y.1.2 c q.1 q.2) E
      (romOpenPhase y.1 y.2) B hX c
    refine ⟨pure ⟨y.1.1.n, y.1.1.commitment, y.1.2, O, hO.mono hB⟩, ?_, ?_⟩
    · rw [pure_bind, isTotalQueryBound_map_iff]
      exact hO
    · simp only [simulateQ_pure, StateT.run_pure, pure_bind]
      exact hle
  | query_bind t k ih =>
    intro B hB hX c
    rw [bind_assoc, Common.isWeightBound_query_bind_iff] at hX
    obtain ⟨ht, hk⟩ := hX
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, bind_assoc]
    rcases t with n | t
    · have hk' : ∀ u, Common.QueryCostAtMost (k u >>= fun y ↦ (fun _ ↦ ()) <$> romOpenPhase y.1 y.2)
          oracleCalls B := fun u ↦ by simpa [oracleCalls] using hk u
      choose A hA hle using fun u ↦ ih u B hB (hk' u) c
      let f : Fin (n + 1) → ℝ≥0∞ := fun u ↦
        Pr{let y ← (simulateQ PcsCalls.randomOracle (A u)).run c >>= fun p ↦
          (simulateQ PcsCalls.randomOracle p.1.opening).run p.2 >>= fun q ↦
            h p.1.n p.1.commitment p.1.transcript p.2 q.1 q.2}[E y]
      obtain ⟨u₀, hu₀⟩ := Finite.exists_max f
      refine ⟨A u₀, hA u₀, ?_⟩
      refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun z hz ↦ ?_
      rw [hcoin n c z hz]
      exact (hle z.1).trans (hu₀ z.1)
    · have hQ : 1 ≤ B := ht
      choose A hA hle using fun u ↦ ih u (B - 1) (by omega) (hk u) (stepCache c t u)
      refine ⟨liftM (PcsCalls.query t) >>= A, ?_, ?_⟩
      · rw [bind_assoc]
        exact isTotalQueryBound_query_bind_iff.mpr ⟨by omega, hA⟩
      · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
          OracleQuery.cont_query, id_map, StateT.run_bind, bind_assoc]
        refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun z hz ↦ ?_
        rw [snd_eq_stepCache hz]
        exact hle z.1

/-! ## The logged form -/

/-- **The deterministic game is the commit experiment**, the cache's hash answers at the
commitment read as the log's first `k` entries. -/
theorem det_le_commitExperiment (logInvRate : Nat) {Q : Nat}
    (A₁ : OracleComp PcsCalls (RomCommit Q)) (E : ExtractionInput × Bool → Prop) :
    Pr{let y ← (simulateQ PcsCalls.randomOracle A₁).run ∅ >>= fun p ↦
        (simulateQ PcsCalls.randomOracle p.1.opening).run p.2 >>= fun q ↦
          romVerify W logInvRate p.1.n p.1.commitment p.1.transcript p.2 q.1 q.2}[
        E y.1 ∧ lookupEval (pcsEvaluations y.1.1.commitTranscript) =
          fun m ↦ y.2 (.inl m)] ≤
      Pr{let z ← commitExperiment A₁ (romOpening logInvRate) W.V}[
        E (z.1.2.1, z.1.2.2) ∧ CommitPrefix z.1.1 z.2.1 z.2.2] := by
  unfold commitExperiment
  rw [← Rom.map_run_simulateQ_loggedRO_nil A₁, bind_map_left]
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun p _ ↦ ?_
  dsimp only
  let build : PcsClaim p.1.n × Proof → ExtractionInput :=
    fun r ↦ ⟨⟨p.1.n, logInvRate⟩, p.1.commitment, p.1.transcript, r.1, r.2⟩
  let K : OracleComp PcsCalls ((PcsClaim p.1.n × Proof) × Bool) :=
    p.1.opening >>= fun r ↦ (r, ·) <$> W.V (build r)
  have eR : (romOpening logInvRate p.1 >>= fun a ↦ (a, ·) <$> W.V a) =
      (fun w ↦ (build w.1, w.2)) <$> K := by
    simp only [romOpening, K, build, map_bind, bind_map_left, Functor.map_map]
  have eL : ((simulateQ PcsCalls.randomOracle p.1.opening).run (Rom.cacheOf p.2) >>= fun q ↦
      romVerify W logInvRate p.1.n p.1.commitment p.1.transcript (Rom.cacheOf p.2) q.1 q.2) =
      (fun w ↦ ((build w.1.1, w.1.2), Rom.cacheOf p.2)) <$>
        (simulateQ PcsCalls.randomOracle K).run (Rom.cacheOf p.2) := by
    simp only [K, romVerify, simulateQ_bind, simulateQ_map, StateT.run_bind, StateT.run_map,
      StateT.run'_eq, map_bind, Functor.map_map]
    rfl
  rw [eL, eR, simulateQ_map, StateT.run_map, ← Rom.map_run_simulateQ_loggedRO, Functor.map_map,
    Functor.map_map, prEvent_map, prEvent_map]
  refine prEvent_mono_of_support _ _ _ fun w hw ⟨hE, hpre⟩ ↦ ⟨hE, ?_⟩
  have hpfx := prefix_of_mem_support_loggedRO K p.2 w hw
  change lookupEval (pcsEvaluations p.1.transcript) =
    Rom.lookL (w.2.take p.2.length)
  rw [← List.prefix_iff_eq_take.mp hpfx]
  exact hpre

/-! ## The transfer -/

/-- **leanPCS's extraction experiment against a deterministic two-phase adversary, in the
random-oracle model**: every event of `pcsDetRun (twoPhase logInvRate A) W.V` has at most the
probability of the same event, together with `CommitPrefix`, in the commit experiment of a
deterministic commit phase `A₁` of at most `Q` queries with its opening, so of at most `Q` queries
itself, its openings of at most `Q` queries each (`RomCommit.bound`), plus
`rpmError (Q + QV)`. -/
theorem detRun_le_commitExperiment (logInvRate : Nat) {A : ExtractionAdversaryDet} {Q : Nat}
    (hA : A.CallsAtMost Q) (E : ExtractionInput × Bool → Prop) :
    ∃ A₁ : OracleComp PcsCalls (RomCommit Q),
      (A₁ >>= romOpening logInvRate).IsTotalQueryBound Q ∧
      Pr{let z ← pcsDetRun (twoPhase logInvRate A) W.V}[E z] ≤
        Pr{let z ← commitExperiment A₁ (romOpening logInvRate) W.V}[
          E (z.1.2.1, z.1.2.2) ∧ CommitPrefix z.1.1 z.2.1 z.2.2] +
          rpmError (Q + QV) := by
  obtain ⟨A₁, hA₁, hle⟩ := exists_det_twoPhaseRom (romVerify W logInvRate)
    (fun y ↦ E y.1 ∧ lookupEval (pcsEvaluations y.1.1.commitTranscript) =
      fun m ↦ y.2 (.inl m)) Q (romCommitPhase A) Q le_rfl (romPhases_cost logInvRate hA) ∅
  refine ⟨A₁, ?_, (detRun_le_romCommit W logInvRate hA E).trans (add_le_add ?_ le_rfl)⟩
  · rw [← isTotalQueryBound_map_iff _ (fun _ ↦ ())]
    simpa only [map_bind, romOpening, Functor.map_map] using hA₁
  rw [romGameCoins_eq W]
  refine le_trans ?_ (hle.trans (det_le_commitExperiment W logInvRate A₁ E))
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
