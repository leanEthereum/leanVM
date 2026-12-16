module

public import LeanVM.Pcs.Sound.Rpm.Det
public import LeanVM.Pcs.Sound.Rpm.Duplex
public import LeanVM.Pcs.Sound.Rpm.Cost
public import LeanVM.Protocol.Rpm.Generic
public import LeanVM.Protocol.Rpm.ExtractF
import VCVio.EvalDist.Monad.Basic

/-!
# leanPCS's extraction from the random-permutation model to the random-oracle model

The transfer of `LeanVM.RpmVcv.detRun_le_rom`, for `detRun (twoPhase logInvRate A) pcsV`: the
verifier follows the duplex discipline (`duplexVm_pcsVerifier`) and makes at most
`verifierCalls = 11818` permutation calls (`pcsVerifier_calls_le`), and `twoPhase` makes at most the
adversary's `Q` queries (`callsAtMost_isTotalQueryBound`). So every event costs at most
`rpmError (Q + 11818)` (`detRun_le_rom_pcs`).

`detRun_le_rom` ends with a deterministic adversary of the random oracles, chosen by
derandomizing the transfer's adversary as one computation, which forgets where the commit phase
ends. `detRun_le_romCommit` keeps it: the random-oracle game of the transfer, before any
derandomization, is the commit phase run with the indifferentiability simulator against the random
oracles (`commitRom`), then the opening and the verifier from the simulator's state and the cache
the commit phase left (`openRom`). At the end of the commit phase, the Keccak-256 evaluations of
the commit transcript, which the extractor reads, are exactly the cache's hash answers
(`commitEvals_eq_prefix`).

The bound: the engine's failure term `N (N + 1) / 2^255` at `N = Q + 11818` and `rpmError`, at
`Q + 11818` too, fit in the statement's quadratic term `(Q + 2^15)² / 2^255` for `Q ≤ 2^128`
(`quadratic_le`); the slack is `(41899 Q + 934064882) / 2^255 - (Q + 11818)² / 2^508`.
-/

@[expose] public section

set_option warningAsError false -- TEMP while statements carry sorry

open OracleComp OracleSpec
open scoped ENNReal

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv

/-- The verifier's permutation calls the transfer charges: `2^15 - 20950`. -/
def verifierCalls : Nat := 11818

theorem pcsV_duplex (z : ExtractionInput) : DuplexVm (pcsV z) [] :=
  duplexVm_pcsVerifier _ _ _ _

theorem pcsV_calls (z : ExtractionInput) :
    Common.QueryCostAtMost (pcsV z) hashBlocks verifierCalls :=
  pcsVerifier_calls_le _ _ _ _

/-- **The transfer, `detRun_le_rom` for leanPCS**: every event of
`detRun (twoPhase logInvRate A) pcsV` has at most the probability of the random-oracle experiment
of some deterministic adversary of `Q` queries, plus `rpmError (Q + 11818)`. -/
theorem detRun_le_rom_pcs (logInvRate : Nat) {A : ExtractionAdversaryDet} {Q : Nat}
    (hA : A.CallsAtMost Q) (E : ExtractionInput × Bool → Prop) :
    ∃ A' : OracleComp KeccakCalls ExtractionInput, A'.IsTotalQueryBound Q ∧
      Pr{let z ← detRun (twoPhase logInvRate A) pcsV}[E z] ≤
        Pr{let z ← (simulateQ KeccakCalls.randomOracle A').run ∅ >>= romStep pcsV}[E z] +
          rpmError (Q + verifierCalls) :=
  detRun_le_rom _ _ pcsV_duplex (callsAtMost_isTotalQueryBound logInvRate hA) pcsV_calls E

/-! ## The commit phase in the random-oracle game -/

/-- The opening phase of `twoPhase` from the commit phase's output and transcript. -/
def twoPhaseRest (logInvRate : Nat) (x : CommitmentAndOpeningDet × PermutationTranscript) :
    OracleComp PermSpec ExtractionInput :=
  x.1.opening >>= fun r ↦ pure ⟨⟨x.1.n, logInvRate⟩, x.1.commitment, x.2, r.1, r.2⟩

/-- **The commit phase in the random-oracle game**: the adversary until it commits, its transcript
recorded, with the indifferentiability simulator, against the two random oracles from the empty
cache. Its outcome: the commitment, the transcript, the simulator's state and the cache. -/
noncomputable def commitRom (A : ExtractionAdversaryDet) :
    ProbComp (((CommitmentAndOpeningDet × PermutationTranscript) × KSim) × HFS.QueryCache) :=
  (simulateQ HFS.romImpl ((simulateQ (Common.advImpl2 Common.keccakPadding) (advRG A)).run
    (Common.SimState.init Common.KState.zero))).run ∅

/-- **The rest of the random-oracle game**: the opening phase with the simulator from its state
`σ` and the cache `c`, then the verifier. -/
noncomputable def openRom (logInvRate : Nat) (x : CommitmentAndOpeningDet × PermutationTranscript)
    (σ : KSim) (c : HFS.QueryCache) : ProbComp (ExtractionInput × Bool) :=
  (simulateQ HFS.romImpl ((simulateQ (Common.advImpl2 Common.keccakPadding)
    ((simulateQ logRel (twoPhaseRest logInvRate x)).run x.2)).run' σ)).run c >>= fun p ↦
      (simulateQ HFS.romImpl (postG pcsV p.1)).run' p.2

theorem twoPhase_eq (logInvRate : Nat) (A : ExtractionAdversaryDet) :
    twoPhase logInvRate A = (simulateQ recordPerm A).run [] >>= twoPhaseRest logInvRate := rfl

/-- Recording a transcript inside the transfer's recording records the same transcript. -/
theorem logRel_recordPerm {α : Type} (A : OracleComp PermSpec α) :
    ∀ T : PermutationTranscript, (simulateQ logRel ((simulateQ recordPerm A).run T)).run T =
      (fun p ↦ (p, p.2)) <$> (simulateQ logRel A).run T := by
  induction A using OracleComp.inductionOn with
  | pure a => intro T; simp
  | query_bind q k ih =>
    intro T
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, recordPerm, StateT.run_mk, bind_map_left, map_bind, logRel]
    simp only [StateT.run, relP] at ih ⊢
    exact bind_congr fun a ↦ ih a _

/-- The transfer's adversary of `twoPhase`: the commit phase, then the opening. -/
theorem advRG_twoPhase (logInvRate : Nat) (A : ExtractionAdversaryDet) :
    advRG (twoPhase logInvRate A) =
      advRG A >>= fun p ↦ (simulateQ logRel (twoPhaseRest logInvRate p)).run p.2 := by
  rw [advRG, twoPhase_eq, simulateQ_bind, StateT.run_bind, logRel_recordPerm, bind_map_left]
  rfl

/-- **The random-oracle game of `twoPhase`** is its commit phase, then the rest. -/
theorem romGame_twoPhase (logInvRate : Nat) (A : ExtractionAdversaryDet) :
    ((simulateQ HFS.romImpl (Common.advS2 Common.keccakPadding Common.KState.zero
        (advRG (twoPhase logInvRate A)))).run ∅ >>= fun p ↦
          (simulateQ HFS.romImpl (postG pcsV p.1)).run' p.2) =
      commitRom A >>= fun y ↦ openRom logInvRate y.1.1 y.1.2 y.2 := by
  simp only [advRG_twoPhase, Common.advS2, StateT.run'_eq, simulateQ_bind, StateT.run_bind,
    simulateQ_map, StateT.run_map, map_bind, bind_assoc, bind_map_left, commitRom, openRom]

/-- **The transfer with the commit phase kept**: every event of `detRun (twoPhase logInvRate A)
pcsV` has at most the probability of the random-oracle game run as its commit phase
(`commitRom`), then the rest (`openRom`), plus `rpmError (Q + 11818)`. -/
theorem detRun_le_romCommit (logInvRate : Nat) {A : ExtractionAdversaryDet} {Q : Nat}
    (hA : A.CallsAtMost Q) (E : ExtractionInput × Bool → Prop) :
    Pr{let z ← detRun (twoPhase logInvRate A) pcsV}[E z] ≤
      Pr{let z ← commitRom A >>= fun y ↦ openRom logInvRate y.1.1 y.1.2 y.2}[E z] +
        rpmError (Q + verifierCalls) := by
  rw [(detRun_evalDistEq _ _).prEvent_eq, gameG]
  obtain ⟨h1, -⟩ := Common.keccak256_transfer2 (pure ()) (fun _ ↦ advRG (twoPhase logInvRate A))
    (fun _ z ↦ postG pcsV z) (fun _ z ↦ duplex_postG pcsV pcsV_duplex z) (Q + verifierCalls)
    (isWeightBound_gameG (callsAtMost_isTotalQueryBound logInvRate hA) pcsV_calls) E
  refine h1.trans (add_le_add (le_of_eq ?_) le_rfl)
  have e1 : Common.romRun2 (simulateQ Common.hInF (pure ()) >>= fun x ↦
      Common.advS2 Common.keccakPadding Common.KState.zero
        ((fun _ ↦ advRG (twoPhase logInvRate A)) x) >>= fun a ↦ (fun _ z ↦ postG pcsV z) x a) =
      (simulateQ HFS.romImpl (Common.advS2 Common.keccakPadding Common.KState.zero
        (advRG (twoPhase logInvRate A)))).run ∅ >>= fun p ↦
          (simulateQ HFS.romImpl (postG pcsV p.1)).run' p.2 := by
    simp only [Common.romRun2, simulateQ_pure, pure_bind, simulateQ_bind, StateT.run'_eq,
      StateT.run_bind, map_bind]
  rw [e1, romGame_twoPhase]

/-- The transfer's adversary is the adversary with the simulator logging the byte queries, its
log read on lanes (`LeanVM.RpmVcv.advS2_advR`, for any output). -/
theorem advS2_advRG {α : Type} (A : OracleComp PermSpec α) :
    Common.advS2 Common.keccakPadding Common.KState.zero (advRG A) =
      (fun y ↦ (y.1, y.2.2.map entryOfRpm)) <$>
        (simulateQ (Common.advImplLog2 Common.keccakPadding) (simulateQ relP A)).run
          (Common.SimState.init Common.KState.zero, []) := by
  have h := advImpl2_logRel A [] (Common.SimState.init Common.KState.zero)
  rw [List.map_nil] at h
  rw [← h, Functor.map_map, Common.advS2, advRG, StateT.run'_eq]
  congr 1
  funext x
  simp only [List.map_map]
  have e : entryOfRpm ∘ entryToRpm = id := funext entryOfRpm_toRpm
  rw [e, List.map_id]

/-- **The transcript's hashes are the cache's** on every reachable state of the transfer's
random-oracle adversary from the empty cache (`LeanVM.RpmVcv.transcriptHashes_eq_of_mem_support`,
for any output). -/
theorem transcriptHashes_eq_of_mem_support' {α : Type} (A : OracleComp PermSpec α)
    {z : (α × PermutationTranscript) × HFS.QueryCache}
    (hz : z ∈ support ((simulateQ HFS.romImpl
      (Common.advS2 Common.keccakPadding Common.KState.zero (advRG A))).run ∅)) :
    lookupEvaluation (keccakEvaluationsOfTranscript z.1.2) =
      fun m ↦ (z.2 (.inl m)).map Digest256.ofRpm := by
  rw [advS2_advRG, simulateQ_map, StateT.run_map, Common.run_simulateQ_foldRO, Functor.map_map,
    support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hfwd := Common.pathsOf_ideal2 Common.keccakPadding Common.KState.zero
    (simulateQ relP A) hw
  have hinv := cacheInv_run A _ (fun m d hd ↦ by simp at hd) w hw
  have hrep : w.2.1.1 = Common.replay Common.KState.zero w.2.1.2 := by
    have h1 := Common.run_simulateQ_foldRO
      (Common.advImplLog2 (Msg := Bytes) Common.keccakPadding) (simulateQ relP A)
      (Common.SimState.init Common.KState.zero, []) (∅ : HFS.QueryCache)
    have hz' : ((w.1, w.2.1), w.2.2) ∈ support ((simulateQ HFS.romImpl
        ((simulateQ (Common.advImplLog2 (Msg := Bytes) Common.keccakPadding)
          (simulateQ relP A)).run (Common.SimState.init Common.KState.zero, []))).run ∅) := by
      rw [h1, support_map]
      exact ⟨w, hw, rfl⟩
    exact Common.simulator2_state_eq_replay _ _ _
      (Common.fst_mem_support_of_mem_support_rom hz')
  have hrev : ∀ m d, w.2.2 (.inl m) = some d →
      (m, d) ∈ Common.pathsOf Common.keccakPadding Common.KState.zero w.2.1.2 := by
    intro m d hd
    rw [Common.pathsOf, ← hrep]
    exact hinv m d hd
  have eT : (w.2.1.2.map entryOfRpm).map (fun e ↦ (permQueryToRpm e.1, KState.toRpm e.2)) =
      w.2.1.2 := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id w.2.1.2]
    exact List.map_congr_left fun e _ ↦ entryToRpm_ofRpm e
  rw [hashesOf_transcriptPaths]
  funext m
  simp only [hashesOfB, transcriptPathsB, eT]
  rcases hc : w.2.2 (.inl m) with _ | d
  · have hn : (Common.pathsOf Common.keccakPadding Common.KState.zero w.2.1.2).find?
        (·.1 = m) = none := by
      refine List.find?_eq_none.mpr fun p hp hpm ↦ ?_
      have h' := hfwd p hp
      simp only [decide_eq_true_eq] at hpm
      rw [hpm, hc] at h'
      cases h'
    rw [hn]
    rfl
  · obtain ⟨p, hp⟩ : ∃ p, (Common.pathsOf Common.keccakPadding Common.KState.zero
        w.2.1.2).find? (·.1 = m) = some p :=
      Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨(m, d), hrev m d hc, by simp⟩)
    have hp1 := List.find?_some hp
    have h' := hfwd p (List.mem_of_find?_eq_some hp)
    simp only [decide_eq_true_eq] at hp1
    rw [hp1, hc, Option.some_inj] at h'
    rw [hp, h']
    rfl

/-- **The commit log's evaluations are the cache's hash answers at the commitment**: on every
outcome of the commit phase in the random-oracle game, the Keccak-256 evaluations of the commit
transcript (`keccakEvaluationsOfTranscript`, which the extractor reads) are the hash answers the
cache holds. So every evaluation the extractor reads was asked before the commitment, and every
hash the cache holds then is one it reads. -/
theorem commitEvals_eq_prefix (A : ExtractionAdversaryDet)
    {z : ((CommitmentAndOpeningDet × PermutationTranscript) × KSim) × HFS.QueryCache}
    (hz : z ∈ support (commitRom A)) :
    lookupEvaluation (keccakEvaluationsOfTranscript z.1.1.2) =
      fun m ↦ (z.2 (.inl m)).map Digest256.ofRpm := by
  have hz' : (z.1.1, z.2) ∈ support ((simulateQ HFS.romImpl
      (Common.advS2 Common.keccakPadding Common.KState.zero (advRG A))).run ∅) := by
    rw [Common.advS2, StateT.run'_eq, simulateQ_map, StateT.run_map, support_map]
    exact ⟨z, hz, rfl⟩
  exact transcriptHashes_eq_of_mem_support' A hz'

/-! ## The bound -/

/-- `x / 2^255 + y / 2^508 ≤ z / 2^255` from `2^253 x + y ≤ 2^253 z`. -/
theorem div_add_div_le {x y z : Nat} (h : x * 2 ^ 253 + y ≤ z * 2 ^ 253) :
    (x : ℝ≥0∞) / 2 ^ 255 + (y : ℝ≥0∞) / 2 ^ 508 ≤ (z : ℝ≥0∞) / 2 ^ 255 := by
  have e : ∀ w : Nat, (w : ℝ≥0∞) / 2 ^ 255 = ((w * 2 ^ 253 : Nat) : ℝ≥0∞) / 2 ^ 508 := fun w ↦ by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      show (2 : ℝ≥0∞) ^ 508 = 2 ^ 255 * 2 ^ 253 by rw [← pow_add],
      ENNReal.mul_div_mul_right _ _ (by positivity) (by simp)]
  rw [e x, e z, ENNReal.div_add_div_same, ← Nat.cast_add]
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr h) _

/-- **The quadratic terms fit**: the engine's failure term `N (N + 1) / 2^255` and the transfer's
`rpmError N`, at `N = Q + 11818`, are at most the statement's `(Q + 2^15)² / 2^255` for
`Q ≤ 2^128`. -/
theorem quadratic_le {Q : Nat} (hQ : Q ≤ 2 ^ 128) :
    (((Q + verifierCalls) * (Q + verifierCalls + 1) : Nat) : ℝ≥0∞) / 2 ^ 255 +
        rpmError (Q + verifierCalls) ≤
      (Q + 2 ^ 15 : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 255 := by
  have hb : (Q + verifierCalls) * (Q + verifierCalls) ≤ 2 ^ 253 * (41899 * Q + 934064882) := by
    have h1 : (Q + verifierCalls) * (Q + verifierCalls) ≤ (Q + verifierCalls) * 2 ^ 129 :=
      Nat.mul_le_mul_left _ (by simp only [verifierCalls]; omega)
    have h2 : (Q + verifierCalls) * 2 ^ 129 ≤ (41899 * Q + 934064882) * 2 ^ 253 :=
      Nat.mul_le_mul (by simp only [verifierCalls]; omega)
        (Nat.pow_le_pow_right (by norm_num) (by norm_num))
    rw [Nat.mul_comm (2 ^ 253)]
    exact h1.trans h2
  have hc : (Q + 2 ^ 15) ^ 2 = (Q + verifierCalls) * (Q + verifierCalls + 1) +
      (41899 * Q + 934064882) := by
    simp only [verifierCalls]; ring
  have hn : (Q + verifierCalls) * (Q + verifierCalls + 1) * 2 ^ 253 + (Q + verifierCalls) ^ 2 ≤
      (Q + 2 ^ 15) ^ 2 * 2 ^ 253 := by
    rw [hc, pow_two, Nat.add_mul ((Q + verifierCalls) * (Q + verifierCalls + 1))]
    rw [Nat.mul_comm (2 ^ 253)] at hb
    omega
  have hL : rpmError (Q + verifierCalls) = (((Q + verifierCalls) ^ 2 : Nat) : ℝ≥0∞) / 2 ^ 508 := by
    unfold rpmError; rw [Nat.cast_pow]
  have hR : (Q + 2 ^ 15 : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 255 =
      (((Q + 2 ^ 15) ^ 2 : Nat) : ℝ≥0∞) / 2 ^ 255 := by
    rw [← ENNReal.inv_pow, ← div_eq_mul_inv, Nat.cast_pow, Nat.cast_add, Nat.cast_pow,
      Nat.cast_ofNat]
  rw [hL, hR]
  exact div_add_div_le hn

end LeanPcs

end
