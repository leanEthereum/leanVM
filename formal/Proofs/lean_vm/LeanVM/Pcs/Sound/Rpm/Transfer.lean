module

public import LeanVM.Pcs.Sound.Rpm.Det
import VCVio.EvalDist.Monad.Basic

/-!
# leanPCS's extraction from the random-permutation model to the random-oracle model

The transfer of `pcsDetRun_le_rom`, for `pcsDetRun (twoPhase logInvRate A) W.V` and a verifier `W`
over leanPCS's calls (`PcsVerifier`): the verifier follows the duplex discipline and makes at most
`QV` permutation calls, and `twoPhase` makes at most the adversary's `Q` queries
(`callsAtMost_isTotalQueryBound`). So every event costs at most `rpmError (Q + QV)`
(`detRun_le_rom_pcs`).

`pcsDetRun_le_rom` ends with a deterministic adversary of the random oracles, chosen by
derandomizing the transfer's adversary as one computation, which forgets where the commit phase
ends. `detRun_le_romCommit` keeps it: the random-oracle game of the transfer, before any
derandomization, is the commit phase run with the indifferentiability simulator against the random
oracles (`commitRom`), then the opening and the verifier from the simulator's state and the cache
the commit phase left (`openRom`). At the end of the commit phase, the hash evaluations of the
commit transcript (`pcsEvaluations`), which the extractor reads, are exactly the cache's hash
answers (`commitEvals_eq_prefix`).
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv

/-- The indifferentiability simulator's bookkeeping, on states with a digest part of 40 bytes. -/
abbrev PcsSim := Common.SimState Common.DigestBytes320 Common.KRest320 Common.KCap

/-- The two random oracles of the transfer: the hash to 40 bytes, and the permutation calls on
states with a digest part of 40 bytes. -/
abbrev PcsHFS := HFSOf Common.DigestBytes320 Common.KRest320

variable {QV : Nat} (W : PcsVerifier QV)

/-- **The transfer, for leanPCS's two-phase adversary**: every event of
`pcsDetRun (twoPhase logInvRate A) W.V` has at most the probability of the random-oracle
experiment of some deterministic adversary of `Q` queries, plus `rpmError (Q + QV)`. -/
theorem detRun_le_rom_pcs (logInvRate : Nat) {A : ExtractionAdversaryDet} {Q : Nat}
    (hA : A.CallsAtMost Q) (E : ExtractionInput × Bool → Prop) :
    ∃ A' : OracleComp PcsCalls ExtractionInput, A'.IsTotalQueryBound Q ∧
      Pr{let z ← pcsDetRun (twoPhase logInvRate A) W.V}[E z] ≤
        Pr{let z ← (simulateQ PcsCalls.randomOracle A').run ∅ >>= romStepOf W.V}[E z] +
          rpmError (Q + QV) :=
  pcsDetRun_le_rom _ _ W.duplex (callsAtMost_isTotalQueryBound logInvRate hA) W.cost E

/-! ## The commit phase in the random-oracle game -/

/-- The opening phase of `twoPhase` from the commit phase's output and transcript. -/
def twoPhaseRest (logInvRate : Nat) (x : CommitmentAndOpeningDet × PermutationTranscript) :
    OracleComp PermSpec ExtractionInput :=
  x.1.opening >>= fun r ↦ pure ⟨⟨x.1.n, logInvRate⟩, x.1.commitment, x.2, r.1, r.2⟩

/-- **The commit phase in the random-oracle game**: the adversary until it commits, its transcript
recorded, with the indifferentiability simulator, against the two random oracles from the empty
cache. Its outcome: the commitment, the transcript, the simulator's state and the cache. -/
noncomputable def commitRom (A : ExtractionAdversaryDet) :
    ProbComp (((CommitmentAndOpeningDet × PermutationTranscript) × PcsSim) ×
      PcsHFS.QueryCache) :=
  (simulateQ PcsHFS.romImpl ((simulateQ (Common.advImpl2 pcsKit.pad) (pcsKit.advRG A)).run
    (Common.SimState.init pcsKit.iv))).run ∅

/-- **The rest of the random-oracle game**: the opening phase with the simulator from its state
`σ` and the cache `c`, then the verifier. -/
noncomputable def openRom (logInvRate : Nat) (x : CommitmentAndOpeningDet × PermutationTranscript)
    (σ : PcsSim) (c : PcsHFS.QueryCache) : ProbComp (ExtractionInput × Bool) :=
  (simulateQ PcsHFS.romImpl ((simulateQ (Common.advImpl2 pcsKit.pad)
    ((simulateQ pcsKit.logRel (twoPhaseRest logInvRate x)).run x.2)).run' σ)).run c >>= fun p ↦
      (simulateQ PcsHFS.romImpl (pcsKit.postG W.V p.1)).run' p.2

theorem twoPhase_eq_rest (logInvRate : Nat) (A : ExtractionAdversaryDet) :
    twoPhase logInvRate A = (simulateQ recordPerm A).run [] >>= twoPhaseRest logInvRate := rfl

/-- Recording a transcript inside the transfer's recording records the same transcript. -/
theorem logRel_recordPerm {α : Type} (A : OracleComp PermSpec α) :
    ∀ T : PermutationTranscript,
      (simulateQ pcsKit.logRel ((simulateQ recordPerm A).run T)).run T =
        (fun p ↦ (p, p.2)) <$> (simulateQ pcsKit.logRel A).run T := by
  induction A using OracleComp.inductionOn with
  | pure a => intro T; simp
  | query_bind q k ih =>
    intro T
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, recordPerm, StateT.run_mk, bind_map_left, map_bind,
      SpongeKit.logRel]
    simp only [StateT.run, SpongeKit.relP] at ih ⊢
    exact bind_congr fun a ↦ ih a _

/-- The transfer's adversary of `twoPhase`: the commit phase, then the opening. -/
theorem advRG_twoPhase (logInvRate : Nat) (A : ExtractionAdversaryDet) :
    pcsKit.advRG (twoPhase logInvRate A) =
      pcsKit.advRG A >>= fun p ↦
        (simulateQ pcsKit.logRel (twoPhaseRest logInvRate p)).run p.2 := by
  rw [SpongeKit.advRG, twoPhase_eq_rest, simulateQ_bind, StateT.run_bind, logRel_recordPerm,
    bind_map_left]
  rfl

/-- **The random-oracle game of `twoPhase`** is its commit phase, then the rest. -/
theorem romGame_twoPhase (logInvRate : Nat) (A : ExtractionAdversaryDet) :
    ((simulateQ PcsHFS.romImpl (Common.advS2 pcsKit.pad pcsKit.iv
        (pcsKit.advRG (twoPhase logInvRate A)))).run ∅ >>= fun p ↦
          (simulateQ PcsHFS.romImpl (pcsKit.postG W.V p.1)).run' p.2) =
      commitRom A >>= fun y ↦ openRom W logInvRate y.1.1 y.1.2 y.2 := by
  simp only [advRG_twoPhase, Common.advS2, StateT.run'_eq, simulateQ_bind, StateT.run_bind,
    simulateQ_map, StateT.run_map, map_bind, bind_assoc, bind_map_left, commitRom, openRom]

/-- **The transfer with the commit phase kept**: every event of
`pcsDetRun (twoPhase logInvRate A) W.V` has at most the probability of the random-oracle game run
as its commit phase (`commitRom`), then the rest (`openRom`), plus `rpmError (Q + QV)`. -/
theorem detRun_le_romCommit (logInvRate : Nat) {A : ExtractionAdversaryDet} {Q : Nat}
    (hA : A.CallsAtMost Q) (E : ExtractionInput × Bool → Prop) :
    Pr{let z ← pcsDetRun (twoPhase logInvRate A) W.V}[E z] ≤
      Pr{let z ← commitRom A >>= fun y ↦ openRom W logInvRate y.1.1 y.1.2 y.2}[E z] +
        rpmError (Q + QV) := by
  rw [pcsDetRun_eq, ← romGame_twoPhase]
  exact pcsKit.detRun_le_romGame pcsKit_laws _ _ W.duplex
    (callsAtMost_isTotalQueryBound logInvRate hA) W.cost E

/-- **The commit log's evaluations are the cache's hash answers at the commitment**: on every
outcome of the commit phase in the random-oracle game, the hash evaluations of the commit
transcript (`pcsEvaluations`, which the extractor reads) are the hash answers the cache holds. So
every evaluation the extractor reads was asked before the commitment, and every hash the cache
holds then is one it reads. -/
theorem commitEvals_eq_prefix (A : ExtractionAdversaryDet)
    {z : ((CommitmentAndOpeningDet × PermutationTranscript) × PcsSim) × PcsHFS.QueryCache}
    (hz : z ∈ support (commitRom A)) :
    lookupEval (pcsEvaluations z.1.1.2) = fun m ↦ (z.2 (.inl m)).map digest320Equiv.symm := by
  have hz' : (z.1.1, z.2) ∈ support ((simulateQ PcsHFS.romImpl
      (Common.advS2 pcsKit.pad pcsKit.iv (pcsKit.advRG A))).run ∅) := by
    rw [Common.advS2, StateT.run'_eq, simulateQ_map, StateT.run_map, support_map]
    exact ⟨z, hz, rfl⟩
  exact pcsKit.evaluations_eq_cache A hz'

end LeanPcs

end
