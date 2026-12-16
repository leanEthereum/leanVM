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

/-- **The transfer with the commit phase kept**: every event of `detRun (twoPhase logInvRate A)
pcsV` has at most the probability of the random-oracle game run as its commit phase
(`commitRom`), then the rest (`openRom`), plus `rpmError (Q + 11818)`. -/
theorem detRun_le_romCommit (logInvRate : Nat) {A : ExtractionAdversaryDet} {Q : Nat}
    (hA : A.CallsAtMost Q) (E : ExtractionInput × Bool → Prop) :
    Pr{let z ← detRun (twoPhase logInvRate A) pcsV}[E z] ≤
      Pr{let z ← commitRom A >>= fun y ↦ openRom logInvRate y.1.1 y.1.2 y.2}[E z] +
        rpmError (Q + verifierCalls) := by
  sorry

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
  sorry

/-! ## The bound -/

/-- **The quadratic terms fit**: the engine's failure term `N (N + 1) / 2^255` and the transfer's
`rpmError N`, at `N = Q + 11818`, are at most the statement's `(Q + 2^15)² / 2^255` for
`Q ≤ 2^128`. -/
theorem quadratic_le {Q : Nat} (hQ : Q ≤ 2 ^ 128) :
    (((Q + verifierCalls) * (Q + verifierCalls + 1) : Nat) : ℝ≥0∞) / 2 ^ 255 +
        rpmError (Q + verifierCalls) ≤
      (Q + 2 ^ 15 : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 255 := by
  sorry

end LeanPcs

end
