import Guest.Statement.Corollaries
import Zkvm.EndToEnd.LeanVMRpmAS
import Zkvm.Cost.Side
import Zkvm.FiatShamir.WithHash
import Zkvm.EndToEnd.Errors
import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
import VCVio.OracleComp.QueryTracking.QueryBound.Basic

/-!
# The end statements against their capped forms

* **Query counts.** `AggregateSound` holds for every `Q`; it is equivalent to its form capped at
  `2^128` queries, past which its bound exceeds `1` (`one_le_knowledgeSoundnessBound`), as
  `KnowledgeSoundness` is (`LeanVM.Ram.knowledgeSoundness_iff_capped`).
-/

open scoped ENNReal
open OracleComp OracleSpec

namespace LeanVM.Statement.Windows

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Guest.Batch

/-! ## Query counts -/

/-- `AggregateSound` capped at `Q ≤ 2^128`. -/
def AggregateSoundCapped (guestWitnessDecoder : LeanVM.CostMachine.Program)
    (extractor : StraightLineExtractor) : Prop :=
  ∀ (adversary : RandomPermutationAdversary) (Q : ℕ),
    Common.QueryCostAtMost adversary Common.permutationCallCost Q → Q ≤ 2 ^ 128 →
    Pr{let outcome ← knowledgeSoundnessExperiment adversary}[∃ statement : NodeStatement,
      outcome.accepted ∧ outcome.program = LeanVM.Guest.guestProgram ∧
      publicInputDigest outcome.input = statementDigest (deployedSeed LeanVM.Guest.guestProgram) statement ∧
      statement.deferredClaim.HoldsWithShape (bytecodeWords LeanVM.Guest.guestProgram) ∧
      ¬ ∃ execution, ∃ decoding : Decoding,
        extractor outcome.program outcome.input outcome.transcript outcome.proof = some execution ∧
        CostMachine.outputWithin guestWitnessDecoder guestWitnessDecoderSizeBound
          (guestWitnessDecoderBudget execution)
          (CostMachine.encodeGuestWitnessDecoderInput outcome.program execution) =
            some (CostMachine.encode decoding) ∧
        ExplainsStatement statement decoding] ≤
      knowledgeSoundnessBound Q

theorem aggregateSound_iff_capped (decoder : LeanVM.CostMachine.Program)
    (extractor : StraightLineExtractor) :
    AggregateSoundCapped decoder extractor ↔ AggregateSound decoder extractor :=
  ⟨fun h A Q hA ↦ (le_or_gt Q (2 ^ 128)).elim (h A Q hA) fun hQ ↦
      (prEvent_le_one _).trans (one_le_knowledgeSoundnessBound hQ),
    fun h A Q hA _ ↦ h A Q hA⟩

end LeanVM.Statement.Windows
