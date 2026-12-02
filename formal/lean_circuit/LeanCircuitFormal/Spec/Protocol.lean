module

public import LeanCircuitFormal.Protocol.Soundness
public import LeanCircuitFormal.Protocol.Completeness

/-!
# The circuit SNARK's end statements in the random-permutation model

Knowledge soundness and completeness of `Verifier.verifyCircuitWithIv` and
`Verifier.verifyCircuitWith`, proved in `Protocol/Soundness.lean` and `Protocol/Completeness.lean`
and collected in `Spec/Theorems.lean`.
-/

@[expose] public section

namespace LeanCircuitFormal

open OracleComp OracleSpec
open scoped ENNReal

/-- **Knowledge soundness of `Verifier.verifyCircuitWithIv`** in the random-permutation model:
for every circuit `c` in scope (`Protocol.CircuitInScope`) and every adversary `A` making at most
`Q` queries to `π` and `π⁻¹`, the probability that the verifier accepts while the straight-line
extractor `Protocol.circuitExtractor` fails to return a witness satisfying `Satisfied c pi w` is at
most `Protocol.circuitIvRpmError (Verifier.Circuit.ofIr c) Q`. -/
def CircuitIvKnowledgeSoundness : Prop :=
  ∀ (c : LeanCircuit.Ir.Circuit),
    Protocol.CircuitInScope (Verifier.Circuit.ofIr c) →
    ∀ (A : OracleComp Common.RandomPermutationOracles (Protocol.CircuitIvStmt × LeanVM.Protocol.Compile.Proof))
      (Q : ℕ),
      Common.QueryCostAtMost A Common.permutationCallCost Q →
      Pr{let r ← Protocol.circuitIvSoundnessExperiment c A}[r.2.1 = true ∧
        ¬ ∃ w : Witness, Protocol.circuitExtractor c r.1.1.2 r.2.2 r.1.2 = some w ∧
          Satisfied c r.1.1.2 w] ≤
        Protocol.circuitIvRpmError (Verifier.Circuit.ofIr c) Q

/-- **Knowledge soundness of `Verifier.verifyCircuitWith`** in the random-permutation model:
for every circuit `c` in scope (`Protocol.CircuitInScope`) and every adversary `A` making at most
`Q` queries to `π` and `π⁻¹`, the probability that the verifier accepts while the straight-line
extractor `Protocol.circuitExtractor` fails to return a witness satisfying `Satisfied c pi w` is at
most `Protocol.circuitRpmError (Verifier.Circuit.ofIr c) Q`. -/
def CircuitKnowledgeSoundness : Prop :=
  ∀ (c : LeanCircuit.Ir.Circuit),
    Protocol.CircuitInScope (Verifier.Circuit.ofIr c) →
    ∀ (A : OracleComp Common.RandomPermutationOracles (LeanVM.Protocol.Digest256 × LeanVM.Protocol.Compile.Proof))
      (Q : ℕ),
      Common.QueryCostAtMost A Common.permutationCallCost Q →
      Pr{let r ← Protocol.circuitSoundnessExperiment c A}[r.2.1 = true ∧
        ¬ ∃ w : Witness, Protocol.circuitExtractor c r.1.1 r.2.2 r.1.2 = some w ∧
          Satisfied c r.1.1 w] ≤
        Protocol.circuitRpmError (Verifier.Circuit.ofIr c) Q

/-- **Completeness of `Verifier.verifyCircuitWithIv`** in the random-permutation model:
for every circuit `c` in completeness scope (`Protocol.CircuitCompleteScope`), any IV and public
input, any rate `1 ≤ ρ ≤ 4`, any satisfying witness with honest padding, and any grinding fuel
`fuel ≤ 2^64`, the honest prover fails verification with probability at most
`Protocol.circuitIvCompletenessRpmError (Verifier.Circuit.ofIr c) fuel`. -/
def CircuitIvCompleteness : Prop :=
  ∀ (c : LeanCircuit.Ir.Circuit),
    Protocol.CircuitCompleteScope (Verifier.Circuit.ofIr c) →
    ∀ (iv pi : LeanVM.Protocol.Digest256) (ρ : ℕ) (w : Witness),
      1 ≤ ρ ∧ ρ ≤ 4 → Satisfied c pi w → Protocol.PaddingHonest c w →
      ∀ (fuel : ℕ), fuel ≤ 2 ^ 64 →
      Pr{let ok ← Protocol.circuitIvCompletenessExperiment c iv pi ρ w fuel}[ok = false] ≤
        Protocol.circuitIvCompletenessRpmError (Verifier.Circuit.ofIr c) fuel

/-- **Completeness of `Verifier.verifyCircuitWith`** in the random-permutation model:
for every circuit `c` in completeness scope (`Protocol.CircuitCompleteScope`), any public input,
any rate `1 ≤ ρ ≤ 4`, any satisfying witness with honest padding, and any grinding fuel
`fuel ≤ 2^64`, the honest prover fails verification with probability at most
`Protocol.circuitCompletenessRpmError (Verifier.Circuit.ofIr c) fuel`. -/
def CircuitCompleteness : Prop :=
  ∀ (c : LeanCircuit.Ir.Circuit),
    Protocol.CircuitCompleteScope (Verifier.Circuit.ofIr c) →
    ∀ (pi : LeanVM.Protocol.Digest256) (ρ : ℕ) (w : Witness),
      1 ≤ ρ ∧ ρ ≤ 4 → Satisfied c pi w → Protocol.PaddingHonest c w →
      ∀ (fuel : ℕ), fuel ≤ 2 ^ 64 →
      Pr{let ok ← Protocol.circuitCompletenessExperiment c pi ρ w fuel}[ok = false] ≤
        Protocol.circuitCompletenessRpmError (Verifier.Circuit.ofIr c) fuel

/-- **Per-message error bound**: `Protocol.circuitMsgErr c'` is at most `2^-124` for every circuit,
and equals `2^-125` (`εmsg`) whenever `nConstraints c' ∉ {5, 6}` (including every deployed
circuit). -/
def CircuitMsgErrBound : Prop :=
  ∀ c' : Verifier.Circuit,
    Protocol.circuitMsgErr c' ≤ (2 : ℝ≥0∞)⁻¹ ^ 124 ∧
      (Protocol.nConstraints c' ≠ 5 ∧ Protocol.nConstraints c' ≠ 6 →
        Protocol.circuitMsgErr c' = (2 : ℝ≥0∞)⁻¹ ^ 125)

end LeanCircuitFormal

end
