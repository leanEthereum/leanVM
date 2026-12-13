module

public import Executable.Prover.Complete.Vcv
public import Zkvm.EndToEnd.Complete.Rpm
public import Executable.Prover.Executable
public import Snark.Sponge.ExperimentBridge
import Snark.Compiler.Bcs.Complete

@[expose] public section

/-!
# leanVM's adaptive completeness, for the executable prover

`LeanVM.adaptiveCompleteness_holds : AdaptiveCompleteness` (`Theory/Executable/AdaptiveCompleteness.lean`):
an adversary querying `π` and `π⁻¹` chooses the statement, the execution and the rate, and the
honest prover `LeanVM.Prover.prove` proves it. It is VCVio's form (`AdaptiveCompletenessVcv`,
`adaptiveCompleteness_iff_vcv`, `Executable/Prover/Complete/Vcv.lean`), proved here:

* With the two calls, the prover (`proverWithHash`) is the specification on every choice
  (`specOnChoices_proverWithHash`): on a choice in scope it is the specification's honest prover
  at the execution's witness (`Prover.prove_eq_honestComp`, `Prover.childFor_trace`), elsewhere it
  makes no proof (`Prover.proveWithHash_eq_none`).
* In distribution, the experiment is the adversary's run, then the prover and the verifier with
  the two calls, no proof the empty proof (`adaptiveCompletenessExperiment_evalDistEq`), which
  `RpmVcv.adaptiveCompleteness_of_spec` (`leanvm/Proofs/zkvm/Zkvm/EndToEnd/Complete/Rpm.lean`) bounds.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace LeanVM.RpmVcv

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier Common.KeccakHash LeanVM.Protocol.EndToEnd.Complete
open Snark (KeccakCalls)
open Common (queryPermutation lazyRandomPermutationOracles runWithRandomPermutation)

/-- The executable prover over `π` is the prover with the two calls, answered over `π`. -/
theorem prove_queryPermutation (prog : LeanIsaProgram) (input : PublicInput) (t : Execution prog)
    (ρ fuel : ℕ) :
    Prover.prove queryPermutation prog input t ρ fuel =
      simulateQ Snark.keccakCallsOverQueryPermutation (proverWithHash prog input t ρ fuel) := by
  rw [Prover.prove_eq_withHash, proverWithHash, simulateQ_proveWithHash]; rfl

/-- The verifier over `π` is the random-oracle theorem's, with the two calls answered over `π`. -/
theorem leanVmVerifier_queryPermutation (prog : LeanIsaProgram) (input : PublicInput)
    (proof : Iop.Proof) :
    leanVmVerifier queryPermutation prog input proof =
      simulateQ Snark.keccakCallsOverQueryPermutation
        (Snark.Rom.verifierComp (leanVmSeeding.toSeed (prog, input))
          (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) proof) :=
  leanVmArgument.verifier_queryPermutation (prog, input) proof

/-- **The prover with the two calls is the specification on every choice**: on a choice in scope,
the specification's honest prover at the execution's witness; elsewhere, no proof. -/
theorem specOnChoices_proverWithHash : SpecOnChoices proverWithHash := by
  intro c
  by_cases h : c.Valid
  · refine .inr ⟨_, _, (Prover.childFor_trace h.1 h.2.1 h.2.2).1, ?_⟩
    rw [leanVmSeeding_toSeed]
    exact Prover.prove_eq_honestComp h.1 h.2.1 h.2.2 _
  · exact .inl ⟨h, Prover.proveWithHash_eq_none h _⟩

/-! ## The experiment with the two calls -/

/-- The prover then the verifier on a choice, with the two calls, `none` a rejection. -/
private def proveThenVerify? (c : CompletenessChoice) : OracleComp KeccakCalls Bool := do
  match ← proverWithHash c.program c.input c.execution c.ρ (2 ^ 35) with
  | none => pure false
  | some proof =>
    Snark.Rom.verifierComp (leanVmSeeding.toSeed (c.program, c.input))
      (leanVmVerifierProgram (bytecodeWords c.program) (publicInputDigest c.input)) proof

/-- The prover then the verifier over `π`, against the lazy permutation, is `proveThenVerify?`
against the model's answers to the two calls. -/
private theorem lazy_proveThenVerify (c : CompletenessChoice) :
    simulateQ lazyRandomPermutationOracles (proveAndVerify queryPermutation c.program c.input
        (Prover.prove queryPermutation c.program c.input c.execution c.ρ (2 ^ 35))) =
      simulateQ Snark.keccakCallsOverRandomPermutation (proveThenVerify? c) := by
  rw [proveAndVerify, ← Snark.simulateQ_lazy_keccakCallsOverQueryPermutation, proveThenVerify?,
    prove_queryPermutation]
  congr 1
  rw [simulateQ_bind]
  congr 1
  funext x
  cases x <;> simp only [simulateQ_pure, leanVmVerifier_queryPermutation]

/-- **The experiment over `π` is the adversary's run, then the honest prover and the verifier with
the two calls.** -/
private theorem adaptiveCompletenessExperiment_eq (B : CompletenessAdversaryVcv) :
    adaptiveCompletenessExperimentVcv B =
      (simulateQ Snark.loggedRandomPermutationOracles B).run ([], []) >>= fun p ↦
        (fun v ↦ (p.1, v)) <$>
          (simulateQ Snark.keccakCallsOverRandomPermutation (proveThenVerify? p.1)).run' p.2.1 := by
  have hsplit : ∀ f : CompletenessChoice → OracleComp Common.RandomPermutationOracles
      (CompletenessChoice × Bool), (simulateQ lazyRandomPermutationOracles (B >>= f)).run' [] =
        (simulateQ lazyRandomPermutationOracles B).run [] >>= fun p ↦
          (simulateQ lazyRandomPermutationOracles (f p.1)).run' p.2 := by
    intro f
    simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  rw [adaptiveCompletenessExperimentVcv, runWithRandomPermutation, hsplit,
    ← Snark.logged_run_forget B [] [], bind_map_left]
  refine bind_congr fun p ↦ ?_
  dsimp only
  rw [bind_pure_comp, simulateQ_map, lazy_proveThenVerify, StateT.run'_eq, StateT.run'_eq,
    StateT.run_map, Functor.map_map, Functor.map_map]

/-- **The experiment over `π` is, in distribution, the adversary then `proveThenVerify`**: no
proof is a rejection, as the empty proof's is (`Snark.noProof_evalDistEq`). -/
theorem adaptiveCompletenessExperiment_evalDistEq (B : CompletenessAdversaryVcv) :
    adaptiveCompletenessExperimentVcv B =ᵈ
      Prod.fst <$> Snark.RpmVcv.runAdversaryThen B (proveThenVerify proverWithHash) := by
  rw [adaptiveCompletenessExperiment_eq]
  have hR : Prod.fst <$> Snark.RpmVcv.runAdversaryThen B (proveThenVerify proverWithHash) =
      (simulateQ Snark.loggedRandomPermutationOracles B).run ([], []) >>= fun p ↦
        (fun v ↦ (p.1, v)) <$>
          (simulateQ Snark.keccakCallsOverRandomPermutation
            (proveThenVerify proverWithHash p.1)).run' p.2.1 := by
    simp only [Snark.RpmVcv.runAdversaryThen, map_bind, bind_pure_comp, Functor.map_map]
  rw [hR]
  refine EvalDistEq.bind_right _ fun p ↦ EvalDistEq.map ?_ _
  have hfirst :
      leanVmVerifierProgram (bytecodeWords p.1.program) (publicInputDigest p.1.input) ≠ .ret true ∧
        ∀ k, leanVmVerifierProgram (bytecodeWords p.1.program) (publicInputDigest p.1.input) ≠
          .sample k := by
    obtain ⟨k, hk⟩ := Prover.leanVmProgram_read (bytecodeWords p.1.program)
      (publicInputDigest p.1.input)
    rw [hk]
    exact ⟨nofun, fun _ ↦ nofun⟩
  exact Snark.noProof_evalDistEq Snark.keccakCallsOverRandomPermutation _ _ _
    (Snark.verifierComp_empty _ hfirst) p.2.1

end LeanVM.RpmVcv

namespace LeanVM

/-- **Adaptive completeness holds in VCVio**, for the honest prover `LeanVM.Prover.prove`. -/
theorem adaptiveCompletenessVcv_holds : AdaptiveCompletenessVcv := by
  intro B Q hB
  rw [(RpmVcv.adaptiveCompletenessExperiment_evalDistEq B).prEvent_eq]
  exact RpmVcv.adaptiveCompleteness_of_spec RpmVcv.specOnChoices_proverWithHash B hB

/-- **Adaptive completeness holds** (in the random-permutation model), for the honest prover
`LeanVM.Prover.prove`. -/
theorem adaptiveCompleteness_holds : AdaptiveCompleteness :=
  adaptiveCompleteness_iff_vcv.2 adaptiveCompletenessVcv_holds

end LeanVM

end
