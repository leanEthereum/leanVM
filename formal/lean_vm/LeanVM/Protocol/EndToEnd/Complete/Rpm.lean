module

public import LeanVM.Protocol.ExperimentVcv
import LeanVM.Prover.EndChild
import LeanVM.Protocol.Rpm.Generic
import LeanVM.Protocol.EndToEnd.Complete.Theorem
import LeanVM.Protocol.LeanIsa.Complete
public import LeanVM.Protocol.Compile.Rom.Complete
public import LeanVM.Protocol.Errors
public import Clean.Circuit.Explicit
import LeanVM.Guest.ExperimentBridge
import LeanVM.Protocol.ExperimentBridge
import VCVio.EvalDist.Monad.Basic

@[expose] public section

/-!
# Completeness in the random-permutation model

`LeanVM.completeness_holds_vcv : CompletenessVcv` (`ExperimentVcv.lean`; the statement's
`Completeness` by `completeness_of_vcv`, `ExperimentRpm.lean`): an adversary querying `π`
and `π⁻¹` chooses the statement, the execution and the rate, and the honest prover proves it.

* In distribution, the experiment is the adversary's run, then the honest prover and the verifier
  with the two calls, no proof the empty proof (`completenessExperiment_evalDistEq`,
  `proveThenVerify`).
* The adversary's coins do not help (`RpmVcv.rpmRun_le_det`), and `RpmVcv.detRun_le_rom` moves the
  experiment to the two random oracles at a cost of `rpmError (Q + completenessPermCalls)`.
* There, the potential `powPot` of the log, which sums over its proof-of-work positions the chance
  that the untried nonces all fail, is at least `1` where the honest proof of a valid choice is
  rejected (`one_le_powPot_at`), and each of the `Q + completenessQueries` queries raises it in
  expectation by at most `4 · 2^35 · missK 27 ^ 2^35`, a query being a nonce input of at most
  `4 · 2^35` positions (`Rom.prEvent_romExperiment_le_powPot`).

The errors are within `completenessBoundVcv Q` (`completenessErrors_le`); the bound on a fixed
statement follows (`completeness_fixed`, `Complete/Fixed.lean`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace LeanVM.Protocol.EndToEnd.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.KeccakHash
open Air.Flat (EnsembleWitness)

/-- **A rejection of the honest proof costs a whole proof of work.** If, with every query
answered from the log `ℓ`, the specification's honest prover at an honest witness outputs a proof
the verifier rejects, the potential of `ℓ` at `27` bits is at least `1`. -/
private theorem one_le_powPot_at {prog : LeanIsaProgram} {input : PublicInput} {t : Execution prog}
    {ρ : ℕ} {w : EnsembleWitness (leanIsaEnsemble prog t.logMemorySize)} {s : Sizes}
    (hw : HonestFor prog input t ρ w s) {fuel : ℕ} (hfuel0 : fuel ≠ 0)
    {ℓ : Log} {π : Proof}
    (hA : simulateQ (lookImpl ℓ) (Rom.honestComp (leanVmSeed (bytecodeWords prog)
      (publicInputDigest input)) (leanVmVerifierProgram (bytecodeWords prog)
        (publicInputDigest input)) (leanVmProver prog s ρ (stackOf prog s w)) fuel) = some π)
    (hV : simulateQ (lookImpl ℓ) (verifierComp (leanVmSeed (bytecodeWords prog)
      (publicInputDigest input)) (leanVmVerifierProgram (bytecodeWords prog)
        (publicInputDigest input)) π) = some false) :
    1 ≤ powPot 27 fuel ℓ := by
  obtain ⟨hρ, hw', hs', hadm', -⟩ := hw
  have hrun := runI_leanVmProgram hadm' hρ (m3Honest_stackOf hw' hs') (zeroPastBlocks_stackOf w)
  generalize leanVmProver prog s ρ (stackOf prog s w) = S at hrun hA
  exact Rom.one_le_powPot_of_look hfuel0 (Sound.grindThenSample_leanVmProgram _ _)
    (fun chal ↦ (hrun chal).1) (fun chal ↦ (hrun chal).2)
    (fun _ _ _ hg _ ↦ ((moves_leanVm_twentySeven prog _).after hg).1) hA hV

end LeanVM.Protocol.EndToEnd.Complete

namespace LeanVM.RpmVcv

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Protocol.EndToEnd.Complete
open LeanVM.Prover
open Common (RandomPermutationOracles queryPermutation lazyRandomPermutationOracles
  runWithRandomPermutation)
open LeanVM.Protocol.LeanIsa (stackOf)
open LeanVM.Protocol.Compile.Rom (missK)

/-! ## The honest prover then the verifier, on a choice -/

/-- The honest prover then the verifier on a choice, with the two calls; no proof is the empty
proof. -/
def proveThenVerify (c : CompletenessChoice) : OracleComp KeccakCalls Bool :=
  (·.getD []) <$> proverWithHash c.program c.input c.execution c.ρ (2 ^ 35) >>=
    verifierWithHash callKeccak256 callKeccakF1600 c.program c.input

/-- On a valid choice within the cap, the honest prover is the specification's at the execution's
witness. -/
private theorem proveThenVerify_valid {c : CompletenessChoice}
    (hv : ValidExecution c.program c.input c.execution) (hex : c.execution.KeccakRowsExact)
    (hcap : c.execution.committedSize ≤ 2 ^ 30) (hρ : 1 ≤ c.ρ ∧ c.ρ ≤ 4) :
    proveThenVerify c =
      Rom.honestComp (leanVmSeed (bytecodeWords c.program) (publicInputDigest c.input))
        (leanVmVerifierProgram (bytecodeWords c.program) (publicInputDigest c.input))
        (leanVmProver c.program (traceSizes c.program c.input c.execution) c.ρ
          (stackOf c.program (traceSizes c.program c.input c.execution)
            (traceWitness c.program c.input c.execution))) (2 ^ 35) >>=
        verifierWithHash callKeccak256 callKeccakF1600 c.program c.input := by
  rw [proveThenVerify, proverWithHash, prove_eq_honestComp hv hex hcap hρ, ← honestComp_eq_getD]

/-- On every choice, the honest prover then the verifier: the verifier on the empty proof, or the
specification's honest prover at a child's witness then the verifier. -/
private theorem proveThenVerify_cases (c : CompletenessChoice) :
    proveThenVerify c = verifierWithHash callKeccak256 callKeccakF1600 c.program c.input [] ∨
      ∃ w s, Guest.Child.ChildFor c.program c.input c.execution c.ρ w s ∧ proveThenVerify c =
        Rom.honestComp (leanVmSeed (bytecodeWords c.program) (publicInputDigest c.input))
          (leanVmVerifierProgram (bytecodeWords c.program) (publicInputDigest c.input))
          (leanVmProver c.program s c.ρ (stackOf c.program s w)) (2 ^ 35) >>=
          verifierWithHash callKeccak256 callKeccakF1600 c.program c.input := by
  rcases childSpec_prove c.program c.input c.execution c.ρ (2 ^ 35) with h | ⟨w, s, hw, h⟩
  · left
    rw [proveThenVerify, show proverWithHash c.program c.input c.execution c.ρ (2 ^ 35) = pure none
      from h, map_pure, pure_bind]
    rfl
  · exact .inr ⟨w, s, hw, by
      rw [proveThenVerify, show proverWithHash c.program c.input c.execution c.ρ (2 ^ 35) = _
        from h, ← honestComp_eq_getD]⟩

/-- The honest prover then the verifier follow the duplex discipline. -/
private theorem duplexVm_proveThenVerify (c : CompletenessChoice) :
    DuplexVm (proveThenVerify c) [] := by
  rcases proveThenVerify_cases c with h | ⟨w, s, -, h⟩
  · exact (congrArg (DuplexVm · []) h).mpr (duplexVm_verifier c.program c.input _)
  · exact (congrArg (DuplexVm · []) h).mpr
      ((duplexVm_romHonestComp c.program c.input _ _).bind fun proof ↦
        duplexVm_verifier c.program c.input proof)

/-- The honest prover then the verifier make at most `completenessPermCalls` permutation calls. -/
private theorem isWeightBound_proveThenVerify (c : CompletenessChoice) :
    Common.QueryCostAtMost (proveThenVerify c) hashBlocks (completenessPermCalls (2 ^ 35)) := by
  rcases proveThenVerify_cases c with h | ⟨w, s, hw, h⟩
  · refine (congrArg (Common.QueryCostAtMost · hashBlocks _) h).mpr
      ((isWeightBound_verifier c.program c.input _).mono ?_)
    unfold verifierPermCalls completenessPermCalls
    exact Nat.mul_le_mul_right _ (by norm_num [verifierQueries, completenessQueries])
  · exact (congrArg (Common.QueryCostAtMost · hashBlocks _) h).mpr (isWeightBound_romHonest hw.1 _)

/-- The honest prover then the verifier make at most `completenessQueries` oracle calls. -/
private theorem isTotalQueryBound_proveThenVerify (c : CompletenessChoice) :
    IsTotalQueryBound (proveThenVerify c) (completenessQueries (2 ^ 35)) := by
  have hV : ∀ proof, IsTotalQueryBound
      (verifierWithHash callKeccak256 callKeccakF1600 c.program c.input proof) 13866 := by
    intro proof
    have h := isTotalQueryBound_leanVm (bytecodeWords c.program) (publicInputDigest c.input) proof
    rwa [leanVmQueryBound_eq, ← verifier_eq] at h
  rcases proveThenVerify_cases c with h | ⟨w, s, -, h⟩
  · exact (congrArg (IsTotalQueryBound · _) h).mpr ((hV _).mono (by norm_num [completenessQueries]))
  · exact (congrArg (IsTotalQueryBound · _) h).mpr
      ((isTotalQueryBound_bind (isTotalQueryBound_romHonestComp _ _ _ _) hV).mono
        (by norm_num [completenessQueries]))

/-! ## The experiment with the two calls -/

/-- The prover then the verifier on a choice, with the two calls, `none` a rejection. -/
private def proveThenVerify? (c : CompletenessChoice) : OracleComp KeccakCalls Bool := do
  match ← proverWithHash c.program c.input c.execution c.ρ (2 ^ 35) with
  | none => pure false
  | some proof => verifierWithHash callKeccak256 callKeccakF1600 c.program c.input proof

/-- The prover then the verifier over `π`, against the lazy permutation, is `proveThenVerify?`
against the model's answers to the two calls. -/
private theorem lazy_proveThenVerify (c : CompletenessChoice) :
    simulateQ lazyRandomPermutationOracles (proveAndVerify queryPermutation c.program c.input
        (Prover.prove queryPermutation c.program c.input c.execution c.ρ (2 ^ 35))) =
      simulateQ keccakCallsOverRandomPermutation (proveThenVerify? c) := by
  rw [proveAndVerify, ← simulateQ_lazy_keccakCallsOverQueryPermutation, proveThenVerify?,
    prover_queryPermutation]
  congr 1
  rw [simulateQ_bind]
  congr 1
  funext x
  cases x <;> simp only [simulateQ_pure, verifier_queryPermutation]

/-- **The experiment over `π` is the adversary's run, then the honest prover and the verifier with
the two calls.** -/
private theorem completenessExperiment_eq (B : CompletenessAdversaryVcv) :
    completenessExperimentVcv B =
      (simulateQ loggedRandomPermutationOracles B).run ([], []) >>= fun p ↦
        (fun v ↦ (p.1, v)) <$>
          (simulateQ keccakCallsOverRandomPermutation (proveThenVerify? p.1)).run' p.2.1 := by
  have hsplit : ∀ f : CompletenessChoice → OracleComp RandomPermutationOracles
      (CompletenessChoice × Bool), (simulateQ lazyRandomPermutationOracles (B >>= f)).run' [] =
        (simulateQ lazyRandomPermutationOracles B).run [] >>= fun p ↦
          (simulateQ lazyRandomPermutationOracles (f p.1)).run' p.2 := by
    intro f
    simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  rw [completenessExperimentVcv, runWithRandomPermutation, hsplit,
    ← logged_run_forget B [] [], bind_map_left]
  refine bind_congr fun p ↦ ?_
  dsimp only
  rw [bind_pure_comp, simulateQ_map, lazy_proveThenVerify, StateT.run'_eq, StateT.run'_eq,
    StateT.run_map, Functor.map_map, Functor.map_map]

/-- **The experiment over `π` is, in distribution, the adversary then `proveThenVerify`**: no
proof is a rejection, as the empty proof's is (`noProof_evalDistEq`). -/
theorem completenessExperiment_evalDistEq (B : CompletenessAdversaryVcv) :
    completenessExperimentVcv B =ᵈ
      Prod.fst <$> runAdversaryThen B proveThenVerify := by
  rw [completenessExperiment_eq]
  have hR : Prod.fst <$> runAdversaryThen B proveThenVerify =
      (simulateQ loggedRandomPermutationOracles B).run ([], []) >>= fun p ↦
        (fun v ↦ (p.1, v)) <$>
          (simulateQ keccakCallsOverRandomPermutation (proveThenVerify p.1)).run' p.2.1 := by
    simp only [runAdversaryThen, map_bind, bind_pure_comp, Functor.map_map]
  rw [hR]
  refine EvalDistEq.bind_right _ fun p ↦ EvalDistEq.map ?_ _
  exact noProof_evalDistEq keccakCallsOverRandomPermutation _ _ _
    (verifierWithHash_empty _ _ p.1.program p.1.input) p.2.1

/-! ## The bound -/

/-- **The proof's errors are within the bound**: the random-oracle term at most
`(Q + 2^52) · 2^-320`, the transfer's at most `(Q + 2^82)^2 · 2^-508`. -/
theorem completenessErrors_le (Q : ℕ) :
    ((Q + completenessQueries (2 ^ 35) : ℕ) : ℝ≥0∞) * (4 * (2 ^ 35 : ℕ) * missK 27 ^ (2 ^ 35)) +
        rpmError (Q + completenessPermCalls (2 ^ 35)) ≤
      completenessBoundVcv Q := by
  have hq : completenessQueries (2 ^ 35) ≤ 2 ^ 52 := by norm_num [completenessQueries]
  have hp : completenessPermCalls (2 ^ 35) ≤ 2 ^ 82 := by
    norm_num [completenessPermCalls, completenessQueries]
  have hq' : ((Q + completenessQueries (2 ^ 35) : ℕ) : ℝ≥0∞) ≤ Q + 2 ^ 52 := by
    exact_mod_cast Nat.add_le_add_left hq Q
  have hp' : ((Q + completenessPermCalls (2 ^ 35) : ℕ) : ℝ≥0∞) ≤ Q + 2 ^ 82 := by
    exact_mod_cast Nat.add_le_add_left hp Q
  rw [completenessBoundVcv, rpmError, ENNReal.div_eq_inv_mul, ENNReal.inv_pow,
    mul_comm _ (_ ^ 2)]
  have hm : 4 * ((2 ^ 35 : ℕ) : ℝ≥0∞) * missK 27 ^ (2 ^ 35) ≤ (2 : ℝ≥0∞)⁻¹ ^ 320 :=
    (mul_le_mul' le_self_add le_rfl).trans (fuelFactor_missK_le.trans
      (pow_le_pow_right_of_le_one₀ bot_le (ENNReal.inv_le_one.mpr one_le_two) (by norm_num)))
  exact add_le_add (mul_le_mul' hq' hm)
    (mul_le_mul' (pow_le_pow_left₀ bot_le hp' 2) le_rfl)

end LeanVM.RpmVcv

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Protocol.EndToEnd.Complete
open LeanVM.RpmVcv
open Common (RandomPermutationOracles queryPermutation lazyRandomPermutationOracles)

/-- **Completeness holds** (in the random-permutation model), for the honest prover
`LeanVM.Prover.prove`. -/
theorem completeness_holds_vcv : CompletenessVcv := by
  intro B Q hB
  -- the statement's event
  let E : CompletenessChoice × Bool → Prop := fun z ↦ z.1.Valid ∧ z.2 = false
  rw [(completenessExperiment_evalDistEq B).prEvent_eq, prEvent_map]
  obtain ⟨A, hA, h1⟩ := rpmRun_le_det hB proveThenVerify E
  obtain ⟨A', hA', h2⟩ := detRun_le_rom A proveThenVerify duplexVm_proveThenVerify hA
    isWeightBound_proveThenVerify E
  have hE : (fun w : (CompletenessChoice × Bool) × KeccakCalls.QueryCache ↦ E w.1) =
      fun w ↦ w.1.1.Valid ∧ w.1.2 = false :=
    rfl
  have h3 := Rom.prEvent_romExperiment_le_powPot (bits := 27) (fuel := 2 ^ 35) (by norm_num)
    (by norm_num) A' proveThenVerify hA' isTotalQueryBound_proveThenVerify CompletenessChoice.Valid
    fun ℓ c hc _ hrej ↦ by
      rw [proveThenVerify_valid hc.1 hc.2.1 hc.2.2.1 hc.2.2.2, simulateQ_bind] at hrej
      obtain ⟨π, hπ, hrej⟩ := Option.bind_eq_some_iff.mp hrej
      rw [verifier_eq] at hrej
      exact one_le_powPot_at (Prover.childFor_trace hc.1 hc.2.1 hc.2.2.1 hc.2.2.2).1 (by norm_num)
        hπ hrej
  rw [← hE, ← prEvent_map, ← romStep_eq] at h3
  exact h1.trans (h2.trans ((add_le_add h3 le_rfl).trans (completenessErrors_le Q)))

end LeanVM

end
