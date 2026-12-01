module

public import Statement.LeanVm
public import LeanVM.Prover.EndChild
public import LeanVM.Protocol.Rpm.Generic
import Common.Linear
import LeanVM.Protocol.ErrorBounds
import LeanVM.Protocol.EndToEnd.Complete.Theorem
import LeanVM.Protocol.LeanIsa.Complete

@[expose] public section

/-!
# Adaptive completeness

`LeanVM.adaptiveCompleteness_holds : AdaptiveCompleteness` (`Statement/LeanVm.lean`): an
adversary querying `π` and `π⁻¹` chooses the statement, the execution and the rate. The proof is
that of `completeness_holds` with the adversary in front:

* the experiment is, in distribution, the adversary's run followed by the honest prover and the
  verifier with the two calls (`adaptiveExperiment_evalDistEq`), no proof the empty proof
  (`proveThenVerify`);
* the adversary's coins do not help (`Rpm.rpmRun_le_det`), and `Rpm.detRun_le_rom` moves the
  experiment to the two random oracles, at a cost of `rpmError (Q + completenessPermCalls)`: the
  honest prover and the verifier follow the duplex discipline with at most `completenessPermCalls`
  permutation calls on every choice;
* there, the potential `powPot` of the oracles' log, which sums over the proof-of-work positions in
  the log the chance that the untried nonces all fail, whoever queried them, is at least `1` where
  the honest prover's proof of a valid choice is rejected (`one_le_powPot_at`), and each of the
  `Q + completenessQueries` queries raises it by at most `missK 27 ^ 2^35`
  (`Rom.prEvent_romExperiment_le_powPot`).

The bound is `adaptiveCompletenessBound Q` (`adaptiveError_le`); it is at most `2^-256`
at `Q = 0` (`adaptiveCompletenessBound_zero_le`), so adaptive completeness implies completeness
(`completeness_of_adaptiveCompleteness`), and below `1` for `Q ≤ 2^252`
(`adaptiveCompletenessBound_lt_one`).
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
theorem one_le_powPot_at {prog : LeanIsaProgram} {input : PublicInput} {t : Execution prog}
    {ρ : ℕ} {w : EnsembleWitness (leanIsaEnsemble prog t.logMemorySize)} {s : Sizes}
    (hw : HonestFor prog input t ρ w s) {fuel : ℕ} (hfuel : fuel ≤ 2 ^ 64) (hfuel0 : fuel ≠ 0)
    {ℓ : Log} {π : Proof}
    (hA : simulateQ (lookImpl ℓ) (Rom.honestComp (leanVmSeed (bytecodeWords prog)
      (publicInputDigest input)) (leanVmVerifierProgram (bytecodeWords prog)
        (publicInputDigest input)) (leanVmProver prog s ρ (stackOf prog s w)) fuel) = some π)
    (hV : simulateQ (lookImpl ℓ) (verifierComp (leanVmSeed (bytecodeWords prog)
      (publicInputDigest input)) (leanVmVerifierProgram (bytecodeWords prog)
        (publicInputDigest input)) π) = some false) :
    1 ≤ powPot 27 fuel ℓ := by
  obtain ⟨hρ, hw', hs', hadm', -⟩ := hw
  have hrun := runI_leanVmProgram hadm' hρ (m3Honest_stackOf hw' hs')
  generalize leanVmProver prog s ρ (stackOf prog s w) = S at hrun hA
  exact Rom.one_le_powPot_of_look hfuel hfuel0 (Sound.grindThenSample_leanVmProgram _ _)
    (fun chal ↦ (hrun chal).1) (fun chal ↦ (hrun chal).2)
    (fun _ _ _ hg _ ↦ ((moves_leanVm_twentySeven prog _).after hg).1) hA hV

end LeanVM.Protocol.EndToEnd.Complete

namespace LeanVM.Rpm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Protocol.EndToEnd.Complete
open LeanVM.Prover
open Common (RandomPermutationOracles queryPermutation lazyRandomPermutationOracles
  runWithRandomPermutation two_pow_mul_inv_pow inv_two_pow_le_of_le)
open LeanVM.Protocol.LeanIsa (stackOf)
open LeanVM.Protocol.Compile.Rom (missK missProb missK_le_sq missProb_pow_four_le)

/-! ## The honest prover then the verifier, on a choice -/

/-- The honest prover then the verifier on a choice, with the two calls; no proof is the empty
proof. -/
def proveThenVerify (c : CompletenessChoice) : OracleComp KeccakCalls Bool :=
  (·.getD ⟨[], []⟩) <$> proverWithHash c.program c.input c.execution c.ρ (2 ^ 35) >>=
    verifierWithHash callKeccak256 callKeccakF1600 c.program c.input

/-- On a valid choice within the cap, the honest prover is the specification's at the execution's
witness. -/
private theorem proveThenVerify_valid {c : CompletenessChoice}
    (hv : ValidExecution c.program c.input c.execution) (hcap : c.execution.committedSize ≤ 2 ^ 30)
    (hρ : 1 ≤ c.ρ ∧ c.ρ ≤ 4) :
    proveThenVerify c =
      Rom.honestComp (leanVmSeed (bytecodeWords c.program) (publicInputDigest c.input))
        (leanVmVerifierProgram (bytecodeWords c.program) (publicInputDigest c.input))
        (leanVmProver c.program (traceSizes c.program c.input c.execution) c.ρ
          (stackOf c.program (traceSizes c.program c.input c.execution)
            (traceWitness c.program c.input c.execution))) (2 ^ 35) >>=
        verifierWithHash callKeccak256 callKeccakF1600 c.program c.input := by
  rw [proveThenVerify, proverWithHash, prove_eq_honestComp hv hcap hρ, ← honestComp_eq_getD]

/-- On every choice, the honest prover then the verifier: the verifier on the empty proof, or the
specification's honest prover at a child's witness then the verifier. -/
theorem proveThenVerify_cases (c : CompletenessChoice) :
    proveThenVerify c = verifierWithHash callKeccak256 callKeccakF1600 c.program c.input ⟨[], []⟩ ∨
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
      (verifierWithHash callKeccak256 callKeccakF1600 c.program c.input proof) 13708 := by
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
def proveThenVerify? (c : CompletenessChoice) : OracleComp KeccakCalls Bool := do
  match ← proverWithHash c.program c.input c.execution c.ρ (2 ^ 35) with
  | none => pure false
  | some proof => verifierWithHash callKeccak256 callKeccakF1600 c.program c.input proof

/-- The prover then the verifier over `π`, against the lazy permutation, is `proveThenVerify?`
against the model's answers to the two calls. -/
private theorem lazy_proveThenVerify (c : CompletenessChoice) :
    simulateQ lazyRandomPermutationOracles (do
        match ← Prover.prove queryPermutation c.program c.input c.execution c.ρ (2 ^ 35) with
        | none => pure false
        | some proof => leanVmVerifier queryPermutation c.program c.input proof) =
      simulateQ keccakCallsOverRandomPermutation (proveThenVerify? c) := by
  rw [← simulateQ_lazy_keccakCallsOverQueryPermutation, proveThenVerify?, prover_queryPermutation]
  congr 1
  rw [simulateQ_bind]
  congr 1
  funext x
  cases x <;> simp only [simulateQ_pure, verifier_queryPermutation]

/-- The experiment's body on a choice `c` is `(c, ·)` mapped over the verdict. -/
private theorem bind_return_choice_eq (c : CompletenessChoice) :
    (do
      let accepted ← match ← Prover.prove queryPermutation c.program c.input c.execution c.ρ
          (2 ^ 35) with
        | none => pure false
        | some proof => leanVmVerifier queryPermutation c.program c.input proof
      return (c, accepted) : OracleComp RandomPermutationOracles (CompletenessChoice × Bool)) =
    (fun v ↦ (c, v)) <$> (do
      match ← Prover.prove queryPermutation c.program c.input c.execution c.ρ (2 ^ 35) with
      | none => pure false
      | some proof => leanVmVerifier queryPermutation c.program c.input proof) := by
  rw [map_bind]
  congr 1
  funext x
  cases x <;> simp only [map_pure, bind_pure_comp]

/-- **The experiment over `π` is the adversary's run, then the honest prover and the verifier with
the two calls.** -/
private theorem adaptiveExperiment_eq (B : CompletenessAdversary) :
    adaptiveCompletenessExperiment B (fun c ↦
        Prover.prove queryPermutation c.program c.input c.execution c.ρ (2 ^ 35)) =
      (simulateQ loggedRandomPermutationOracles B).run ([], []) >>= fun p ↦
        (fun v ↦ (p.1, v)) <$>
          (simulateQ keccakCallsOverRandomPermutation (proveThenVerify? p.1)).run' p.2.1 := by
  have hsplit : ∀ f : CompletenessChoice → OracleComp RandomPermutationOracles
      (CompletenessChoice × Bool), (simulateQ lazyRandomPermutationOracles (B >>= f)).run' [] =
        (simulateQ lazyRandomPermutationOracles B).run [] >>= fun p ↦
          (simulateQ lazyRandomPermutationOracles (f p.1)).run' p.2 := by
    intro f
    simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  rw [adaptiveCompletenessExperiment, runWithRandomPermutation, hsplit,
    ← logged_run_forget B [] [], bind_map_left]
  refine bind_congr fun p ↦ ?_
  dsimp only
  refine (congrArg (fun X ↦ (simulateQ lazyRandomPermutationOracles X).run' p.2.1)
    (bind_return_choice_eq p.1)).trans ?_
  rw [simulateQ_map, lazy_proveThenVerify, StateT.run'_eq, StateT.run'_eq, StateT.run_map,
    Functor.map_map, Functor.map_map]

/-- **The experiment over `π` is, in distribution, the adversary then `proveThenVerify`**: no
proof is a rejection, as the empty proof's is (`noProof_evalDistEq`). -/
theorem adaptiveExperiment_evalDistEq (B : CompletenessAdversary) :
    adaptiveCompletenessExperiment B (fun c ↦
        Prover.prove queryPermutation c.program c.input c.execution c.ρ (2 ^ 35)) =ᵈ
      Prod.fst <$> runAdversaryThen B proveThenVerify := by
  rw [adaptiveExperiment_eq]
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

/-- `(1 - 2^-27 (1 - 2^-64))^(2^35) ≤ 2^-320`: `missK 27 ≤ (1 - 2^-28)^2` and
`(1 - 2^-28)^(2^36) ≤ 2^-320`. -/
private theorem missK_pow_le : missK 27 ^ (2 ^ 35) ≤ (2 : ℝ≥0∞)⁻¹ ^ 320 := by
  have h := missProb_pow_four_le 28 64
  rw [show 2 ^ 28 * 4 * 64 = 2 * 2 ^ 35 by norm_num, pow_mul (missProb 28) 2 (2 ^ 35)] at h
  exact (pow_le_pow_left₀ bot_le missK_le_sq _).trans h

/-- Two equal powers of `2⁻¹` add to the next. -/
theorem inv_two_pow_add_self (n : ℕ) :
    (2 : ℝ≥0∞)⁻¹ ^ (n + 1) + (2 : ℝ≥0∞)⁻¹ ^ (n + 1) = (2 : ℝ≥0∞)⁻¹ ^ n := by
  rw [pow_succ, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]

/-- The bound where `Q + 2^52 ≤ 2^a` and `Q + 2^82 ≤ 2^b`: at most
`2^-(320 - a) + 2^-(508 - 2b)`. -/
private theorem adaptiveCompletenessBound_le_of {Q a b : ℕ} (ha : Q + 2 ^ 52 ≤ 2 ^ a)
    (ha' : a ≤ 320) (hb : Q + 2 ^ 82 ≤ 2 ^ b) (hb' : 2 * b ≤ 508) :
    adaptiveCompletenessBound Q ≤ (2 : ℝ≥0∞)⁻¹ ^ (320 - a) + (2 : ℝ≥0∞)⁻¹ ^ (508 - 2 * b) := by
  have ha2 : (Q + 2 ^ 52 : ℝ≥0∞) ≤ 2 ^ a := by exact_mod_cast ha
  have hb2 : (Q + 2 ^ 82 : ℝ≥0∞) ≤ 2 ^ b := by exact_mod_cast hb
  calc adaptiveCompletenessBound Q
      ≤ (2 : ℝ≥0∞) ^ a * (2 : ℝ≥0∞)⁻¹ ^ 320 + ((2 : ℝ≥0∞) ^ b) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 508 := by
        unfold adaptiveCompletenessBound
        gcongr
    _ = (2 : ℝ≥0∞)⁻¹ ^ (320 - a) + (2 : ℝ≥0∞)⁻¹ ^ (508 - 2 * b) := by
        rw [← pow_mul, mul_comm b 2, ← two_pow_mul_inv_pow a (320 - a), Nat.add_sub_cancel' ha',
          ← two_pow_mul_inv_pow (2 * b) (508 - 2 * b), Nat.add_sub_cancel' hb']

/-- **The bound is at most `2^-256` at `Q = 0`.** -/
theorem adaptiveCompletenessBound_zero_le : adaptiveCompletenessBound 0 ≤ (2 : ℝ≥0∞)⁻¹ ^ 256 := by
  refine (adaptiveCompletenessBound_le_of (a := 52) (b := 82) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).trans ?_
  calc (2 : ℝ≥0∞)⁻¹ ^ (320 - 52) + (2 : ℝ≥0∞)⁻¹ ^ (508 - 2 * 82)
      ≤ (2 : ℝ≥0∞)⁻¹ ^ 257 + (2 : ℝ≥0∞)⁻¹ ^ 257 :=
        add_le_add (inv_two_pow_le_of_le (by norm_num)) (inv_two_pow_le_of_le (by norm_num))
    _ = (2 : ℝ≥0∞)⁻¹ ^ 256 := inv_two_pow_add_self 256

/-- **The bound is below `1` for `Q ≤ 2^252`.** -/
theorem adaptiveCompletenessBound_lt_one {Q : ℕ} (hQ : Q ≤ 2 ^ 252) :
    adaptiveCompletenessBound Q < 1 := by
  have h : ∀ k ≤ 252, Q + 2 ^ k ≤ 2 ^ 253 := fun k hk ↦ by
    rw [pow_succ, mul_two]
    exact Nat.add_le_add hQ (Nat.pow_le_pow_right two_pos hk)
  refine (adaptiveCompletenessBound_le_of (h 52 (by norm_num)) (by norm_num) (h 82 (by norm_num))
    (by norm_num)).trans_lt ?_
  calc (2 : ℝ≥0∞)⁻¹ ^ (320 - 253) + (2 : ℝ≥0∞)⁻¹ ^ (508 - 2 * 253)
      ≤ (2 : ℝ≥0∞)⁻¹ ^ 2 + (2 : ℝ≥0∞)⁻¹ ^ 2 :=
        add_le_add (inv_two_pow_le_of_le (by norm_num)) (inv_two_pow_le_of_le (by norm_num))
    _ = (2 : ℝ≥0∞)⁻¹ := (inv_two_pow_add_self 1).trans (pow_one _)
    _ < 1 := ENNReal.inv_lt_one.2 ENNReal.one_lt_two

/-- **The bound the proof establishes is within the statement's**: the random-oracle term at most
`(Q + 2^52) · 2^-320`, the transfer's at most `(Q + 2^82)^2 · 2^-508`. -/
theorem adaptiveError_le (Q : ℕ) :
    ((Q + completenessQueries (2 ^ 35) : ℕ) : ℝ≥0∞) * missK 27 ^ (2 ^ 35) +
        rpmError (Q + completenessPermCalls (2 ^ 35)) ≤
      adaptiveCompletenessBound Q := by
  have hq : completenessQueries (2 ^ 35) ≤ 2 ^ 52 := by norm_num [completenessQueries]
  have hp : completenessPermCalls (2 ^ 35) ≤ 2 ^ 82 := by
    norm_num [completenessPermCalls, completenessQueries]
  have hq' : ((Q + completenessQueries (2 ^ 35) : ℕ) : ℝ≥0∞) ≤ Q + 2 ^ 52 := by
    exact_mod_cast Nat.add_le_add_left hq Q
  have hp' : ((Q + completenessPermCalls (2 ^ 35) : ℕ) : ℝ≥0∞) ≤ Q + 2 ^ 82 := by
    exact_mod_cast Nat.add_le_add_left hp Q
  rw [adaptiveCompletenessBound, rpmError, ENNReal.div_eq_inv_mul, ENNReal.inv_pow,
    mul_comm _ (_ ^ 2)]
  exact add_le_add (mul_le_mul' hq' missK_pow_le)
    (mul_le_mul' (pow_le_pow_left₀ bot_le hp' 2) le_rfl)

end LeanVM.Rpm

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Protocol.EndToEnd.Complete
open LeanVM.Rpm
open Common (RandomPermutationOracles queryPermutation lazyRandomPermutationOracles)

/-- **Adaptive completeness holds** (in the random-permutation model), for the honest prover
`LeanVM.Prover.prove`. -/
theorem adaptiveCompleteness_holds : AdaptiveCompleteness := by
  intro B Q hB
  -- the choice is valid
  let good : CompletenessChoice → Prop := fun c ↦ ValidExecution c.program c.input c.execution ∧
    c.execution.committedSize ≤ 2 ^ 30 ∧ 1 ≤ c.ρ ∧ c.ρ ≤ 4
  -- the statement's event
  let E : CompletenessChoice × Bool → Prop := fun z ↦
    ValidExecution z.1.program z.1.input z.1.execution ∧ z.1.execution.committedSize ≤ 2 ^ 30 ∧
      1 ≤ z.1.ρ ∧ z.1.ρ ≤ 4 ∧ z.2 = false
  rw [(adaptiveExperiment_evalDistEq B).prEvent_eq, prEvent_map]
  obtain ⟨A, hA, h1⟩ := rpmRun_le_det hB proveThenVerify E
  obtain ⟨A', hA', h2⟩ := detRun_le_rom A proveThenVerify duplexVm_proveThenVerify hA
    isWeightBound_proveThenVerify E
  have hE : (fun w : (CompletenessChoice × Bool) × KeccakCalls.QueryCache ↦ E w.1) =
      fun w ↦ good w.1.1 ∧ w.1.2 = false :=
    funext fun w ↦ propext (by simp only [E, good, and_assoc])
  have h3 := Rom.prEvent_romExperiment_le_powPot (bits := 27) (fuel := 2 ^ 35) (by norm_num)
    (by norm_num) A' proveThenVerify hA' isTotalQueryBound_proveThenVerify good
    fun ℓ c hc _ hrej ↦ by
      rw [proveThenVerify_valid hc.1 hc.2.1 hc.2.2, simulateQ_bind] at hrej
      obtain ⟨π, hπ, hrej⟩ := Option.bind_eq_some_iff.mp hrej
      rw [verifier_eq] at hrej
      exact one_le_powPot_at (Prover.childFor_trace hc.1 hc.2.1 hc.2.2).1 (by norm_num)
        (by norm_num) hπ hrej
  rw [← hE, ← prEvent_map, ← romStep_eq] at h3
  exact h1.trans (h2.trans ((add_le_add h3 le_rfl).trans (adaptiveError_le Q)))

/-- **Adaptive completeness implies completeness**: the adversary that outputs the statement,
the execution and the rate without a query, at `Q = 0`, where the bound is at most `2^-256`. -/
theorem completeness_of_adaptiveCompleteness (h : AdaptiveCompleteness) : Completeness := by
  intro program input execution ρ hv hcap hρ
  have hexp : adaptiveCompletenessExperiment (pure ⟨program, input, execution, ρ⟩) (fun choice ↦
      Prover.prove queryPermutation choice.program choice.input choice.execution choice.ρ
        (2 ^ 35)) =
      (fun v ↦ (⟨program, input, execution, ρ⟩, v)) <$> completenessExperiment program input
        (Prover.prove queryPermutation program input execution ρ (2 ^ 35)) := by
    unfold adaptiveCompletenessExperiment completenessExperiment Common.runWithRandomPermutation
    rw [pure_bind, StateT.run'_eq, StateT.run'_eq, Functor.map_map]
    refine (congrArg (fun X ↦ (fun x ↦ x.1) <$> (simulateQ lazyRandomPermutationOracles X).run [])
      (bind_return_choice_eq ⟨program, input, execution, ρ⟩)).trans ?_
    rw [simulateQ_map, StateT.run_map, Functor.map_map]
    rfl
  have h0 := h (pure ⟨program, input, execution, ρ⟩) 0 trivial
  rw [hexp, prEvent_map] at h0
  refine le_trans (le_of_eq ?_) (h0.trans adaptiveCompletenessBound_zero_le)
  simp only [hv, hcap, hρ.1, hρ.2, true_and]

end LeanVM

end
