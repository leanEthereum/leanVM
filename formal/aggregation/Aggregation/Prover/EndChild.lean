module

public import Snark.EndToEnd.LeanVMRpm
public import Snark.FiatShamir.WithHash
public import Snark.Prover.Assemble
public import Snark.FiatShamir.ExperimentBridge
public import Aggregation.Guest.Child.Deployed
public import Aggregation.Guest.WithHash
public import Aggregation.Guest.ExperimentBridge
public import Aggregation.Guest.AcceptableChild

-- LeanVM/Prover/Complete.lean
section

@[expose] public section

/-!
# Completeness for a prover that is the specification at a witness

The completeness theorem (`LeanVM.completeness_holds`) is proved for a prover that chooses a
witness classically (`honestComp`). Its proof needs of the prover only that, on the executions it
speaks of, it is the specification's honest prover (`Rom.honestComp?` at leanVM's seed and
program, with the strategy `leanVmProver prog s ρ (stackOf prog s w)`) at some witness `w` at
sizes `s` that is honest (`HonestFor`). Here it is restated for any such prover `A`:

* `completeness_of_spec`: if on every valid execution within the cap, at a valid rate, `A` is the
  specification at an honest witness, then the body of `LeanVM.Completeness` holds for `A`, with
  the same bound `2^-256` (`completenessRpm_at`, `completenessRpm_le`).

The prover may make no proof (`none`); the experiments count that a rejection. The verifier
rejects the empty proof too, once it has its seed (`verifierWithHash_empty`), so in distribution an experiment is the one with the empty
proof in place of `none` (`noProof_evalDistEq`), and with it `Rom.honestComp?` is
`Rom.honestComp` (`honestComp_eq_getD`), where the theorems of the random-permutation model
apply.
-/

namespace LeanVM.Prover

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec
open scoped ENNReal

/-! ## No proof is a rejection -/

section Empty

variable {m : Type → Type} [Monad m] [LawfulMonad m] (H : Bytes → m Digest)
  (F : KeccakState → m KeccakState)

/-- **No program reading first accepts the empty proof**: it rejects, with no call. -/
theorem runProof_read_empty (k : E → VerifierProgram Bool) (sd : KeccakState) :
    runProofWithHash H F (VerifierProgram.read k) sd ⟨[], []⟩ = pure false := by
  simp only [runProofWithHash, runWithHash, pure_bind]

/-- The verifier's program reads first. -/
theorem leanVmProgram_read (bytecode : List K) (publicInput : Digest) :
    ∃ k, leanVmVerifierProgram bytecode publicInput = VerifierProgram.read k :=
  ⟨_, rfl⟩

/-- **The verifier rejects the empty proof**, once it has its seed. -/
theorem verifierWithHash_empty (prog : LeanIsaProgram) (input : PublicInput) :
    verifierWithHash H F prog input ⟨[], []⟩ =
      seedWithHash H F (bytecodeWords prog) (publicInputDigest input) >>= fun _ ↦ pure false := by
  obtain ⟨k, hk⟩ := leanVmProgram_read (bytecodeWords prog) (publicInputDigest input)
  simp only [verifierWithHash, verifyWithHash, hk, runProof_read_empty]

end Empty

/-- **No proof is a rejection**: where the verifier `V` rejects the empty proof after some calls
`Y`, the experiment that fails when the prover `X` makes no proof is, in distribution, the one
that runs `V` on the empty proof instead, against any stateful implementation of the calls. -/
theorem noProof_evalDistEq {σ α : Type} (impl : QueryImpl KeccakCalls (StateT σ ProbComp))
    (X : OracleComp KeccakCalls (Option Proof)) (V : Proof → OracleComp KeccakCalls Bool)
    (Y : OracleComp KeccakCalls α) (hV : V ⟨[], []⟩ = Y >>= fun _ ↦ pure false) (s : σ) :
    (simulateQ impl (do
      match ← X with
      | none => pure false
      | some proof => V proof)).run' s =ᵈ
      (simulateQ impl ((·.getD ⟨[], []⟩) <$> X >>= V)).run' s := by
  rw [bind_map_left]
  simp only [simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  refine EvalDistEq.bind_right _ fun ⟨r, s'⟩ ↦ ?_
  cases r with
  | none =>
    simp only [Option.getD_none, hV, simulateQ_bind, simulateQ_pure, StateT.run_bind,
      StateT.run_pure, map_bind, map_pure]
    refine EvalDistEq.of_evalDist_eq ?_
    rw [OracleComp.evalDist_bind_const]
  | some p => exact EvalDistEq.rfl

/-- **The prover is the specification at an honest witness** on every valid execution within the
verifier's cap, at a valid rate. -/
def SpecOnValid (A : HonestProverWithHash) : Prop :=
  ∀ (prog : LeanIsaProgram) (input : PublicInput) (t : Execution prog) (ρ fuel : ℕ),
    ValidExecution prog input t → t.committedSize ≤ 2 ^ 30 → 1 ≤ ρ ∧ ρ ≤ 4 →
    ∃ w s, HonestFor prog input t ρ w s ∧
      A prog input t ρ fuel = Rom.honestComp? (leanVmSeed (bytecodeWords prog) (publicInputDigest
          input))
        (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input))
        (leanVmProver prog s ρ (stackOf prog s w)) fuel

/-- **Completeness for a prover that is the specification at an honest witness**: the body of
`LeanVM.Completeness` for `A`. No proof is a rejection, as the empty proof's is
(`noProof_evalDistEq`). -/
theorem completeness_of_spec (A : HonestProverWithHash) (hA : SpecOnValid A) :
    ∀ (prog : LeanIsaProgram) (input : PublicInput) (t : Execution prog) (ρ : ℕ),
      ValidExecution prog input t → t.committedSize ≤ 2 ^ 30 → 1 ≤ ρ ∧ ρ ≤ 4 →
      Pr{let v ← verifierCompletenessExperimentWithHash A prog input t ρ (2 ^ 35)}[v = false] ≤
        (2 : ℝ≥0∞)⁻¹ ^ 256 := by
  intro prog input t ρ hv hbudget hρ
  obtain ⟨w, s, hw, hAw⟩ := hA prog input t ρ (2 ^ 35) hv hbudget hρ
  refine le_of_eq_of_le ((noProof_evalDistEq keccakCallsOverRandomPermutation _ _ _
    (verifierWithHash_empty _ _ prog input) []).prEvent_eq (· = false)) ?_
  rw [hAw, ← honestComp_eq_getD]
  exact (Rpm.completenessRpm_at hw (by norm_num)).trans Rpm.completenessRpm_le

end LeanVM.Prover

end

end

-- LeanVM/Prover/End.lean
section

@[expose] public section

/-!
# The completeness end theorem

`LeanVM.Prover.prove`, the statement's executable honest prover with the oracle calls, is the
specification's honest prover at the execution's witness (`prove_eq_honestComp`, from
`corr_honestScript`, `Snark/Prover/Assemble.lean`), so the completeness theorem for such a prover
(`completeness_of_spec`, `Aggregation/Prover/EndChild.lean`) proves the end statement
`LeanVM.completeness_holds : Completeness`. The guest's, `GuestChildComplete`, is in
`EndChild.lean`.
-/

namespace LeanVM.Prover

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open OracleComp

section Prove

variable {prog : LeanIsaProgram} {input : PublicInput} {t : Execution prog}

/-- **The prover with the oracle calls is the specification** at the execution's witness: on a
valid execution within the cap at a valid rate, `proveWithHash callKeccak256 callKeccakF1600` is
`Rom.honestComp?` of the specification's honest strategy at `skelWitness`, its sizes and its
stack. -/
theorem prove_eq_honestComp (hv : ValidExecution prog input t) (hcap : t.committedSize ≤ 2 ^ 30)
    {ρ : ℕ} (hρ : 1 ≤ ρ ∧ ρ ≤ 4) (fuel : ℕ) :
    proveWithHash callKeccak256 callKeccakF1600 prog input t ρ fuel =
      Rom.honestComp? (leanVmSeed (bytecodeWords prog) (publicInputDigest input))
        (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input))
        (leanVmProver prog (traceSizes prog input t) ρ
          (stackOf prog (traceSizes prog input t) (traceWitness prog input t))) fuel := by
  obtain ⟨W, hW, hspec⟩ := witness?_spec hv hcap
  simp only [proveWithHash, hW, hρ, and_self, ↓reduceIte, Rom.honestComp?,
    seedRun_leanVmSeed]
  refine congrArg (fun k : KeccakState → OracleComp KeccakCalls (Option Proof) ↦
    seedWithHash callKeccak256 callKeccakF1600 (bytecodeWords prog) (publicInputDigest input) >>= k)
    (funext fun seed ↦ ?_)
  rw [runScript_corr callKeccak256 callKeccakF1600 fuel _ (corr_honestScript hv hcap hρ hspec) seed,
    runScript_eq_proveM]
  rfl

/-- The statement's honest prover is `prove` with the oracle calls. -/
abbrev oracleProver : HonestProverWithHash := LeanVM.proverWithHash

/-- **The hypothesis of the completeness theorem**: on valid executions within the cap at a
valid rate, the prover is the specification at an honest witness. -/
theorem specOnValid_prove_honest : SpecOnValid oracleProver :=
  fun _ _ _ _ fuel hv hcap hρ ↦
    ⟨_, _, (childFor_trace hv hcap hρ).1, prove_eq_honestComp hv hcap hρ fuel⟩

end Prove

end LeanVM.Prover

namespace LeanVM

open LeanVM.Prover

/-- Completeness in the experiment with the two calls, for the honest prover with them; the limits
are the committed-size cap's (`withinLimits_of_committedSize`), which the proof reads instead. -/
theorem completenessWithHash_holds : CompletenessWithHash :=
  fun prog input t ρ hv _ hs hρ ↦
    completeness_of_spec LeanVM.proverWithHash specOnValid_prove_honest prog input t ρ hv hs hρ

/-- **Completeness holds** (in the random-permutation model), for the honest prover
`LeanVM.Prover.prove`: its experiment is the one with the two calls
(`completeness_of_withHash`). -/
theorem completeness_holds : Completeness :=
  completeness_of_withHash completenessWithHash_holds

end LeanVM

end

end

-- Aggregation/Prover/EndChild.lean
section

@[expose] public section

/-!
# The honest prover's children

The statement's honest prover is the specification at a child's witness on every valid execution
within the cap, at a valid rate, and makes no proof elsewhere (`childSpec_prove`), so
`Child.childOk_of_spec` (`Aggregation/Guest/Child/Deployed.lean`) proves
`LeanVM.Guest.Budget.guest_child_complete : GuestChildComplete`. Where the verifier accepts the
honest proof, the deferring verifier accepts it with exactly one claim, a true one
(`LeanVM.verifyDeferred_of_leanVmVerifier`), so a child carrying it that `NodeRelation` admits has
a true fresh claim (`Completeness.freshClaim_holds_of_leanVmVerifier`, `Guest/HonestChildren.lean`).
-/

namespace LeanVM.Prover

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete LeanVM.Guest.Child

section Prove

/-- **Everywhere, the prover is the specification at a child's witness or makes no proof.** -/
theorem childSpec_prove (prog : LeanIsaProgram) (input : PublicInput) (t : Execution prog) (ρ
    fuel : ℕ) :
    ChildSpec oracleProver prog input t ρ fuel := by
  by_cases h : ValidExecution prog input t ∧ t.committedSize ≤ 2 ^ 30 ∧ 1 ≤ ρ ∧ ρ ≤ 4
  · exact .inr ⟨_, _, childFor_trace h.1 h.2.1 h.2.2, prove_eq_honestComp h.1 h.2.1 h.2.2 fuel⟩
  · left
    show proveWithHash callKeccak256 callKeccakF1600 prog input t ρ fuel = pure none
    unfold proveWithHash
    cases hW : witness? prog input t with
    | none => rfl
    | some W =>
      have hs := (isSome_witness?_iff prog input t).mp (by rw [hW]; rfl)
      have hρ : ¬ (1 ≤ ρ ∧ ρ ≤ 4) := fun hρ ↦ h ⟨hs.1, hs.2, hρ⟩
      simp only [hρ, ↓reduceIte]

end Prove

end LeanVM.Prover

namespace LeanVM

open LeanVM.Prover

/-- **The honest prover's proofs of guest executions are children the guest accepts**:
`GuestChildComplete` for `LeanVM.Prover.prove`. -/
theorem Guest.Budget.guest_child_complete : Guest.Completeness.GuestChildComplete := by
  intro child hHonest hShape hVerifies
  obtain ⟨hHolds, execution, ρ, hSome⟩ := hHonest
  rw [Guest.Budget.honestProofWithDeployedKeccak_eq_withHash] at hSome
  exact Guest.Child.childOk_of_spec (childSpec_prove _ _ execution ρ _) hShape hHolds hSome hVerifies

end LeanVM

end

end
