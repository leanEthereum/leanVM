module

public import LeanVM.Protocol.LeanVMRpm
public import LeanVM.Protocol.WithHash
public import LeanVM.Prover.Assemble
public import LeanVM.Protocol.ExperimentBridge

-- LeanVM/Prover/Complete.lean
section

@[expose] public section

/-!
# No proof is a rejection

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

variable {m : Type → Type} [Monad m] [LawfulMonad m] (H : Bytes → m Digest256)
  (F : KeccakState → m KeccakState)

/-- **No program reading first accepts the empty proof**: it rejects, with no call. -/
theorem runProof_read_empty (k : E → VerifierProgram Bool) (sd : KeccakState) :
    runProofWithHash H F (VerifierProgram.read k) sd ⟨[], []⟩ = pure false := by
  simp only [runProofWithHash, runWithHash, pure_bind]

/-- The verifier's program reads first. -/
theorem leanVmProgram_read (bytecode : List K) (publicInput : Digest256) :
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

end LeanVM.Prover

end

end

-- LeanVM/Prover/End.lean
section

@[expose] public section

/-!
# The executable prover is the specification

`LeanVM.Prover.prove`, the statement's executable honest prover with the oracle calls, is the
specification's honest prover at the execution's witness (`prove_eq_honestComp`, from
`corr_honestScript`, `LeanVM/Prover/Assemble.lean`), which the completeness theorem uses
(`LeanVM.completeness_holds`, `Protocol/EndToEnd/Complete/Rpm.lean`). The guest's,
`GuestChildComplete`, is in `EndChild.lean`.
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

end Prove

end LeanVM.Prover

end

end

-- LeanVM/Guest/Child/Honest.lean
section

namespace LeanVM.Guest.Child

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open LeanVM.Protocol.KeccakHash OracleComp OracleSpec
open Air.Flat (EnsembleWitness)

@[expose] public section

/-- The witness of a child's proof: an honest witness of the execution whose stacked size is the
execution's committed size. -/
def ChildFor (prog : LeanIsaProgram) (input : PublicInput) (t : Execution prog) (ρ : ℕ)
    (w : EnsembleWitness (leanIsaEnsemble prog t.logMemorySize)) (s : Sizes) : Prop :=
  HonestFor prog input t ρ w s ∧ (LeanIsa.blocks prog s).total = t.committedSize

/-- The specification's honest prover of a child at a witness: `Rom.honestComp?` at leanVM's
seed, program and the witness's strategy, or no proof. -/
abbrev ChildSpec (A : HonestProverWithHash) (prog : LeanIsaProgram) (input : PublicInput)
    (t : Execution prog) (ρ fuel : ℕ) : Prop :=
  A prog input t ρ fuel = pure none ∨ ∃ w s, ChildFor prog input t ρ w s ∧
    A prog input t ρ fuel = Rom.honestComp? (leanVmSeed (bytecodeWords prog) (publicInputDigest
        input))
      (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input))
      (leanVmProver prog s ρ (stackOf prog s w)) fuel

end

end LeanVM.Guest.Child

end

-- LeanVM/Prover/EndChild.lean
section

@[expose] public section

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

end
