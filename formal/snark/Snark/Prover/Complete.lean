module

public import Snark.EndToEnd.LeanVMRpm
public import Snark.FiatShamir.WithHash
public import Snark.Prover.Assemble
public import Snark.FiatShamir.ExperimentBridge

-- LeanVM/Prover/Complete.lean
section

@[expose] public section

/-!
# Completeness for every honest prover

A prover is a script (`LeanVM.ProverScript`), honest when the interactive run of the verifier
program against it accepts for every choice of challenges (`LeanVM.IsHonest`). Compiled with the
two calls (`scriptProverWithHash`), it is the specification's honest prover (`Rom.honestComp?`) of
the strategy that replays it (`runScript_eq_proveM`), and that strategy wins every interactive run
with well-shaped words (`wins_of_alwaysAccepts`). That is all the random-oracle and
random-permutation bounds need of a prover: the proofs of work, the duplex discipline and the
permutation calls are bounded by the verifier program's moves (`Rpm.completenessRpm_of_wins`).

* `completeness_of_spec`: if on every valid execution within the limits and the cap, at a valid
  rate, `A` is the specification of a strategy that always wins (`SpecOnValid`), `A` is complete
  in the experiment with the two calls, with the bound `2^-256` (`completenessRpm_of_wins`,
  `completenessRpm_le`).
* `specOnValid_of_isHonest`: an honest prover, compiled, is such an `A`.

The prover may make no proof (`none`); the experiments count that a rejection. The verifier
rejects the empty proof too, once it has its seed (`verifierWithHash_empty`), so in distribution an
experiment is the one with the empty proof in place of `none` (`noProof_evalDistEq`), and with it
`Rom.honestComp?` is `Rom.honestComp` (`honestComp_eq_getD`), where the theorems of the
random-permutation model apply.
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

/-- **The prover is the specification's honest prover of a strategy that always wins**, on every
valid execution within leanVM's limits and the verifier's cap, at a valid rate: of a strategy
that wins every interactive run of the verifier program, committing well-shaped words. -/
def SpecOnValid (A : HonestProverWithHash) : Prop :=
  ∀ (prog : LeanIsaProgram) (input : PublicInput) (t : Execution prog) (ρ fuel : ℕ),
    ValidExecution prog input t → WithinLimits t → t.committedSize ≤ 2 ^ 30 → 1 ≤ ρ ∧ ρ ≤ 4 →
    ∃ S : Strategy,
      (∀ chal, runI (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) S chal =
          some true ∧
        shapedI (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) S chal) ∧
      A prog input t ρ fuel = Rom.honestComp? (leanVmSeed (bytecodeWords prog) (publicInputDigest
          input))
        (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) S fuel

/-- **Completeness for a prover that is the specification of a strategy that always wins**, in the
experiment with the two calls. No proof is a rejection, as the empty proof's is
(`noProof_evalDistEq`). -/
theorem completeness_of_spec (A : HonestProverWithHash) (hA : SpecOnValid A) :
    CompletenessWithHash A := by
  intro prog input t ρ hv hl hbudget hρ
  obtain ⟨S, hS, hAS⟩ := hA prog input t ρ (2 ^ 35) hv hl hbudget hρ
  refine le_of_eq_of_le ((noProof_evalDistEq keccakCallsOverRandomPermutation _ _ _
    (verifierWithHash_empty _ _ prog input) []).prEvent_eq (· = false)) ?_
  rw [hAS, ← honestComp_eq_getD]
  exact (Rpm.completenessRpm_of_wins S hS (by norm_num)).trans Rpm.completenessRpm_le

/-- **An honest prover, compiled with the two calls, is the specification's honest prover of its
replay** (`runScript_eq_proveM`), which always wins (`wins_of_alwaysAccepts`). -/
theorem specOnValid_of_isHonest {P : ProverScript} (hP : IsHonest P) :
    SpecOnValid (scriptProverWithHash P) := by
  intro prog input t ρ fuel hv hl hcap hρ
  refine ⟨Whir.Complete.Strategy.ofScript (P prog input t ρ) 0,
    Whir.Complete.wins_of_alwaysAccepts (hP prog input t ρ hv hl hcap hρ), ?_⟩
  simp only [scriptProverWithHash, runProverWithHash, Rom.honestComp?, seedRun_leanVmSeed]
  refine congrArg (fun k : KeccakState → OracleComp KeccakCalls (Option Proof) ↦
    seedWithHash callKeccak256 callKeccakF1600 (bytecodeWords prog) (publicInputDigest input) >>= k)
    (funext fun seed ↦ ?_)
  exact runScript_eq_proveM _ _ _ _ _ _

end LeanVM.Prover

end

end

-- LeanVM/Prover/End.lean
section

@[expose] public section

/-!
# The completeness end theorems

`LeanVM.completeness_holds : Completeness`: every honest prover, compiled, is complete
(`completeness_of_spec`, `specOnValid_of_isHonest`, above). The executable prover is an instance:
its script is honest (`executableScript_isHonest`: at the execution's witness it makes the
specification's moves, `corr_honestScript`, `Snark/Prover/Assemble.lean`, and the specification's
honest script follows the verifier program to acceptance), and `prove` is that script compiled
(`proveRunsExecutableScript_holds`). With the oracle calls, `proveWithHash` is the specification's
honest prover at the execution's witness (`prove_eq_honestComp`), which the guest's
`GuestChildComplete` reads (`aggregation/Aggregation/Prover/EndChild.lean`).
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

attribute [local irreducible] honestScript honestProver leanVmPhases in
/-- **The executable prover's script is honest**: at the execution's witness it makes the moves
of the specification's honest script (`corr_honestScript`), which follows the verifier program to
acceptance (`follows_leanVmProgram`), so it wins every interactive run (`interact_corr`,
`interact_of_follows`). -/
theorem executableScript_isHonest : IsHonest executableScript := by
  intro prog input t ρ hv _ hcap hρ chal
  obtain ⟨W, hW, hspec⟩ := witness?_spec hv hcap
  obtain ⟨⟨-, hw, hs, hadm, -⟩, -⟩ := childFor_trace hv hcap hρ
  have hq := m3Honest_stackOf hw hs
  obtain ⟨b, hb, -, -, hbt⟩ := Whir.Complete.interact_of_follows chal _ _ []
    (follows_leanVmProgram hadm hρ hq.1 _ (leanVmPhases_honest hadm hq))
  simp only [executableScript, hW]
  rw [interact_corr chal _ _ _ [] (corr_honestScript hv hcap hρ hspec), hb, hbt]

/-- **The executable prover is its script compiled**: on a valid execution within the cap, at a
valid rate, `prove` is `runProver executableScript`. -/
theorem proveRunsExecutableScript_holds : ProveRunsExecutableScript := by
  intro m _ F prog input t ρ fuel hv hcap hρ
  obtain ⟨W, hW, -⟩ := witness?_spec hv hcap
  simp only [prove, runProver, executableScript, hW, hρ, and_self, ↓reduceIte]

end Prove

end LeanVM.Prover

namespace LeanVM

open LeanVM.Prover

/-- **Completeness holds** (in the random-permutation model), for every honest prover: its
experiment is the one with the two calls (`completenessFor_of_withHash`), where it is the
specification of a strategy that always wins (`specOnValid_of_isHonest`, `completeness_of_spec`). -/
theorem completeness_holds : Completeness := fun P hP ↦
  completenessFor_of_withHash P (completeness_of_spec _ (specOnValid_of_isHonest hP))

end LeanVM

end

end
