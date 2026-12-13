module

public import Zkvm.Prover.Complete
public import Executable.Prover.Assemble
public import Theory.Executable.Prover
public import Executable.FiatShamir.WithHashProver

/-!
# The executable prover

The executable prover is an honest prover (`completeness_holds_vcv`, `Zkvm/EndToEnd/Instance.lean`, covers it): its script is honest (`executableScript_isHonest`: at the execution's witness it makes the specification's moves, `corr_honestScript`, `Executable/Prover/Assemble.lean`, and the specification's honest script follows the verifier program to acceptance), and `prove` is that script compiled (`proveRunsExecutableScript_holds`). With the oracle calls, `proveWithHash` is the specification's honest prover at the execution's witness (`prove_eq_honestComp`), which the guest's completeness reads (`apps/aggregation/Guest/Prover/EndExec.lean`).
-/

@[expose] public section

namespace LeanVM.Prover

open Snark Snark.Prover
open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol Iop Common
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

/-- **Elsewhere the prover makes no proof**: off a valid execution within the cap at a valid rate,
`proveWithHash` returns `none` without a call. -/
theorem proveWithHash_eq_none {ρ : ℕ}
    (h : ¬ (ValidExecution prog input t ∧ t.committedSize ≤ 2 ^ 30 ∧ 1 ≤ ρ ∧ ρ ≤ 4)) (fuel : ℕ) :
    proveWithHash callKeccak256 callKeccakF1600 prog input t ρ fuel = pure none := by
  unfold proveWithHash
  cases hW : witness? prog input t with
  | none => rfl
  | some W =>
    have hs := (isSome_witness?_iff prog input t).mp (by rw [hW]; rfl)
    have hρ : ¬ (1 ≤ ρ ∧ ρ ≤ 4) := fun hρ ↦ h ⟨hs.1, hs.2, hρ⟩
    simp only [hρ, ↓reduceIte]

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
  obtain ⟨b, hb, -, -, hbt⟩ := Iop.Prover.interact_of_follows chal _ _ []
    (follows_leanVmProgram hadm hρ hq.1 (zeroPastBlocks_stackOf _) _ (leanVmPhases_honest hadm hq))
  simp only [executableScript, hW]
  change VerifierProgram.interact chal
    (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) _ [] = _
  rw [interact_corr chal _ _ _ [] (corr_honestScript hv hcap hρ hspec), hb, hbt]

/-- **The executable prover is its script compiled**: on a valid execution within the cap, at a
valid rate, `prove` is `runProver executableScript`. -/
theorem proveRunsExecutableScript_holds : ProveRunsExecutableScript := by
  intro m _ F prog input t ρ fuel hv hcap hρ
  obtain ⟨W, hW, -⟩ := witness?_spec hv hcap
  simp only [prove, runProver, executableScript, hW, hρ, and_self, ↓reduceIte]
  rfl

end Prove

end LeanVM.Prover

end
