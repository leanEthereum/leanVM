module

public import Zkvm.EndToEnd.LeanVMRpm
public import Zkvm.Prover.Assemble
public import Snark.Compiler.FiatShamir.Complete
public import Zkvm.EndToEnd.Argument
public import Zkvm.Statement.ExecutableProver
public import Zkvm.Verifier.Load
public import Zkvm.FiatShamir.WithHash
public import Zkvm.EndToEnd.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic

-- LeanVM/Prover/Complete.lean
open Snark Snark.Prover

section

@[expose] public section

/-!
# Completeness for every honest prover

leanVM is a Fiat-Shamir argument (`leanVmArgument`, `Zkvm/Statement/LeanVm.lean`) whose seeding
is valid (`leanVmSeeding_valid`, `Zkvm/EndToEnd/Argument.lean`), whose program
reads first (`leanVmProgram_read`) and, on every statement, costs at most `leanVmCost` quarters of
a call at commitment height `costHeight = 28`, commits at most `128` words wide and grinds at most
`27` bits, each proof of work followed by a challenge (`resources_leanVmProgram`). An honest
prover's script always wins the program (`IsHonest`), so the transform's completeness
(`genericComplete_holds`) bounds its rejection by `fsCompletenessError 28 leanVmCost 27 fuel`,
which is `completenessError fuel + rpmError (completenessPermCalls fuel)`
(`fsCompletenessError_leanVm`), at most `2^-256` at a fuel of `2^35` (`Rpm.completenessRpm_le`).
-/

namespace LeanVM.Prover

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol
open LeanVM.Protocol.Compile Iop LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.KeccakHash
open scoped ENNReal

/-- The verifier's program reads first. -/
theorem leanVmProgram_read (bytecode : List K) (publicInput : Digest256) :
    ∃ k, leanVmVerifierProgram bytecode publicInput = VerifierProgram.read k :=
  ⟨_, rfl⟩

/-- **The widths at the program's nodes**: every commitment of a program of widths at most `W`,
after any history, is at most `W` words wide. -/
theorem widths_of_widthsLE {W : ℕ} {α : Type} {p : VerifierProgram α} (hp : Rpm.WidthsLE W p) :
    ∀ h ht w k, p.after h = some (.commit ht w k) → w ≤ W := by
  induction p with
  | ret a =>
    rintro (_ | ⟨e, h⟩) ht w k hh
    · simp [VerifierProgram.after] at hh
    · cases e <;> simp [VerifierProgram.after] at hh
  | fail =>
    rintro (_ | ⟨e, h⟩) ht w k hh
    · simp [VerifierProgram.after] at hh
    · cases e <;> simp [VerifierProgram.after] at hh
  | read k ih =>
    rintro (_ | ⟨e, h⟩) ht w k' hh
    · simp [VerifierProgram.after] at hh
    · cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at hh
      exact ih _ (hp _) h ht w k' hh
  | sample k ih =>
    rintro (_ | ⟨e, h⟩) ht w k' hh
    · simp [VerifierProgram.after] at hh
    · cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at hh
      exact ih _ (hp _) h ht w k' hh
  | grind b k ih =>
    rintro (_ | ⟨e, h⟩) ht w k' hh
    · simp [VerifierProgram.after] at hh
    · cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at hh
      split_ifs at hh
      exact ih hp h ht w k' hh
  | commit ht₀ w₀ k ih =>
    rintro (_ | ⟨e, h⟩) ht w k' hh
    · simp only [VerifierProgram.after, Option.some.injEq, VerifierProgram.commit.injEq] at hh
      exact hh.2.1 ▸ hp.1
    · cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at hh
      split_ifs at hh
      exact ih hp.2 h ht w k' hh
  | query i ps k ih =>
    rintro (_ | ⟨e, h⟩) ht w k' hh
    · simp [VerifierProgram.after] at hh
    · cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at hh
      exact ih _ (hp _) h ht w k' hh

/-- **The resources of the verifier program** on the program's bytecode: cost `leanVmCost` at
height `costHeight` (`costLE_leanVmProgram`), widths at most `128` (`widthsLE_leanVmProgram`), a
challenge after every proof of work (`grindThenSample_leanVmProgram`), and proofs of work of at
most `27` bits (`moves_leanVm_twentySeven`). -/
theorem resources_leanVmProgram (prog : LeanIsaProgram) (publicInput : Digest256) :
    Resources (leanVmVerifierProgram (bytecodeWords prog) publicInput) costHeight leanVmCost 27 where
  cost := costLE_leanVmProgram _ _
  widths := widths_of_widthsLE (Rpm.widthsLE_leanVmProgram _ _)
  grindThenSample := EndToEnd.Sound.grindThenSample_leanVmProgram _ _
  grindBits _ _ _ hg := ((moves_leanVm_twentySeven prog publicInput).after hg).1

/-- **The transform's completeness error at leanVM's resources** is the statement's random-oracle
error and the transfer's. -/
theorem fsCompletenessError_leanVm (fuel : ℕ) :
    fsCompletenessError costHeight leanVmCost 27 fuel =
      LeanVM.completenessError fuel + rpmError (completenessPermCalls fuel) := by
  have hc : leanVmCost = 54825 := by decide
  have hQ : fsCompletenessCalls costHeight leanVmCost fuel = LeanVM.completenessQueries fuel := by
    norm_num [fsCompletenessCalls, fsVerifierCalls, costHeight, hc, LeanVM.completenessQueries]
    omega
  rw [fsCompletenessError, hQ]
  rfl

end LeanVM.Prover

end

end

-- LeanVM/Prover/End.lean
section

@[expose] public section

/-!
# The completeness end theorems

`LeanVM.completeness_holds : Completeness`: every honest prover, compiled, is complete
(`genericComplete_holds` at `leanVmArgument`, above). The executable prover is an instance:
its script is honest (`executableScript_isHonest`: at the execution's witness it makes the
specification's moves, `corr_honestScript`, `Zkvm/Prover/Assemble.lean`, and the specification's
honest script follows the verifier program to acceptance), and `prove` is that script compiled
(`proveRunsExecutableScript_holds`). With the oracle calls, `proveWithHash` is the specification's
honest prover at the execution's witness (`prove_eq_honestComp`), which the guest's
`GuestChildComplete` reads (`guest/Guest/Prover/EndChild.lean`).
-/

namespace LeanVM.Prover

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol Iop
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

namespace LeanVM

open LeanVM.Prover LeanVM.Protocol.Verifier

/-- **Completeness holds** (in the random-permutation model), for every honest prover: its
experiment is leanVM's argument's, whose seeding is valid (`leanVmSeeding_valid`) and whose
program reads first and has the resources `(28, leanVmCost, 27)` (`resources_leanVmProgram`), so
the transform's completeness (`genericComplete_holds`) bounds it by
`fsCompletenessError 28 leanVmCost 27 (2^35)` (`fsCompletenessError_leanVm`,
`Rpm.completenessRpm_le`). -/
theorem completeness_holds : Completeness := by
  intro P hP prog input t ρ hv hl hcap hρ
  refine (genericComplete_holds leanVmArgument costHeight leanVmCost 27 (by norm_num)
    leanVmSeeding_valid (prog, input) (leanVmProgram_read _ _) (resources_leanVmProgram prog _) _
    (hP prog input t ρ hv hl hcap hρ) (2 ^ 35) (by norm_num)).trans ?_
  rw [fsCompletenessError_leanVm]
  exact Rpm.completenessRpm_le

end LeanVM

end

end
