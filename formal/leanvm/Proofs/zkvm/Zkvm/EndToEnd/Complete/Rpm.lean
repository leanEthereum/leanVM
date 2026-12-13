module

public import Zkvm.ExperimentVcv
public import Spec.Zkvm.LeanVm
public import Security.LeanVm
public import Security.Snark
public import Theory.Zkvm.CompletenessChoice
public import Zkvm.EndToEnd.Complete.Small
public import Zkvm.EndToEnd.Complete.Theorem
public import Zkvm.EndToEnd.Complete.Rom
public import Zkvm.EndToEnd.Errors
public import Zkvm.EndToEnd.Argument
public import Zkvm.FiatShamir.WithHash
public import Snark.Compiler.Bcs.Defs
public import Snark.Rom.Honest
public import Snark.Rom.Complete
public import Snark.Rpm.Error
public import Snark.Rpm.Game
public import Snark.Rpm.Generic
import Zkvm.Prover.Complete
import Snark.Compiler.Bcs.Complete

@[expose] public section

/-!
# Adaptive completeness in the random-permutation model, for the specification's prover

An adversary querying `π` and `π⁻¹` chooses a statement, an execution and a rate
(`CompletenessChoice`, `leanvm/Security/LeanVm.lean`); a prover with the two calls that, on
every choice, makes no proof on a choice out of scope or is the specification's honest prover at
an honest witness (`SpecOnChoices`), then the verifier, run on it (`proveThenVerify`).
`RpmVcv.adaptiveCompleteness_of_spec`: the choice is in scope and yet the verifier rejects with
probability at most `completenessBoundVcv Q`, `Q` the adversary's queries.

* The adversary's coins do not help (`Snark.RpmVcv.rpmRun_le_det`), and `Snark.RpmVcv.detRun_le_rom`
  moves the experiment to the two random oracles at a cost of
  `rpmError (Q + completenessPermCalls)`: the prover and the verifier follow the duplex discipline
  (`duplexVm_proveThenVerify`) and make at most `completenessPermCalls` permutation calls
  (`isWeightBound_proveThenVerify`).
* There, the potential `powPot` of the log, which sums over its proof-of-work positions the chance
  that the untried nonces all fail, is at least `1` where the honest proof of a valid choice is
  rejected (`one_le_powPot_at`), and each of the `Q + completenessQueries` queries raises it in
  expectation by at most `missK 27 ^ 2^35` (`Snark.Rom.prEvent_romExperiment_le_powPot`).

The errors are within `completenessBoundVcv Q` (`completenessErrors_le`). The executable prover is
such a prover, and its experiment is this one in distribution: `LeanVM.adaptiveCompleteness_holds`
(`leanvm/Proofs/executable/Executable/Prover/Complete/Rpm.lean`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace LeanVM.Protocol.EndToEnd.Complete

open Common.Parameters
open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa
open Snark (KeccakCalls)
open Air.Flat (EnsembleWitness)

/-- **A rejection of the honest proof costs a whole proof of work.** If, with every query
answered from the log `ℓ`, the specification's honest prover at an honest witness outputs a proof
the verifier rejects, the potential of `ℓ` at `27` bits is at least `1`. -/
private theorem one_le_powPot_at {prog : LeanIsaProgram} {input : PublicInput} {t : Execution prog}
    {ρ : ℕ} {w : EnsembleWitness (leanIsaEnsemble prog t.logMemorySize)} {s : Sizes}
    (hw : HonestFor prog input t ρ w s) {fuel : ℕ} (hfuel : fuel ≤ 2 ^ 64) (hfuel0 : fuel ≠ 0)
    {ℓ : Snark.Rom.Log} {π : Iop.Proof}
    (hA : simulateQ (Snark.Rom.lookImpl ℓ) (Snark.Rom.honestComp
      (leanVmSeeding.toSeed (prog, input)) (leanVmVerifierProgram (bytecodeWords prog)
        (publicInputDigest input)) (leanVmProver prog s ρ (stackOf prog s w)) fuel) = some π)
    (hV : simulateQ (Snark.Rom.lookImpl ℓ) (Snark.Rom.verifierComp
      (leanVmSeeding.toSeed (prog, input)) (leanVmVerifierProgram (bytecodeWords prog)
        (publicInputDigest input)) π) = some false) :
    1 ≤ Snark.Rom.powPot 27 fuel ℓ := by
  have hrun := wins_of_honestFor hw
  generalize leanVmProver prog s ρ (stackOf prog s w) = S at hrun hA
  exact Snark.Rom.one_le_powPot_of_look hfuel hfuel0 (Sound.grindThenSample_leanVmProgram _ _)
    (fun chal ↦ (hrun chal).1) (fun chal ↦ (hrun chal).2)
    (fun _ _ _ hg _ ↦ ((moves_leanVm_twentySeven prog _).after hg).1) hA hV

end LeanVM.Protocol.EndToEnd.Complete

namespace LeanVM.RpmVcv

open Common.Parameters
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier Common.KeccakHash LeanVM.Protocol.EndToEnd.Complete
open LeanVM.Protocol.LeanIsa (stackOf)
open Snark (KeccakCalls)

/-! ## The prover then the verifier, on a choice -/

/-- **The prover is the specification on every choice**: the prover `A` with the two calls, on a
choice, makes no proof and the choice is out of scope, or it is the specification's honest prover
(`Snark.Rom.honestComp?` at leanVM's seed and program) at an honest witness (`HonestFor`). -/
def SpecOnChoices (A : HonestProverWithHash) : Prop :=
  ∀ c : CompletenessChoice,
    (¬ c.Valid ∧ A c.program c.input c.execution c.ρ (2 ^ 35) = pure none) ∨
      ∃ w s, HonestFor c.program c.input c.execution c.ρ w s ∧
        A c.program c.input c.execution c.ρ (2 ^ 35) =
          Snark.Rom.honestComp? (leanVmSeeding.toSeed (c.program, c.input))
            (leanVmVerifierProgram (bytecodeWords c.program) (publicInputDigest c.input))
            (leanVmProver c.program s c.ρ (stackOf c.program s w)) (2 ^ 35)

/-- The prover `A` then the verifier on a choice, with the two calls; no proof is the empty
proof. -/
def proveThenVerify (A : HonestProverWithHash) (c : CompletenessChoice) :
    OracleComp KeccakCalls Bool :=
  (·.getD []) <$> A c.program c.input c.execution c.ρ (2 ^ 35) >>=
    Snark.Rom.verifierComp (leanVmSeeding.toSeed (c.program, c.input))
      (leanVmVerifierProgram (bytecodeWords c.program) (publicInputDigest c.input))

variable {A : HonestProverWithHash}

/-- On every choice, the prover then the verifier: the verifier on the empty proof, the choice out
of scope, or the specification's honest prover at an honest witness then the verifier. -/
private theorem proveThenVerify_cases (hA : SpecOnChoices A) (c : CompletenessChoice) :
    (¬ c.Valid ∧ proveThenVerify A c = Snark.Rom.verifierComp
      (leanVmSeeding.toSeed (c.program, c.input))
      (leanVmVerifierProgram (bytecodeWords c.program) (publicInputDigest c.input)) []) ∨
      ∃ w s, HonestFor c.program c.input c.execution c.ρ w s ∧ proveThenVerify A c =
        Snark.Rom.honestComp (leanVmSeeding.toSeed (c.program, c.input))
          (leanVmVerifierProgram (bytecodeWords c.program) (publicInputDigest c.input))
          (leanVmProver c.program s c.ρ (stackOf c.program s w)) (2 ^ 35) >>=
          Snark.Rom.verifierComp (leanVmSeeding.toSeed (c.program, c.input))
            (leanVmVerifierProgram (bytecodeWords c.program) (publicInputDigest c.input)) := by
  rcases hA c with ⟨hc, h⟩ | ⟨w, s, hw, h⟩
  · refine .inl ⟨hc, ?_⟩
    rw [proveThenVerify, h, map_pure, pure_bind]
    rfl
  · exact .inr ⟨w, s, hw, by rw [proveThenVerify, h, ← Snark.Rom.honestComp_eq_getD]⟩

/-- The prover then the verifier follow the duplex discipline. -/
private theorem duplexVm_proveThenVerify (hA : SpecOnChoices A) (c : CompletenessChoice) :
    Snark.RpmVcv.DuplexVm (proveThenVerify A c) [] := by
  rcases proveThenVerify_cases hA c with ⟨-, h⟩ | ⟨w, s, -, h⟩
  · rw [h]
    exact Snark.duplexVm_verifierComp leanVmSeeding (c.program, c.input) _ _
  · rw [h]
    exact (Snark.duplexVm_honestComp leanVmSeeding (c.program, c.input) _ _ _).bind fun proof ↦
      Snark.duplexVm_verifierComp leanVmSeeding (c.program, c.input) _ proof

/-- The verifier makes at most `completenessQueries` oracle calls, the specification's honest
prover then the verifier too. -/
private theorem isTotalQueryBound_proveThenVerify (hA : SpecOnChoices A)
    (c : CompletenessChoice) :
    IsTotalQueryBound (proveThenVerify A c) (completenessQueries (2 ^ 35)) := by
  have hres := Prover.resources_leanVmProgram c.program (publicInputDigest c.input)
  have hV := Snark.isTotalQueryBound_verifierComp hres.cost
    (leanVmSeeding.toSeed (c.program, c.input))
  rw [← Prover.fsCompletenessCalls_leanVm]
  rcases proveThenVerify_cases hA c with ⟨-, h⟩ | ⟨w, s, -, h⟩
  · rw [h]
    refine (hV _).mono ?_
    simp only [Snark.Seeding.toSeed, List.length_cons, List.length_nil, Snark.fsCompletenessCalls,
      Snark.fsVerifierCalls]
    omega
  · rw [h]
    refine (isTotalQueryBound_bind (Snark.Rom.isTotalQueryBound_honestComp hres.cost _ _) hV).mono
      ?_
    simp only [Snark.Seeding.toSeed, List.length_cons, List.length_nil, Snark.fsCompletenessCalls,
      Snark.fsVerifierCalls, Snark.proverFactor]
    omega

/-- The prover then the verifier make at most `completenessPermCalls` permutation calls. -/
private theorem isWeightBound_proveThenVerify (hA : SpecOnChoices A) (c : CompletenessChoice) :
    Common.QueryCostAtMost (proveThenVerify A c) Snark.RpmVcv.hashBlocks
      (completenessPermCalls (2 ^ 35)) := by
  have hres := Prover.resources_leanVmProgram c.program (publicInputDigest c.input)
  have hW := widthsLE_leanVmProgram (bytecodeWords c.program) (publicInputDigest c.input)
  rw [completenessPermCalls]
  rcases proveThenVerify_cases hA c with ⟨-, h⟩ | ⟨w, s, hw, h⟩
  · have hN := isTotalQueryBound_proveThenVerify hA c
    rw [h] at hN ⊢
    refine Snark.RpmVcv.isWeightBound_of_isTotalQueryBound Snark.RpmVcv.hashBlocks (2 ^ 30) hN ?_
    exact (allQueriesSatisfy_bind (Snark.allQ_seedRun_toSeed leanVmSeeding_valid _) fun seed ↦
      Snark.RpmVcv.allQ_runProof _ seed _ hW hres.cost).mono fun _ h ↦ Snark.RpmVcv.hashBlocks_le_of_short h
  · rw [h, ← Prover.fsCompletenessCalls_leanVm]
    exact Snark.isWeightBound_honestVerifier leanVmSeeding_valid (c.program, c.input) hres.cost hW
      _ (fun chal ↦ (wins_of_honestFor hw chal).2) _

/-! ## The bound -/

/-- **The proof's errors are within the bound**: the random-oracle term at most
`(Q + 2^52) · 2^-320`, the transfer's at most `(Q + 2^82)^2 · 2^-508`. -/
theorem completenessErrors_le (Q : ℕ) :
    ((Q + completenessQueries (2 ^ 35) : ℕ) : ℝ≥0∞) * Snark.Rom.missK 27 ^ (2 ^ 35) +
        Snark.rpmError (Q + completenessPermCalls (2 ^ 35)) ≤
      completenessBoundVcv Q := by
  have hq : completenessQueries (2 ^ 35) ≤ 2 ^ 52 := by norm_num [completenessQueries]
  have hp : completenessPermCalls (2 ^ 35) ≤ 2 ^ 82 := by
    norm_num [completenessPermCalls, completenessQueries]
  have hq' : ((Q + completenessQueries (2 ^ 35) : ℕ) : ℝ≥0∞) ≤ Q + 2 ^ 52 := by
    exact_mod_cast Nat.add_le_add_left hq Q
  have hp' : ((Q + completenessPermCalls (2 ^ 35) : ℕ) : ℝ≥0∞) ≤ Q + 2 ^ 82 := by
    exact_mod_cast Nat.add_le_add_left hp Q
  rw [completenessBoundVcv, Snark.rpmError, ENNReal.div_eq_inv_mul, ENNReal.inv_pow,
    mul_comm _ (_ ^ 2)]
  exact add_le_add (mul_le_mul' hq' missK_pow_le)
    (mul_le_mul' (pow_le_pow_left₀ bot_le hp' 2) le_rfl)

/-- **Adaptive completeness for a prover that is the specification on every choice**: an
adversary of at most `Q` queries to `π` and `π⁻¹` chooses; the choice is in scope and yet the
verifier rejects the prover's proof, or the prover makes none, with probability at most
`completenessBoundVcv Q`. -/
theorem adaptiveCompleteness_of_spec (hA : SpecOnChoices A) (B : CompletenessAdversaryVcv) {Q : ℕ}
    (hB : Common.QueryCostAtMost B Common.permutationCallCost Q) :
    Pr{let outcome ← Prod.fst <$> Snark.RpmVcv.runAdversaryThen B (proveThenVerify A)}[
        outcome.1.Valid ∧ outcome.2 = false] ≤ completenessBoundVcv Q := by
  -- the statement's event
  let E : CompletenessChoice × Bool → Prop := fun z ↦ z.1.Valid ∧ z.2 = false
  rw [prEvent_map]
  obtain ⟨A₀, hA₀, h1⟩ := Snark.RpmVcv.rpmRun_le_det hB (proveThenVerify A) E
  obtain ⟨A', hA', h2⟩ := Snark.RpmVcv.detRun_le_rom A₀ (proveThenVerify A)
    (duplexVm_proveThenVerify hA) hA₀ (isWeightBound_proveThenVerify hA) E
  have hE : (fun w : (CompletenessChoice × Bool) × KeccakCalls.QueryCache ↦ E w.1) =
      fun w ↦ w.1.1.Valid ∧ w.1.2 = false :=
    rfl
  have h3 := Snark.Rom.prEvent_romExperiment_le_powPot (bits := 27) (fuel := 2 ^ 35) (by norm_num)
    (by norm_num) A' (proveThenVerify A) hA' (isTotalQueryBound_proveThenVerify hA)
    CompletenessChoice.Valid fun ℓ c hc _ hrej ↦ by
      rcases proveThenVerify_cases hA c with ⟨hn, -⟩ | ⟨w, s, hw, h⟩
      · exact absurd hc hn
      rw [h, simulateQ_bind] at hrej
      obtain ⟨π, hπ, hrej⟩ := Option.bind_eq_some_iff.mp hrej
      exact one_le_powPot_at hw (by norm_num) (by norm_num) hπ hrej
  rw [← hE, ← prEvent_map, ← Snark.RpmVcv.romStep_eq] at h3
  exact h1.trans (h2.trans ((add_le_add h3 le_rfl).trans (completenessErrors_le Q)))

end LeanVM.RpmVcv

end
