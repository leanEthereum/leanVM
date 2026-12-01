/-
  LeanVM.Protocol.LeanVMRpm

  The proof of `LeanVM.Completeness` (`Statement/LeanVm.lean`) in the random-permutation model;
  knowledge soundness is in `LeanVM/Protocol/LeanVMRpmAS.lean`.
-/

module

import LeanVM.Protocol.LeanVM
import LeanVM.Protocol.ErrorBounds
import Common.Linear
public import LeanVM.Protocol.Rpm.Cost
public import LeanVM.Protocol.Rpm.Duplex
public import LeanVM.Protocol.Rpm.Transfer
public import LeanVM.Protocol.WithHash
public import LeanVM.Protocol.ExperimentBridge
public import CompPoly.Fields.Binary.AdditiveNTT.NovelPolynomialBasis

open EthLib.Cryptography.Hash.Keccak (State keccakF Lanes4)

@[expose] public section

/-!
# leanVM in the random-permutation model: completeness

The statements are in `Statement/LeanVm.lean`: Keccak-256 the sponge over one uniformly random
permutation `π` of the Keccak state, Keccak-f[1600] `π` itself.

**Completeness** (`completenessRpm`): the honest prover of `CompletenessRom` then the verifier,
both following the duplex discipline (`duplexVm_romHonestComp`, `duplexVm_verifier`), of at most
`completenessPermCalls fuel` permutation calls (`isWeightBound_romHonest`). EthLib's transfer,
read through leanVM's calls (`Rpm.rpm_le_of_rom`, `LeanVM/Protocol/Rpm/Transfer.lean`), bounds
the rejection probability by `completenessError fuel + rpmError (completenessPermCalls fuel)`,
below `2^-256` at a fuel of `2^35` (`completenessRpm_le`). -/

namespace LeanVM.Rpm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec
open scoped ENNReal

/-- **Completeness in the random-permutation model, at a witness**: the specification's honest
prover at an honest witness `w` at the sizes `s` (`HonestFor`), then the verifier, at a fuel of at
most `2^64` nonces. -/
theorem completenessRpm_at {prog : LeanIsaProgram} {input : PublicInput} {t : Execution prog}
    {ρ : ℕ}
    {w : Air.Flat.EnsembleWitness (Arithmetization.leanIsaEnsemble prog t.logMemorySize)} {s : LeanIsa.Sizes}
    (hw : EndToEnd.Complete.HonestFor prog input t ρ w s) {fuel : ℕ} (hfuel : fuel ≤ 2 ^ 64) :
    Pr{let v ← (simulateQ keccakCallsOverRandomPermutation
        (Rom.honestComp (leanVmSeed (bytecodeWords prog) (publicInputDigest input))
          (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input))
          (EndToEnd.Complete.leanVmProver prog s ρ (LeanIsa.stackOf prog s w)) fuel >>= fun proof ↦
            verifierWithHash callKeccak256 callKeccakF1600 prog input proof)).run' []}[v = false] ≤
      completenessError fuel + rpmError (completenessPermCalls fuel) := by
  refine rpm_le_of_rom _ _ (duplexVm_bind (duplexVm_romHonestComp prog input _ fuel) fun proof ↦
    duplexVm_verifier prog input proof) (isWeightBound_romHonest hw fuel) ?_
  have hV : verifierWithHash callKeccak256 callKeccakF1600 prog input =
      LeanVM.Protocol.Compile.Rom.verifierComp (leanVmSeed (bytecodeWords prog) (publicInputDigest input))
        (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) :=
    funext fun π ↦ (verifierComp_leanVm _ _ π).symm
  rw [hV, completenessError_eq]
  exact EndToEnd.Complete.romComplete_at hw hfuel

/-- **Completeness in the random-permutation model**, for the honest prover
`LeanVM.Protocol.EndToEnd.Complete.honestComp`. -/
theorem completenessRpm {prog : LeanIsaProgram} {input : PublicInput} {t : Execution prog}
    (hv : ValidExecution prog input t) (hbudget : t.committedSize ≤ 2 ^ 30) {ρ : ℕ}
    (hρ : 1 ≤ ρ ∧ ρ ≤ 4) {fuel : ℕ} (hfuel : fuel ≤ 2 ^ 64) :
    Pr{let v ← verifierCompletenessExperimentWithHash
        (fun prog input t ρ fuel ↦ some <$> EndToEnd.Complete.honestComp prog input t ρ fuel)
        prog input t ρ fuel}[v = false] ≤
      completenessError fuel + rpmError (completenessPermCalls fuel) := by
  obtain ⟨w, s, hw, hrep, hs, hadm⟩ := EndToEnd.Complete.exists_admissible_witness hv hbudget
  have hex : ∃ w s, EndToEnd.Complete.HonestFor prog input t ρ w s := ⟨w, s, hρ, hw, hs, hadm, hrep⟩
  have e0 : verifierCompletenessExperimentWithHash
      (fun prog input t ρ fuel ↦ some <$> EndToEnd.Complete.honestComp prog input t ρ fuel)
      prog input t ρ fuel = (simulateQ keccakCallsOverRandomPermutation
        (EndToEnd.Complete.honestComp prog input t ρ fuel >>= fun proof ↦
          verifierWithHash callKeccak256 callKeccakF1600 prog input proof)).run' [] := by
    simp only [verifierCompletenessExperimentWithHash, bind_map_left]
  rw [e0]
  unfold EndToEnd.Complete.honestComp
  simp only [hex, ↓reduceDIte]
  exact completenessRpm_at hex.choose_spec.choose_spec hfuel

/-! ## The numbers -/

/-- **The completeness bound in the random-permutation model**: at a fuel of `2^35` nonces per
proof of work, at most `2^-256`: the random-oracle error and the transfer's are each below
`2^-257`. -/
theorem completenessRpm_le :
    completenessError (2 ^ 35) + rpmError (completenessPermCalls (2 ^ 35)) ≤
      (2 : ℝ≥0∞)⁻¹ ^ 256 := by
  calc completenessError (2 ^ 35) + rpmError (completenessPermCalls (2 ^ 35))
      ≤ (2 : ℝ≥0∞)⁻¹ ^ 257 + (2 : ℝ≥0∞)⁻¹ ^ 257 :=
        add_le_add completenessError_le rpmError_completenessPermCalls_le
    _ = (2 : ℝ≥0∞)⁻¹ ^ 256 := by
        rw [← two_mul, pow_succ, ← mul_assoc, mul_comm 2, mul_assoc,
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]

end LeanVM.Rpm

end
