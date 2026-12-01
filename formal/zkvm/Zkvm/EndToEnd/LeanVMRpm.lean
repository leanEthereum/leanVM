/-
  Zkvm.EndToEnd.LeanVMRpm

  The random-permutation model's transfer from the two-oracle random-oracle model, for
  completeness; knowledge soundness is an instance of the generic Fiat-Shamir theorem
  (`Zkvm/EndToEnd/Instance.lean`).
-/

module

import Zkvm.EndToEnd.LeanVM
import Zkvm.EndToEnd.ErrorBounds
import Common.Linear
public import Snark.FiatShamir.Rpm.Transfer
public import Zkvm.FiatShamir.Rpm.Duplex
import Snark.FiatShamir.Rpm.RomRelabel
import Snark.FiatShamir.Rpm.RpmRelabel
public import Zkvm.FiatShamir.WithHash
public import Zkvm.FiatShamir.ExperimentBridge
public import Snark.FiatShamir.Rpm.Game
public import CompPoly.Fields.Binary.AdditiveNTT.NovelPolynomialBasis
public import Zkvm.FiatShamir.Rpm.Cost
public import Zkvm.Verifier.Load
public import Zkvm.EndToEnd.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic

open Snark Snark.Rpm

@[expose] public section

/-!
# leanVM in the random-permutation model

The statements are in `Zkvm/Statement/LeanVm.lean`: Keccak-256 the sponge over one uniformly random
permutation `π` of the Keccak state, Keccak-f[1600] `π` itself, the adversary querying `π` and
`π⁻¹` and flipping coins.

**Knowledge soundness** is an instance of the generic Fiat-Shamir theorem
(`knowledgeSoundnessAS_of_generic`, `Zkvm/EndToEnd/Instance.lean`), whose transfer to this model
is `Snark/Compiler/FiatShamir/Rpm.lean`; its bound is within the end statement's
(`soundnessRpmAS_le_statement`, `Zkvm.EndToEnd.LeanVMSoundAS`).

**Completeness** (`completenessRpm`): `common`'s transfer game (`Common.keccak256_transfer2`, at a
cost of `q² / 2^508`) with the honest prover `EndToEnd.Complete.honestComp` followed by the verifier, both
following the duplex discipline (`duplexVm_romHonestComp`, `duplexVm_verifier`), of at most
`completenessPermCalls fuel` permutation calls (`isWeightBound_romHonest`): the rejection
probability is at most
`completenessError fuel + completenessPermCalls fuel² / 2^508`, below `2^-256` at a fuel of `2^35`
(`completenessRpm_le`).

Every theorem depends only on `propext`, `Classical.choice` and `Quot.sound` (`LeanVM.lean`).
-/

namespace LeanVM.Rpm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile Iop
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec
open scoped ENNReal

/-! ## Completeness -/

/-- **Completeness in the random-permutation model, for a strategy that always wins**: the
specification's honest prover of a strategy `S` that wins every interactive run of the verifier
program with well-shaped words, then the verifier, at a fuel of at most `2^64` nonces. The duplex
discipline, the permutation calls and the proofs of work are bounded by the verifier program's
moves alone. -/
theorem completenessRpm_of_wins {prog : LeanIsaProgram} {input : PublicInput} (S : Strategy)
    (hS : ∀ chal, runI (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) S
        chal = some true ∧
      shapedI (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) S chal)
    {fuel : ℕ} (hfuel : fuel ≤ 2 ^ 64) :
    Pr{let v ← (simulateQ keccakCallsOverRandomPermutation
        (Rom.honestComp (leanVmSeed (bytecodeWords prog) (publicInputDigest input))
          (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) S fuel >>=
            fun proof ↦ verifierWithHash callKeccak256 callKeccakF1600 prog input proof)).run' []}[
        v = false] ≤
      completenessError fuel + rpmError (completenessPermCalls fuel) := by
  refine rpm_le_of_rom _ _ ((duplexVm_romHonestComp prog input S fuel).bind fun proof ↦
    duplexVm_verifier prog input proof) (isWeightBound_romHonest S (fun chal ↦ (hS chal).2) fuel) ?_
  have hV : verifierWithHash callKeccak256 callKeccakF1600 prog input =
      Snark.Rom.verifierComp (leanVmSeed (bytecodeWords prog) (publicInputDigest input))
        (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) :=
    funext fun π ↦ (verifierComp_leanVm _ _ π).symm
  rw [hV, completenessError_eq]
  exact EndToEnd.Complete.romComplete_of_wins S hS hfuel

/-- **Completeness in the random-permutation model**, for the honest prover
`LeanVM.Protocol.EndToEnd.Complete.honestComp`. -/
theorem completenessRpm {prog : LeanIsaProgram} {input : PublicInput} {t : Execution prog}
    (hv : ValidExecution prog input t) (hl : WithinLimits t) (hbudget : t.committedSize ≤ 2 ^ 30) {ρ : ℕ}
    (hρ : 1 ≤ ρ ∧ ρ ≤ 4) {fuel : ℕ} (hfuel : fuel ≤ 2 ^ 64) :
    Pr{let v ← verifierCompletenessExperimentWithHash
        (fun prog input t ρ fuel ↦ some <$> EndToEnd.Complete.honestComp prog input t ρ fuel)
        prog input t ρ fuel}[v = false] ≤
      completenessError fuel + rpmError (completenessPermCalls fuel) := by
  obtain ⟨w, s, hw, hrep, hs, hadm⟩ := EndToEnd.Complete.exists_admissible_witness hv hl hbudget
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
  exact completenessRpm_of_wins _ (EndToEnd.Complete.wins_of_honestFor hex.choose_spec.choose_spec)
    hfuel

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

namespace LeanVM

/-! ## The statements of `Zkvm/Statement/LeanVm.lean` -/

-- `LeanVM.completeness_holds`, for every honest prover, is proved in `Zkvm/Prover/Complete.lean`
-- from the transform's completeness (`Compiler.genericComplete_holds`).

/-- Keccak-256 over the deployed Keccak-f[1600] is the deployed Keccak-256, and `common`'s
Keccak-256 sponge over it, read on bytes. -/
theorem keccak256_eq_rpm (data : Protocol.Compile.Bytes) :
    Protocol.KeccakHash.keccak256With (m := Id) Semantics.keccakF1600 data = Protocol.KeccakHash.keccak256 data ∧
      Protocol.KeccakHash.keccak256 data = Digest256.ofRpm (Common.keccak256With (m := Id)
        (fun x ↦ KState.toRpm (Semantics.keccakF1600 (Rpm.KState.ofRpm x))) data) :=
  ⟨Rpm.keccak256With_keccakF data, Rpm.keccak256_eq_rpm data⟩

end LeanVM

end
