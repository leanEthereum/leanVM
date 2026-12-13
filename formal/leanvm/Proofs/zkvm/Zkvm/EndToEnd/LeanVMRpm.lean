/-
  Zkvm.EndToEnd.LeanVMRpm

  leanVM in the random-permutation model: the completeness bound's numbers, and Keccak-256 over
  the deployed permutation; knowledge soundness and completeness are instances of the BCS
  transformation's (`Zkvm/EndToEnd/Instance.lean`).
-/

module

import Zkvm.EndToEnd.LeanVM
import Zkvm.EndToEnd.ErrorBounds
import Common.Linear
public import Snark.Rpm.Transfer
public import Snark.Rpm.Duplex
import Snark.Rpm.RomRelabel
import Snark.Rpm.RpmRelabel
public import Zkvm.FiatShamir.WithHash
public import Zkvm.FiatShamir.WithHashBridge
public import Snark.Sponge.ExperimentBridge
public import Snark.Rom.Bridge
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.LinearAlgebra.Lagrange
public import VCVio.ProgramLogic.Relational.SimulateQ.UntilBad
public import Snark.Rpm.Game
public import CompPoly.Fields.Binary.AdditiveNTT.NovelPolynomialBasis
public import Zkvm.FiatShamir.Rpm.Cost
public import Zkvm.Verifier.Load
public import Zkvm.EndToEnd.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic

open Snark Snark.RpmVcv

@[expose] public section

/-!
# leanVM in the random-permutation model

The statements are in `Security/LeanVm.lean`: Keccak-256 the sponge over one uniformly random
permutation `π` of the Keccak state, Keccak-f[1600] `π` itself, the adversary querying `π` and
`π⁻¹` and flipping coins.

**Knowledge soundness** is the agreement-set extractor's two-oracle theorem (`knowledgeSoundnessRomAS`, `Zkvm.EndToEnd.LeanVMSoundAS`) transferred to this model (`knowledgeSoundnessAS_holds`, `Zkvm.EndToEnd.LeanVMRpmAS`, through `Snark/Rpm/Generic.lean`); its bound is within the end statement's (`soundnessRpmAS_le_statement`).

**Completeness** is the BCS transformation's for every script that always wins (`completeness_holds_vcv`, `Zkvm/EndToEnd/Instance.lean`, and `Prover.honestComp_complete` for the specification's honest prover), at most `completenessError fuel + completenessPermCalls fuel² / 2^508`, below `2^-256` at a fuel of `2^35` (`completenessRpm_le`).

Every theorem depends only on `propext`, `Classical.choice` and `Quot.sound` (`LeanVM.lean`).
-/

namespace LeanVM.RpmVcv

open Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile Iop
open LeanVM.Protocol.Verifier Common.KeccakHash
open OracleComp OracleSpec
open scoped ENNReal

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

end LeanVM.RpmVcv

namespace LeanVM

open Common.RpmVcv

/-! ## The statements of `Security/LeanVm.lean` -/

-- `LeanVM.completeness_holds_vcv`, for every honest prover, is proved in `Zkvm/EndToEnd/Instance.lean`
-- from the BCS transformation's completeness (`Snark.bcsComplete_holds`).

/-- Keccak-256 over the deployed Keccak-f[1600] is the deployed Keccak-256, and `common`'s
Keccak-256 sponge over it, read on bytes. -/
theorem keccak256_eq_rpm (data : Common.Transcript.Bytes) :
    Common.KeccakHash.keccak256With (m := Id) Common.keccakF1600 data = Common.KeccakHash.keccak256 data ∧
      Common.KeccakHash.keccak256 data = Digest256.ofRpm (Common.keccak256With (m := Id)
        (fun x ↦ KState.toRpm (Common.keccakF1600 (Common.RpmVcv.KState.ofRpm x))) data) :=
  ⟨Common.RpmVcv.keccak256With_keccakF data, Common.RpmVcv.keccak256_eq_rpm data⟩

end LeanVM

end
