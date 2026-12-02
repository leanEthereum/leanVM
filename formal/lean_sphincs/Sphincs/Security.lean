module

public import Sphincs.AdvRpm
public import Sphincs.Natural
public import FORS

@[expose] public section

/-!
# leanSPHINCS in the random-permutation model

**The end theorem.** `Sphincs.leanSphincsStronglyUnforgeable` proves
`Sphincs.LeanSphincsStronglyUnforgeable` (`Statement/LeanSphincs.lean`): an adversary that itself
makes at most `q` calls of `π` and `π⁻¹` and at most `1,182,000,000` signing requests forges with
probability at most `(q + 2^19) / 2^127`; the signer's hashing, its WOTS+C counter search
included, key generation and the forgery's verification are not charged to `q`. The route: the
random-oracle theorem at the adversary's own count, `FORS.Lifetimes.h26_layered_adversary`
(`(q + 265072) / 2^127` for FORS's model `FORS.Scheme.RandomOracle` at the deployed configuration, leanVM
main `40f877dc`: key generation's `264193` hash calls and the verification's `879` are the
constant), moved to the crate's key generation and signer in the model's hash monad (`FORS.Scheme.RandomOracle`,
by `Common.SufCma.StaticSwap.romBoundAdv`), to the random-permutation model by
`Common.SufCma.stronglyUnforgeable_of_romBoundAdv` (the indifferentiability term one unit more),
to VCVio's game of the statement's scheme through the maps
(`Sphincs.Model.stronglyUnforgeableAdv_of_model`, `leanSphincsStronglyUnforgeableVcv`), and to the
statement's game, which is VCVio's once read in VCVio (`Rpm.SufCma.stronglyUnforgeable_of_vcv`,
`Sphincs/Natural.lean`).
-/

namespace Sphincs

/-- The proof's constant fits the statement's. -/
example : 265072 + 1 ≤ securitySlack := by decide

/-- **leanSPHINCS is strongly unforgeable in the random-permutation model, in VCVio**:
`(q + 2^19) · 2^-127` for an adversary making `q` calls of `π` and `π⁻¹` itself, up to
`1,182,000,000` signing requests. -/
theorem leanSphincsStronglyUnforgeableVcv : LeanSphincsStronglyUnforgeableVcv :=
  Model.stronglyUnforgeable_mono_slack
    (Model.stronglyUnforgeableAdv_of_model
      (fun adversary q hq ↦ FORS.Lifetimes.h26_layered_adversary adversary q hq))
    (by decide)

/-- **leanSPHINCS is strongly unforgeable in the random-permutation model**: `(q + 2^19) / 2^127`
for an adversary making `q` calls of `π` and `π⁻¹` itself, up to `1,182,000,000` signing requests.
`leanSphincsStronglyUnforgeableVcv` carried to the statement's model. -/
theorem leanSphincsStronglyUnforgeable : LeanSphincsStronglyUnforgeable :=
  Rpm.SufCma.stronglyUnforgeable_of_vcv _ _ _ Rpm.SufCma.toOracleComp_sampleMasterSeed
    Rpm.SufCma.masterSeedCoins_evalDistEq RandomPermutationModel.toOracleComp_keygenFromSeed
    RandomPermutationModel.toOracleComp_sign RandomPermutationModel.toOracleComp_verify
    RandomPermutationModel.sufCmaScheme_winningCondition leanSphincsStronglyUnforgeableVcv

/-- **The statement's leanSPHINCS security is VCVio's** (`LeanSphincsStronglyUnforgeableVcv`), the
same statement in the two models. -/
theorem leanSphincsStronglyUnforgeable_iff_vcv :
    LeanSphincsStronglyUnforgeable ↔ LeanSphincsStronglyUnforgeableVcv :=
  Rpm.SufCma.stronglyUnforgeable_iff_vcv _ _ _ Rpm.SufCma.toOracleComp_sampleMasterSeed
    Rpm.SufCma.masterSeedCoins_evalDistEq RandomPermutationModel.toOracleComp_keygenFromSeed
    RandomPermutationModel.toOracleComp_sign RandomPermutationModel.toOracleComp_verify
    RandomPermutationModel.sufCmaScheme_winningCondition _ _ _

end Sphincs
