module

public import XmssSecurity.EndRpm
public import XmssSecurity.PackedBounds
public import XmssSecurity.Correctness
public import XmssSecurity.PrunedCorrectness
public import XmssSecurity.PrunedInterior
public import XmssSecurity.PrunedFamily
public import XmssSecurity.PrunedJointTargets
public import XmssSecurity.PrunedSelectedBudget
public import XmssSecurity.PrunedKeySchedule
public import XmssSecurity.PrunedExteriorForgery
public import XmssSecurity.SigningFailure.Adaptive
public import Common.WithHash

/-! # The end theorem of leanXMSS

`XmssSecurity.leanXmss_rpm_security` (`XmssSecurity/EndRpm.lean`) proves
`LeanXmss.RandomPermutationModel.LeanXmssStronglyUnforgeable` (`Statement/LeanXmss.lean`): in the
random-permutation model, an adversary that itself makes at most `q` calls of `π` and `π⁻¹` and at
most `lifetime = 2^32` signing requests forges with probability at most `(q + 2^32) / 2^143`; key
generation, the signer's hashing (its randomizer grinding included) and the forgery's verification
are not charged to `q`. Its proof passes through the random-oracle model at the adversary's own
count (`leanXmss_rom_adversary_bound`, a step), then VCVio's game (`leanXmss_rpm_security_vcv`),
which the statement's is once read in VCVio (`leanXmssStronglyUnforgeable_iff_vcv`).

`packed_direct_bits_138` bounds forgery by `q / 2^138` for every positive direct-query
budget with unrestricted signing requests. `packed_direct_selected_bound` gives the concrete
bound for all budgets, including zero, and supplies the trusted bundle field
`leanXmssDirectQuerySecurity`. Its verifier allowance uses the smaller of
173 digest units and a bound that charges collisions on one selected chain, the leaf
and the authentication path.
`packed_setup_bound` counts key generation together with direct queries.
`LeanXmss.Correctness.verify_of_sign` covers successful signatures for every permutation function.
`LeanXmss.SigningFailure.pr_adaptive_sign_none_le` bounds signing failure after a randomized,
adaptive choice of key, leaf and message on the shared permutation.

For a contiguous range key, `LeanXmss.Pruned.exterior_bound` bounds the probability
that the byte verifier accepts a signature outside the range after adaptive signing.
For at most `q` direct permutation queries and `n` signing requests on each path, the
bound is `(q + 33)/2^144 + Q^2/2^509`, where `Q` includes setup, the work of `n` honest
signatures, direct queries, and verification. The 33 digest comparisons are the leaf
and its 32 parents. For an out-of-range strong forgery,
`LeanXmss.Pruned.exterior_forgery_bound` requires only the direct-query budget.
`LeanXmss.Pruned.inside_byte_witness` classifies accepted in-range openings and
`LeanXmss.Pruned.pr_signed_badPath_le` bounds altered paths in the hash-oracle game.
`LeanXmss.Pruned.rangeKeys_independent` gives the joint distribution of range key
material derived from distinct fresh inputs in the two-hash model, which treats Keccak-256 and
SHAKE256 as independent random oracles.
`LeanXmss.Pruned.pr_noncanonical_accept_le` bounds acceptance outside the range or
with any altered sibling or WOTS opening by `(q+36)/2^144` after adaptive range signing
in the Keccak-256 random oracle. The adversary may depend on the fixed public parameter,
PRF key, chain starts and surrogates. Here `q` counts its direct queries.
`LeanXmss.Pruned.familyScheme` uses one seed and one permutation for a fixed family of
distinct ranges. The adversary chooses a range for each signing request and for its submission. -/

example : LeanXmss.RandomPermutationModel.LeanXmssStronglyUnforgeable :=
    XmssSecurity.leanXmss_rpm_security

namespace XmssSecurity

/-- In the two-hash model, an adversary making at most `q` direct calls to Keccak-256 or SHAKE256
and at most `lifetime` signing requests on every path forges with probability at most
`(q + (2^32 - 1)) / 2^143`. The direct budget sums the adversary's own calls to both oracles.
Key generation, the signing oracle and final verification make no charge against that budget.
The proof gives `2^31 + 104` in place of `2^32 - 1`: the hash-game bound contributes
103, and the two secret-guess terms together contribute at most `2^31 + 1` units of `2^-143`. -/
public theorem leanXmss_rom_adversary_bound (q : Nat) (adversary : LeanXmss.Security.Adversary)
    (hadv : LeanXmss.Security.AdversaryHashQueryBound adversary q)
    (hsign : LeanXmss.Security.SigningRequestBound adversary LeanXmss.lifetime) :
    LeanXmss.Security.forgeAdvantage adversary ≤
      ((q : ENNReal) + Bridge.romAdversarySlack) / ((2 ^ 143 : Nat) : ENNReal) :=
  Bridge.leanXmss_security q adversary.main hadv hsign

example : Bridge.romAdversarySlack + 1 = LeanXmss.RandomPermutationModel.securitySlack := rfl

/-- The end statement's bound is below one at the deployed slack: without calls of its own, an
adversary forges with probability at most `2^32 / 2^143 = 2^-111`. -/
example : ((0 : Nat) + (LeanXmss.RandomPermutationModel.securitySlack : Rat)) / 2 ^ 143 < 1 := by
  rw [LeanXmss.RandomPermutationModel.securitySlack]
  norm_num

/-! The build fails if the axiom footprint ever grows beyond Lean's three standard axioms, so a
`sorry` or a natively compiled proof anywhere cannot go unnoticed. -/

/-- info: 'XmssSecurity.leanXmss_rom_adversary_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanXmss_rom_adversary_bound

/-- info: 'XmssSecurity.leanXmss_rpm_security' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanXmss_rpm_security

/-- info: 'XmssSecurity.leanXmssStronglyUnforgeable_iff_vcv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanXmssStronglyUnforgeable_iff_vcv

end XmssSecurity
