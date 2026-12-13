module

public import LeanXmss.Statement.Theorems
public import XmssSecurity.EndRpm
public import LeanXmss.WithHash

/-! # The end theorem of leanXMSS

`XmssSecurity.leanXmss_rpm_security` (`XmssSecurity/EndRpm.lean`) proves
`LeanXmss.RandomPermutationModel.LeanXmssStronglyUnforgeable` (`LeanXmss/Statement/LeanXmss.lean`): in the
random-permutation model, an adversary that itself makes at most `q` calls of `π` and `π⁻¹` and at
most `lifetime = 2^32` signing requests forges with probability at most `(q + 288) / 2^143`; key
generation, the signer's hashing (its randomizer grinding included) and the forgery's verification
are not charged to `q`. Its proof passes through the random-oracle model at the adversary's own
count (`leanXmss_rom_adversary_bound`, a step), then VCVio's game (`leanXmss_rpm_security_vcv`),
which the statement's is once read in VCVio (`leanXmssStronglyUnforgeable_iff_vcv`).
`LeanXmss.theorems_hold` (at the end) proves the project's end theorems, `LeanXmss.Statement.Theorems`
(`LeanXmss/Statement/Theorems.lean`). -/

example : LeanXmss.RandomPermutationModel.LeanXmssStronglyUnforgeable :=
    XmssSecurity.leanXmss_rpm_security

namespace XmssSecurity

/-- leanXMSS at the adversary's own hash calls, in the random-oracle model with Keccak-256 and
SHAKE256 two independent random oracles: an adversary making at most `q` calls of either hash of its
own on every path (the signing oracle's, key generation's and the final verification's not counted)
forges with probability at most `(q + 287) / 2^143`: half of `2 · 250 + 72` (the verification's
calls in each lane and lane 1's forgery probes) plus one. The guesses of the 256-bit secret key `S`
and of `SK.prf`, at most three `2^-256` per own call, are paid inside lane 2, which charges each own
call at most one unit `2^-144` in all; the extra unit pays for the verification's guesses. -/
public theorem leanXmss_rom_adversary_bound (q : Nat) (adversary : LeanXmss.Security.Adversary)
    (hadv : LeanXmss.Security.AdversaryHashQueryBound adversary q) :
    LeanXmss.Security.forgeAdvantage adversary ≤
      ((q : ENNReal) + Bridge.romAdversarySlack) / ((2 ^ 143 : Nat) : ENNReal) :=
  Bridge.leanXmss_security q adversary.main hadv

example : Bridge.romAdversarySlack + 1 = LeanXmss.RandomPermutationModel.securitySlack := rfl

/-- The end statement's bound is below one at the deployed slack: without calls of its own, an
adversary forges with probability at most `288 / 2^143`, below `2^-134`. -/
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

/-- **The end theorems of leanXMSS**, `LeanXmss/Statement/Theorems.lean`. -/
public theorem LeanXmss.theorems_hold : LeanXmss.Statement.Theorems where
  leanXmssStronglyUnforgeable := XmssSecurity.leanXmss_rpm_security

/-- info: 'LeanXmss.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanXmss.theorems_hold
