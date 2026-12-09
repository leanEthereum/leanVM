module

public import Sphincs.Security
public import Sphincs.Codec

/-! # The end theorem of leanSPHINCS

`Sphincs.leanSphincsStronglyUnforgeable` proves `Sphincs.LeanSphincsStronglyUnforgeable`
(`Statement/LeanSphincs.lean`): in the random-permutation model, an adversary that itself makes at
most `q` calls of `π` and `π⁻¹` and at most `1,182,000,000` signing requests forges with probability
at most `(q + 2^19) / 2^143`; the honest parties' hashing is not charged to `q`. Its proof passes
through the random-oracle model at the adversary's own count (FORS's
`FORS.Lifetimes.h26_layered_adversary`, a step) and FORS's model of the scheme (`FORS.Scheme.RandomOracle`,
this repository's crate), then the crate's key generation and signer in the model's hash monad
(`FORS.Scheme.RandomOracle`, by `Common.SufCma.StaticSwap`), VCVio's game of the statement's scheme
through the maps of `Sphincs/Model.lean` (`Sphincs/Security.lean`), and the statement's game, VCVio's
once read in VCVio (`Sphincs/Natural.lean`).
The axioms below pin the end theorem's footprint to Lean's three; `FORS/Axioms.lean` checks every
declaration of the model. -/

example : Sphincs.LeanSphincsStronglyUnforgeable := Sphincs.leanSphincsStronglyUnforgeable

/-- info: 'Sphincs.leanSphincsStronglyUnforgeable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sphincs.leanSphincsStronglyUnforgeable

/-- info: 'Sphincs.leanSphincsStronglyUnforgeable_iff_vcv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sphincs.leanSphincsStronglyUnforgeable_iff_vcv
