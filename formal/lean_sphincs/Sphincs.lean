module

public import Sphincs.Security
public import Sphincs.Codec

/-! # The end theorem of leanSPHINCS

`Sphincs.leanSphincsStronglyUnforgeable` proves `Sphincs.LeanSphincsStronglyUnforgeable`
(`Statement/LeanSphincs.lean`): in the random-permutation model, an adversary that itself makes at
most `q` calls of `π` and `π⁻¹` and at most `1,182,000,000` signing requests forges with probability
at most `(q + 2^19) / 2^143`; the honest parties' hashing is not charged to `q`. Its proof passes
through the random-oracle model with two independent oracles, Keccak-256 and SHAKE256, at the
adversary's own count (`Sphincs.CrateRomBound` for the crate's two-hash copy `FORS.Crate2.scheme`,
proved in `FORS` by removing the SHAKE256 oracle inside the seed elimination), the two hashes one
sponge over `π` (`Common.TwoHash.stronglyUnforgeable_of_romBoundAdv`), VCVio's game of the
statement's scheme through the maps of `Sphincs/Model.lean` (`Sphincs/CrateSim.lean`,
`Sphincs/Security.lean`), and the statement's game, VCVio's once read in VCVio
(`Sphincs/Natural.lean`).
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
