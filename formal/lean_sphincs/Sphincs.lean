import Sphincs.Security
import Sphincs.Statement.Theorems

/-! # The end theorem of leanSPHINCS

`Sphincs.leanSphincsStronglyUnforgeable` proves `Sphincs.LeanSphincsStronglyUnforgeable`
(`Sphincs/Statement/LeanSphincs.lean`): in the random-permutation model, an adversary that itself makes at
most `q` calls of `π` and `π⁻¹` and at most `1,182,000,000` signing requests forges with probability
at most `(q + 2^19) · 2^-127`; the honest parties' hashing is not charged to `q`. Its proof passes
through the random-oracle model at the adversary's own count (FORS's
`FORS.Lifetimes.h26_layered_adversary`, a step) and FORS's model of the scheme (`FORS.Scheme.RandomOracle`,
leanVM main `40f877dc`), then the crate's key generation and signer in the model's hash monad
(`FORS.Scheme.RandomOracle`, by `Common.SufCma.StaticSwap`), the statement's scheme through the maps of
`Sphincs/Model.lean` (`Sphincs/AdvRpm.lean`).
The axioms below pin the end theorem's footprint to Lean's three; `FORS/Axioms.lean` checks every
declaration of the model. `Sphincs.theorems_hold` (at the end) proves the project's end theorems,
`Sphincs.Statement.Theorems` (`Sphincs/Statement/Theorems.lean`). -/

example : Sphincs.LeanSphincsStronglyUnforgeable := Sphincs.leanSphincsStronglyUnforgeable

/-- info: 'Sphincs.leanSphincsStronglyUnforgeable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sphincs.leanSphincsStronglyUnforgeable

/-- **The end theorems of leanSPHINCS**, `Sphincs/Statement/Theorems.lean`. -/
theorem Sphincs.theorems_hold : Sphincs.Statement.Theorems where
  leanSphincsStronglyUnforgeable := Sphincs.leanSphincsStronglyUnforgeable

/-- info: 'Sphincs.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sphincs.theorems_hold
