module

public import Sphincs.Security
public import Sphincs.Statement.Theorems

/-! # The end theorem of leanSPHINCS

`Sphincs.leanSphincsStronglyUnforgeable` proves `Sphincs.LeanSphincsStronglyUnforgeable`
(`Sphincs/Statement/LeanSphincs.lean`): in the random-permutation model, an adversary that itself
makes at most `q` calls of `π` and `π⁻¹` and at most 340,000 signing requests forges with
probability at most `(q + 815) / 2^143`; the honest parties' hashing is not charged to `q`. Its proof
is the security proof of the scheme with typed keys and signatures (`LeanSphincs`,
`leanSphincs.Rpm.standardUsers`), carried to the statement's scheme on bytes, whose algorithms are
the proof's (`Sphincs/Spec.lean`), through the byte encoding (`Sphincs/Security.lean`), and to the
statement's game, VCVio's once read in VCVio (`Sphincs/Natural.lean`).
The axioms below pin the end theorem's footprint to Lean's three; `LeanSphincs/Axioms.lean` checks
every declaration of the proof. `Sphincs.theorems_hold` (at the end) proves the project's end
theorems, `Sphincs.Statement.Theorems` (`Sphincs/Statement/Theorems.lean`). -/

example : Sphincs.LeanSphincsStronglyUnforgeable := Sphincs.leanSphincsStronglyUnforgeable

/-- info: 'Sphincs.leanSphincsStronglyUnforgeable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sphincs.leanSphincsStronglyUnforgeable

/-- info: 'Sphincs.leanSphincsStronglyUnforgeable_iff_vcv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sphincs.leanSphincsStronglyUnforgeable_iff_vcv

/-! The statement's sizes, as its docstrings give them, and its bound below one for a nonzero
budget. -/

example : Sphincs.signatureByteCount = 5646 := by decide

example : Sphincs.contextString.length = 40 ∧ Sphincs.messageFrame.length = 42 := by decide

example : ((2 ^ 142 : Rat) + Sphincs.securitySlack) / 2 ^ 143 < 1 := by
  rw [div_lt_one (by positivity)]
  norm_num [Sphincs.securitySlack]

/-- **The end theorems of leanSPHINCS**, `Sphincs/Statement/Theorems.lean`. -/
public theorem Sphincs.theorems_hold : Sphincs.Statement.Theorems where
  leanSphincsStronglyUnforgeable := Sphincs.leanSphincsStronglyUnforgeable

/-- info: 'Sphincs.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sphincs.theorems_hold
