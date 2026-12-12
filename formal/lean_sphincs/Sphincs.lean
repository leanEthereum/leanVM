module

public import Sphincs.Security
public import Sphincs.Correctness

/-! # The end theorem of leanSPHINCS

`Sphincs.leanSphincsStronglyUnforgeable` proves `Sphincs.LeanSphincsStronglyUnforgeable`
(`Statement/LeanSphincs.lean`): in the random-permutation model, an adversary that itself makes at
most `q` calls of `π` and `π⁻¹` and at most 340,000 signing requests forges with probability at most
`(q + 815) / 2^143`; the honest parties' hashing is not charged to `q`. Its proof is the security
proof of the scheme with typed keys and signatures (`LeanSphincs`, `leanSphincs.Rpm.standardUsers`),
carried to the statement's scheme on bytes, whose algorithms are the proof's (`Sphincs/Spec.lean`),
through the byte encoding (`Sphincs/Security.lean`), and to the statement's game, VCVio's once read
in VCVio (`Sphincs/Natural.lean`).
The axioms below pin the end theorem's footprint to Lean's three; `LeanSphincs/Axioms.lean` checks
every declaration of the proof. -/

example : Sphincs.LeanSphincsStronglyUnforgeable := Sphincs.leanSphincsStronglyUnforgeable

/-- info: 'Sphincs.leanSphincsStronglyUnforgeable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sphincs.leanSphincsStronglyUnforgeable

/-- info: 'Sphincs.leanSphincsStronglyUnforgeable_iff_vcv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sphincs.leanSphincsStronglyUnforgeable_iff_vcv

/-! leanSPHINCS correctness: the public key verifies every signature signing returns, over any pure
permutation and over Keccak-f[1600]. -/

/-- info: 'Sphincs.Correctness.verify_keygen_signWithKey' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sphincs.Correctness.verify_keygen_signWithKey

/-- info: 'Sphincs.Correctness.verify_keygen_sign' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sphincs.Correctness.verify_keygen_sign

/-- info: 'Sphincs.Correctness.verifyWithKeccak_keygen_sign' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sphincs.Correctness.verifyWithKeccak_keygen_sign

/-! The statement's sizes, as its docstrings give them, and its bound below one for a nonzero
budget. -/

example : Sphincs.signatureByteCount = 5646 := by decide

example : Sphincs.contextString.length = 40 ∧ Sphincs.messageFrame.length = 42 := by decide

example : ((2 ^ 142 : Rat) + Sphincs.securitySlack) / 2 ^ 143 < 1 := by
  rw [div_lt_one (by positivity)]
  norm_num [Sphincs.securitySlack]
