module

public import Common.Sponge
public import Common.Indiff
public import Common.Transfer
public import Common.Keccak
public import Common.Lanes
public import Common.Linear
public import Common.ByteArray
public import Common.Codec
public import Common.MessageValue
public import Common.KnownAnswers
public import Common.RandomPermutation
public import Common.Probability
public import Common.FieldModulus
public import Common.FieldBridge
public import Common.Log2Ceil
public import Common.MonadMorphism
public import Common.LeanDa.Subspace
public import Common.LeanDa.Commitment
public import Common.LeanDa.WithHashBridge
public import Common.LeanXmss.Codec
public import Common.LeanXmss.Bridge
public import Common.LeanSphincs.Bridge
public import Common.WithHash

/-! The random-permutation model and the indifferentiability of the sponge (Keccak-256) from a
random oracle, with one oracle (`H`) or two (`H` and direct permutation calls `F`), on Keccak-256 and
SHAKE256 as one sponge over the one permutation, with one indifferentiability bound for both
(`Common.TwoHash`); bytes as little-endian numbers and their laws (`Common.Codec`); leanXMSS's
verifier on its fields over a permutation, the guest proofs' form, its codec and its verification
with a hash of its own, and the statement's verifier as it (`Common.LeanXmss`, `Common.WithHash`);
leanSPHINCS's verifier over a permutation and the statement's as it (`Common.LeanSphincs`); LeanDA's
algorithms with a hash of their own, its commitment and its code (`Common.LeanDa`); the statement's
fields' laws (`Common.FieldLaws`), and the statement's fields and probabilities as CompPoly's and
VCVio's (`Common.FieldBridge`, `Common.Probability`). The build fails if the axiom footprint of the
main theorems ever grows beyond Lean's three standard axioms. -/

/-- info: 'Common.indifferentiability' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Common.indifferentiability

/-- info: 'LeanXmss.verify_eq_verifyWithKeccak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanXmss.verify_eq_verifyWithKeccak

/-- info: 'Sphincs.verify_eq_verifyWithKeccak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sphincs.verify_eq_verifyWithKeccak

/-- info: 'Common.transfer' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Common.transfer

/-- info: 'Common.keccak256_transfer' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Common.keccak256_transfer

/-- info: 'Common.transfer2' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Common.transfer2

/-- info: 'Common.pathsOf_ideal2' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Common.pathsOf_ideal2

/-- info: 'Common.not_keccakNF_of_pad' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Common.not_keccakNF_of_pad

/-- info: 'Common.keccakNF_blockTo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Common.keccakNF_blockTo

/-- info: 'Common.keccak256_transfer2' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Common.keccak256_transfer2

/-- info: 'Rpm.Pr_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rpm.Pr_run

/-- info: 'LeanVM.Parameters.K.ringEquivBF' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanVM.Parameters.K.ringEquivBF

/-- info: 'LeanVM.Parameters.E.ringEquivExt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanVM.Parameters.E.ringEquivExt

/-- info: 'LeanVM.Parameters.instFieldE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanVM.Parameters.instFieldE

/-- info: 'LeanVM.Parameters.instFieldK' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanVM.Parameters.instFieldK

/-- info: 'LeanDa.commitCodewords_eq_commitCells' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanDa.commitCodewords_eq_commitCells
