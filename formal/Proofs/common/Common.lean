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
public meta import Fast.NativeExperimentAxioms

/-! The random-permutation model and the indifferentiability of the sponge (Keccak-256) from a
random oracle, with one oracle (`H`) or two (`H` and direct permutation calls `F`), the one-oracle
bound the case of a padding with several outputs (`Common.TwoHash`); bytes as little-endian numbers
and their laws (`Common.Codec`); leanXMSS's verifier on its fields over a permutation, the guest
proofs' form, its codec, and the statement's verifier as it (`Common.LeanXmss`); leanSPHINCS's
verifier over a permutation and the statement's as it (`Common.LeanSphincs`); LeanDA's commitment
with a hash of its own and the symbols as words of `E` (`Common.LeanDa`); the statement's fields'
laws (`Common.FieldLaws`), and the statement's fields and probabilities as CompPoly's and VCVio's
(`Common.FieldBridge`, `Common.Probability`). The build fails if the axiom footprint of the main
theorems grows beyond Lean's three standard axioms and, in this draft, native decision axioms. -/

/-- info: 'Common.indifferentiability' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Common.indifferentiability

/-- info: 'LeanXmss.verify_eq_verifyWithKeccak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print_experiment_axioms LeanXmss.verify_eq_verifyWithKeccak

/-- info: 'Sphincs.verify_eq_verifyWithKeccak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sphincs.verify_eq_verifyWithKeccak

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
#print_experiment_axioms Common.not_keccakNF_of_pad

/-- info: 'Common.keccakNF_blockTo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print_experiment_axioms Common.keccakNF_blockTo

/-- info: 'Common.keccak256_transfer2' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print_experiment_axioms Common.keccak256_transfer2

/-- info: 'Rpm.Pr_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print_experiment_axioms Rpm.Pr_run

/-- info: 'LeanVM.Parameters.K.ringEquivBF' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print_experiment_axioms LeanVM.Parameters.K.ringEquivBF

/-- info: 'LeanVM.Parameters.E.ringEquivExt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print_experiment_axioms LeanVM.Parameters.E.ringEquivExt

/-- info: 'LeanVM.Parameters.instFieldE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print_experiment_axioms LeanVM.Parameters.instFieldE

/-- info: 'LeanVM.Parameters.instFieldK' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print_experiment_axioms LeanVM.Parameters.instFieldK

/-- info: 'LeanDa.commitCodewords_eq_commitCells' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanDa.commitCodewords_eq_commitCells
