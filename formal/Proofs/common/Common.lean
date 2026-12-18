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
public import Common.RandomPermutationEager
public import Common.Probability
public import Common.Interactive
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

/-! The random-permutation model and the indifferentiability of the sponge (Keccak-256) from a
random oracle, with one oracle (`H`) or two (`H` and direct permutation calls `F`), the one-oracle
bound the case of a padding with several outputs (`Common.TwoHash`); bytes as little-endian numbers
and their laws (`Common.Codec`); leanXMSS's verifier on its fields over a permutation, the guest
proofs' form, its codec, and the statement's verifier as it (`Common.LeanXmss`); leanSPHINCS's
verifier over a permutation and the statement's as it (`Common.LeanSphincs`); LeanDA's commitment
with a hash of its own and the symbols as words of `E` (`Common.LeanDa`); the statement's fields'
laws (`Common.FieldLaws`), and the statement's fields and probabilities as CompPoly's and VCVio's
(`Common.FieldBridge`, `Common.Probability`); and a strategy with a secret in a randomized
environment: the secret's posterior, the lifting of an equivalence against fixed answers to every
environment, and the secret's unpredictability (`Common.Interactive`). The build fails if the
axiom footprint of the main theorems ever grows beyond Lean's three standard axioms. -/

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

/-- info: 'Common.Interactive.posterior_resample' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Common.Interactive.posterior_resample

/-- info: 'Common.Interactive.adaptive_equiv_untilBad' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Common.Interactive.adaptive_equiv_untilBad

/-- info: 'Common.Interactive.secret_unpredictable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Common.Interactive.secret_unpredictable

/-- info: 'Common.Interactive.secret_unpredictable_end' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Common.Interactive.secret_unpredictable_end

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
