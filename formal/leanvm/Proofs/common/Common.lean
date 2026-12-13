module

public import Common.Field
public import Common.FieldBits
public import Common.KeccakLanes
public import Common.Rerun
public import Common.Sponge
public import Common.Indifferentiability
public import Common.Transfer
public import Common.Keccak
public import Common.Lanes
public import Common.PiOnly
public import Common.Duplex.Calls
public import Common.Linear
public import Common.CostCombinators
public import Common.ByteArray
public import Common.Codeword
public import Common.RandomPermutation
public import Common.Probability
public import Common.FieldModulus
public import Common.FieldBridge
public import Common.Log2Ceil
public import Common.MonadMorphism
public import Common.MulNPoly
public import Common.PowN
public import Common.TwoHash.Keccak
public import Common.TwoHash.TwoOracles
public import Common.TwoHash.Lemmas

/-! The random-permutation model and the indifferentiability of the sponge (Keccak-256) from a
random oracle, with one oracle (`H`) or two (`H` and direct permutation calls `F`), the statement's
model (`π` and `π⁻¹` alone) as the model with a Keccak-256 oracle whose calls are expanded into
permutation calls (`Common.PiOnly`), the duplex lemma: challenges derived by a duplex over the
random function `F` are a random oracle of the roots, up to capacity collisions
(`Common.SeedDuplex.duplex_le`), the number of target-sum codewords (`Common.Codeword`),
Keccak-256 and SHAKE256 as one sponge over the one permutation, with one indifferentiability bound
for both (`Common.TwoHash`), the statement's fields' laws (`Common.FieldLaws`), and the statement's
fields and probabilities as CompPoly's and VCVio's (`Common.FieldBridge`, `Common.Probability`).
The round-by-round calculus of verifier programs and the generic IOP toolkit are `iop`'s; the
signatures' SUF-CMA games are `hash_signatures`'. The build fails if the axiom footprint of the main
theorems ever grows beyond Lean's three standard axioms. -/

/-- info: 'Common.TwoHash.xof_transfer' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Common.TwoHash.xof_transfer

/-- info: 'Common.TwoHash.mixed_wide_evalDistEq_narrow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Common.TwoHash.mixed_wide_evalDistEq_narrow

/-- info: 'Common.indifferentiability' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Common.indifferentiability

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

/-- info: 'Common.runK_relabel' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Common.runK_relabel

/-- info: 'Common.runK_expand' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Common.runK_expand

/-- info: 'Common.isWeightBound_expand_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Common.isWeightBound_expand_iff

/-- info: 'Common.SeedDuplex.duplex_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Common.SeedDuplex.duplex_le

/-- info: 'Common.run'_romImpl_evalDistEq_eager' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Common.run'_romImpl_evalDistEq_eager

/-- info: 'Common.run_rerun' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Common.run_rerun

/-- info: 'Rpm.Pr_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rpm.Pr_run

/-- info: 'Common.Parameters.K.ringEquivBF' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Common.Parameters.K.ringEquivBF

/-- info: 'Common.Parameters.E.ringEquivExt' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Common.Parameters.E.ringEquivExt

/-- info: 'Common.Parameters.instFieldE' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Common.Parameters.instFieldE

/-- info: 'Common.Parameters.instFieldK' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Common.Parameters.instFieldK

