module

public import Common.Sponge
public import Common.Indiff
public import Common.Transfer
public import Common.Keccak
public import Common.Signature
public import Common.Lanes
public import Common.PiOnly
public import Common.Duplex.Calls
public import Common.Linear
public import Common.StaticSwap
public import Common.AdvBudget
public import Common.CostCombinators
public import Common.SequenceFin
public import Common.FreshTable
public import Common.XmssCost
public import Common.SphincsCost
public import Common.ByteArray
public import Common.LoopWalk
public import Common.Codec
public import Common.MessageValue
public import Common.Message
public import Common.UniformBytes
public import Common.KnownAnswers
public import Common.Transport
public import Common.Codeword
public import Common.RandomPermutation
public import Common.Probability
public import Common.FieldModulus
public import Common.FieldBridge
public import Common.Log2Ceil
public import Common.SufCma
public import Common.SufCmaRpm
public import Common.MonadMorphism
public import Common.SchemeNaturality
public import Common.TwoHash.KeptKey

/-! The random-permutation model and the indifferentiability of the sponge (Keccak-256) from a
random oracle, with one oracle (`H`) or two (`H` and direct permutation calls `F`), the transfer of
SUF-CMA signature games, also through maps of the keys and signatures (`Common.Transport`), the
statement's model (`π` and `π⁻¹` alone) as the model with a Keccak-256 oracle whose calls are
expanded into permutation calls (`Common.PiOnly`), the duplex lemma: challenges derived by a duplex
over the random function `F` are a random oracle of the roots, up to capacity collisions
(`Common.SeedDuplex.duplex_le`), the laws of the statement's byte codecs (`Common.Codec`), the
number of target-sum codewords (`Common.Codeword`) and the lazy random oracle's fresh tables
(`Common.FreshTable`), Keccak-256 and SHAKE256 as one sponge over the one permutation, with one
indifferentiability bound for both and the transfer of SUF-CMA games of schemes that hash with both
(`Common.TwoHash`), the statement's fields' laws (`Common.FieldLaws`), and the statement's fields
and probabilities as CompPoly's and VCVio's (`Common.FieldBridge`, `Common.Probability`). The build
fails if the axiom footprint of the main theorems ever grows beyond Lean's three standard axioms. -/

/-- info: 'Common.TwoHash.xof_transfer' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Common.TwoHash.xof_transfer

/-- info: 'Common.TwoHash.mixed_wide_evalDistEq_narrow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Common.TwoHash.mixed_wide_evalDistEq_narrow

/-- info: 'Common.TwoHash.stronglyUnforgeable_of_romBoundAdv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Common.TwoHash.stronglyUnforgeable_of_romBoundAdv

/-- info: 'Common.TwoHash.KeptKey.romBoundAdv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Common.TwoHash.KeptKey.romBoundAdv

/-- info: 'Common.indifferentiability' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Common.indifferentiability

/-- info: 'Common.SufCma.stronglyUnforgeable_of_romBoundAdv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Common.SufCma.stronglyUnforgeable_of_romBoundAdv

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

/-- info: 'Common.SufCma.rpm_le_romB' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Common.SufCma.rpm_le_romB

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

/-- info: 'Rpm.SufCma.stronglyUnforgeable_iff_vcv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rpm.SufCma.stronglyUnforgeable_iff_vcv
