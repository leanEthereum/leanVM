module

public import Common.Sponge
public import Common.Indiff.Main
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

/-! The random-permutation model and the indifferentiability of the sponge (Keccak-256) from a
random oracle, with one oracle (`H`) or two (`H` and direct permutation calls `F`), the transfer of
SUF-CMA signature games, the statement's model (`π` and `π⁻¹` alone) as the model with a Keccak-256
oracle whose calls are expanded into permutation calls (`Common.PiOnly`), and the duplex lemma:
challenges derived by a duplex over the random function `F` are a random oracle of the roots, up to
capacity collisions (`Common.SeedDuplex.duplex_le`). Also the laws of the statement's byte codecs
(`Common.Codec`), the decoders the known-answer tools read keys and signatures with
(`Common.KnownAnswers`), a SUF-CMA game carried through maps of the keys, the signing answers and
the forgeries (`Common.Transport`), the number of target-sum codewords as a digit of one numeral
(`Common.Codeword`) and the lazy random oracle's fresh tables (`Common.FreshTable`).
The build fails if the axiom footprint of the main theorems ever grows beyond Lean's three standard
axioms. -/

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

