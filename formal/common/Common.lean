import Common.Sponge
import Common.Indifferentiability.Main
import Common.Transfer
import Common.Keccak
import Common.Signature
import Common.Lanes
import Common.PiOnly
import Common.Duplex.Calls
import Common.Linear
import Common.StaticSwap
import Common.AdvBudget
import Common.CostCombinators
import Common.SequenceFin
import Common.ByteArray
import Common.Field
import Common.FieldBits
import Common.RoundByRound.SpecRules.Frame
import Common.RoundByRound.Strategy
import Common.KeccakLanes
import Common.Stack
import Common.Verifier.EqKernel
import Common.Verifier.Tables
import Common.Verifier.Multiaffine
import Common.RoundByRound.Script
import Common.RoundByRound.Prob
import Common.Bridges.ToCompPoly.Multilinear
import Common.Bridges.ToCompPoly.Stacking
import Common.Bridges.ToCompPoly.AmbientStacking
import Common.Bridges.ToCompPoly.PowerBatching
import Common.Bridges.ToArkLib.InnerProduct
import Common.Proximity.Ood
import Common.ToMathlib.List
import Common.ToMathlib.Finset

/-! The random-permutation model and the indifferentiability of the sponge (Keccak-256) from a
random oracle, with one oracle (`H`) or two (`H` and direct permutation calls `F`), the transfer of
SUF-CMA signature games, the statement's model (`π` and `π⁻¹` alone) as the model with a Keccak-256
oracle whose calls are expanded into permutation calls (`Common.PiOnly`), and the duplex lemma:
challenges derived by a duplex over the random function `F` are a random oracle of the roots, up to
capacity collisions (`Common.SeedDuplex.duplex_le`). The round-by-round calculus of verifier programs (`Common/RoundByRound/`: the interactive reading, doom certificates, interactive strategies, and the rules of `Common.Statement.Verifier.RoundByRound`'s specifications) is the proof side of the language the projects state their protocols in. The build fails if the axiom footprint of the
main theorems ever grows beyond Lean's three standard axioms. -/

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

