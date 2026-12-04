import HashSignatures.Signature
import HashSignatures.StaticSwap
import HashSignatures.AdvBudget
import HashSignatures.CostCombinators
import HashSignatures.SequenceFin
import HashSignatures.LoopWalk

/-! The hash-based signatures' shared base: their algorithms (`HashSignatures/Statement/HashSignatures.lean`) and the
SUF-CMA game (`HashSignatures/Statement/SufCma.lean`), and the proofs leanXMSS, leanSPHINCS and the aggregation guest
share: the SUF-CMA game of a hash-query scheme in the random-oracle and random-permutation models and their
transfer (`Common.SufCma.rpm_le_romB`), the game over `π` alone (`HashSignatures/PiOnly.lean`), the bound from a
random-oracle bound on the adversary (`Common.SufCma.stronglyUnforgeable_of_romBoundAdv`), kept keys and static
swaps (`HashSignatures/StaticSwap.lean`), and the combinators' costs in permutation calls
(`HashSignatures/CostCombinators.lean`). The build fails if the axiom footprint of the main theorems ever grows
beyond Lean's three standard axioms. -/

/-- info: 'Common.SufCma.stronglyUnforgeable_of_romBoundAdv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Common.SufCma.stronglyUnforgeable_of_romBoundAdv

/-- info: 'Common.SufCma.rpm_le_romB' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Common.SufCma.rpm_le_romB
