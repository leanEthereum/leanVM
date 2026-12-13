import HashSignatures.Signature
import HashSignatures.StaticSwap
import HashSignatures.AdvBudget
import HashSignatures.CostCombinators
import HashSignatures.SequenceFin
import HashSignatures.LoopWalk
import HashSignatures.FreshTable
import HashSignatures.Codec
import HashSignatures.MessageValue
import HashSignatures.Message
import HashSignatures.UniformBytes
import HashSignatures.KnownAnswers
import HashSignatures.Transport
import HashSignatures.SufCma
import HashSignatures.SufCmaRpm
import HashSignatures.SchemeNaturality
import HashSignatures.TwoHash.KeptKey

/-! The hash-based signatures' shared base: their algorithms (`HashSignatures/Statement/HashSignatures.lean`) and the
SUF-CMA game (`HashSignatures/Statement/SufCma.lean`), and the proofs leanXMSS, leanSPHINCS and the aggregation guest
share: the SUF-CMA game in VCVio (`HashSignatures/SufCma.lean`), the statement's game as it
(`Rpm.SufCma.stronglyUnforgeable_iff_vcv`), the SUF-CMA game of a hash-query scheme in the random-oracle and
random-permutation models and their transfer (`Common.SufCma.rpm_le_romB`), also through maps of the keys and
signatures (`HashSignatures/Transport.lean`), the game over `π` alone (`HashSignatures/PiOnly.lean`), the bound from a
random-oracle bound on the adversary (`Common.SufCma.stronglyUnforgeable_of_romBoundAdv`), its form for schemes that
hash with both Keccak-256 and SHAKE256 (`HashSignatures/TwoHash/`), kept keys and static swaps
(`HashSignatures/StaticSwap.lean`), the laws of the byte codecs (`HashSignatures/Codec.lean`), the lazy random
oracle's fresh tables (`HashSignatures/FreshTable.lean`), and the combinators' costs in permutation calls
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

/-- info: 'Common.TwoHash.stronglyUnforgeable_of_romBoundAdv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Common.TwoHash.stronglyUnforgeable_of_romBoundAdv

/-- info: 'Common.TwoHash.KeptKey.romBoundAdv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Common.TwoHash.KeptKey.romBoundAdv

/-- info: 'Rpm.SufCma.stronglyUnforgeable_iff_vcv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rpm.SufCma.stronglyUnforgeable_iff_vcv
