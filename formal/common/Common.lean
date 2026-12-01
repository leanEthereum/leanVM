import Common.ByteArray
import Common.Linear
import Common.QueryCost
import Common.Prob
import Common.RomComm
import Common.Rerun
import Common.Fold
import Common.EthLibSufCma

/-! The proofs shared by the projects: the statement's SUF-CMA game of an EthLib scheme as EthLib's
(`Common.EthLibGame.stronglyUnforgeable_of_ethLib`), and generic tools for random-oracle games:
query costs, game-playing lemmas, commuting random-oracle queries, recomputing a coin-free
computation, and folding a random oracle into a state. The build fails if the axiom footprint of
the main theorems ever grows beyond Lean's three standard axioms. -/

/-- info: 'Common.EthLibGame.stronglyUnforgeable_of_ethLib' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Common.EthLibGame.stronglyUnforgeable_of_ethLib

/-- info: 'Common.run_rerun' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Common.run_rerun
