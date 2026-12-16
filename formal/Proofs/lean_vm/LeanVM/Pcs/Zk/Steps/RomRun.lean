module

public import LeanVM.Pcs.Zk.Hybrids

/-!
# The state of the random-oracle run

The one state of a run of the Merkle-lazy game in the random-oracle world (`RomState`): the
simulator's and the cache of the two random oracles.
-/

@[expose] public section

namespace LeanPcs.Zk

/-- The state of the random-oracle run: the indifferentiability simulator's, and the cache of the
two random oracles. -/
abbrev RomState : Type := RomSim × RomCache

end LeanPcs.Zk

end
