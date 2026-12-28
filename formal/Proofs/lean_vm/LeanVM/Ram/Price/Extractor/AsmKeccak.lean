module

public import LeanVM.Ram.Price.Extractor.AsmKit

/-!
# Price models: Keccak-f

The models (`AsmKit.lean`) of Keccak-f as the run computes it (`AS/Fast/Keccak.lean`): a lane
(`Keccak.lane`, an array's entry), a rotation (`rot`), θ, ρπ, χι, a round, the `24` rounds.
Every function here runs on a fixed shape, so each model is a constant (`keccak_eq`). ρπ reads
each lane's source and rotation from two arrays (`piTable`, `rhoTable`), two entries a lane.
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram.Price

@[expose] public section

/-- `Keccak.lane a i`: the call, the entry. -/
def laneM : ℕ := call 2 + get + body

end

end LeanVM.Ram.Price.Ext
