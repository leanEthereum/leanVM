module

public import X86.Pilot.NC4BodyWalks3
public meta import X86.Pilot.NC4BodyWalks3

/-! # The weights' runs of row 0's steps (`New_call_4`), decided, the last four -/

namespace X86.Pilot.NC4BodyWalks3

@[expose] public section

theorem wOk0B : ∀ z < 4, wOk 0 (z + 4) = true := by decide +kernel

end

end X86.Pilot.NC4BodyWalks3
