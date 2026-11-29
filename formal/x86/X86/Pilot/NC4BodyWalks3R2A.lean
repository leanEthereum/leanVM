module

public import X86.Pilot.NC4BodyWalks3
public meta import X86.Pilot.NC4BodyWalks3

/-! # The weights' runs of row 2's steps (`New_call_4`), decided, the first four -/

namespace X86.Pilot.NC4BodyWalks3

@[expose] public section

theorem wOk2A : ∀ z < 4, wOk 2 z = true := by decide +kernel

end

end X86.Pilot.NC4BodyWalks3
