module

public import X86.Pilot.NC4BodyWalks3
public meta import X86.Pilot.NC4BodyWalks3

/-! # The weights' runs of row 4's steps (`New_call_4`), decided, the first four -/

namespace X86.Pilot.NC4BodyWalks3

@[expose] public section

theorem wOk4A : ∀ z < 4, wOk 4 z = true := by decide +kernel

end

end X86.Pilot.NC4BodyWalks3
