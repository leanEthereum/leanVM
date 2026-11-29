module

public import X86.Pilot.NC4BodyWalks3
public meta import X86.Pilot.NC4BodyWalks3

/-! # The weights' runs of row 3's steps (`New_call_4`), decided, the last four -/

namespace X86.Pilot.NC4BodyWalks3

@[expose] public section

theorem wOk3B : ∀ z < 4, wOk 3 (z + 4) = true := by decide +kernel

end

end X86.Pilot.NC4BodyWalks3
