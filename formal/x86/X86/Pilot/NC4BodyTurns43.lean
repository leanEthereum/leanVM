module

public import X86.Pilot.NC4BodyWalks4
public meta import X86.Pilot.NC4BodyWalks4

/-! # The mixed points' loop (`New_call_4`): turns 129 to 129, decided -/

namespace X86.Pilot.NC4BodyWalks4

@[expose] public section

theorem mOk43 : mOk 129 = true := by decide +kernel

theorem mOkR43 : ∀ t, 129 ≤ t → t < 130 → mOk t = true := fun t h1 h2 => by
  obtain rfl : t = 129 := by omega
  exact mOk43

end

end X86.Pilot.NC4BodyWalks4
