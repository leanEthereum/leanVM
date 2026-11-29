module

public import X86.Pilot.NC4BodyWalks4
public meta import X86.Pilot.NC4BodyWalks4

/-! # The mixed points' loop (`New_call_4`): turns 117 to 119, decided -/

namespace X86.Pilot.NC4BodyWalks4

@[expose] public section

theorem mOk39 : ∀ u < 3, mOk (117 + u) = true := by decide +kernel

theorem mOkR39 : ∀ t, 117 ≤ t → t < 120 → mOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 117 + u := ⟨t - 117, by omega⟩
  exact mOk39 u (by omega)

end

end X86.Pilot.NC4BodyWalks4
