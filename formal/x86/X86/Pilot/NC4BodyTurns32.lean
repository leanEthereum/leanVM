module

public import X86.Pilot.NC4BodyWalks4
public meta import X86.Pilot.NC4BodyWalks4

/-! # The mixed points' loop (`New_call_4`): turns 96 to 98, decided -/

namespace X86.Pilot.NC4BodyWalks4

@[expose] public section

theorem mOk32 : ∀ u < 3, mOk (96 + u) = true := by decide +kernel

theorem mOkR32 : ∀ t, 96 ≤ t → t < 99 → mOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 96 + u := ⟨t - 96, by omega⟩
  exact mOk32 u (by omega)

end

end X86.Pilot.NC4BodyWalks4
