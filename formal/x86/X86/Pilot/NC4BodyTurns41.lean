module

public import X86.Pilot.NC4BodyWalks4
public meta import X86.Pilot.NC4BodyWalks4

/-! # The mixed points' loop (`New_call_4`): turns 123 to 125, decided -/

namespace X86.Pilot.NC4BodyWalks4

@[expose] public section

theorem mOk41 : ∀ u < 3, mOk (123 + u) = true := by decide +kernel

theorem mOkR41 : ∀ t, 123 ≤ t → t < 126 → mOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 123 + u := ⟨t - 123, by omega⟩
  exact mOk41 u (by omega)

end

end X86.Pilot.NC4BodyWalks4
