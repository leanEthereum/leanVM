module

public import X86.Pilot.NC4BodyWalks4
public meta import X86.Pilot.NC4BodyWalks4

/-! # The mixed points' loop (`New_call_4`): turns 0 to 2, decided -/

namespace X86.Pilot.NC4BodyWalks4

@[expose] public section

theorem mOk00 : ∀ u < 3, mOk (0 + u) = true := by decide +kernel

theorem mOkR00 : ∀ t, 0 ≤ t → t < 3 → mOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 0 + u := ⟨t - 0, by omega⟩
  exact mOk00 u (by omega)

end

end X86.Pilot.NC4BodyWalks4
