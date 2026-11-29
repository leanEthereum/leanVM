module

public import X86.Pilot.NC4BodyWalks4
public meta import X86.Pilot.NC4BodyWalks4

/-! # The mixed points' loop (`New_call_4`): turns 33 to 35, decided -/

namespace X86.Pilot.NC4BodyWalks4

@[expose] public section

theorem mOk11 : ∀ u < 3, mOk (33 + u) = true := by decide +kernel

theorem mOkR11 : ∀ t, 33 ≤ t → t < 36 → mOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 33 + u := ⟨t - 33, by omega⟩
  exact mOk11 u (by omega)

end

end X86.Pilot.NC4BodyWalks4
