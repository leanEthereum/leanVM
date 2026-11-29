module

public import X86.Pilot.NC4BodyWalks4
public meta import X86.Pilot.NC4BodyWalks4

/-! # The mixed points' loop (`New_call_4`): turns 108 to 110, decided -/

namespace X86.Pilot.NC4BodyWalks4

@[expose] public section

theorem mOk36 : ∀ u < 3, mOk (108 + u) = true := by decide +kernel

theorem mOkR36 : ∀ t, 108 ≤ t → t < 111 → mOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 108 + u := ⟨t - 108, by omega⟩
  exact mOk36 u (by omega)

end

end X86.Pilot.NC4BodyWalks4
