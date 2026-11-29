module

public import X86.Pilot.NC4BodyWalks4
public meta import X86.Pilot.NC4BodyWalks4

/-! # The mixed points' loop (`New_call_4`): turns 6 to 8, decided -/

namespace X86.Pilot.NC4BodyWalks4

@[expose] public section

theorem mOk02 : ∀ u < 3, mOk (6 + u) = true := by decide +kernel

theorem mOkR02 : ∀ t, 6 ≤ t → t < 9 → mOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 6 + u := ⟨t - 6, by omega⟩
  exact mOk02 u (by omega)

end

end X86.Pilot.NC4BodyWalks4
