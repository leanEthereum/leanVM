module

public import X86.Pilot.NC4BodyWalks4
public meta import X86.Pilot.NC4BodyWalks4

/-! # The mixed points' loop (`New_call_4`): turns 63 to 65, decided -/

namespace X86.Pilot.NC4BodyWalks4

@[expose] public section

theorem mOk21 : ∀ u < 3, mOk (63 + u) = true := by decide +kernel

theorem mOkR21 : ∀ t, 63 ≤ t → t < 66 → mOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 63 + u := ⟨t - 63, by omega⟩
  exact mOk21 u (by omega)

end

end X86.Pilot.NC4BodyWalks4
