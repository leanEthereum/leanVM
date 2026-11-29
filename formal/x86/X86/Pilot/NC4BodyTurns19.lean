module

public import X86.Pilot.NC4BodyWalks4
public meta import X86.Pilot.NC4BodyWalks4

/-! # The mixed points' loop (`New_call_4`): turns 57 to 59, decided -/

namespace X86.Pilot.NC4BodyWalks4

@[expose] public section

theorem mOk19 : ∀ u < 3, mOk (57 + u) = true := by decide +kernel

theorem mOkR19 : ∀ t, 57 ≤ t → t < 60 → mOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 57 + u := ⟨t - 57, by omega⟩
  exact mOk19 u (by omega)

end

end X86.Pilot.NC4BodyWalks4
