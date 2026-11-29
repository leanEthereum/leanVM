module

public import X86.Pilot.NC4BodyWalks4
public meta import X86.Pilot.NC4BodyWalks4

/-! # The mixed points' loop (`New_call_4`): turns 27 to 29, decided -/

namespace X86.Pilot.NC4BodyWalks4

@[expose] public section

theorem mOk09 : ∀ u < 3, mOk (27 + u) = true := by decide +kernel

theorem mOkR09 : ∀ t, 27 ≤ t → t < 30 → mOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 27 + u := ⟨t - 27, by omega⟩
  exact mOk09 u (by omega)

end

end X86.Pilot.NC4BodyWalks4
