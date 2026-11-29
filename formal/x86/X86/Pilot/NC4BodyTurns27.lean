module

public import X86.Pilot.NC4BodyWalks4
public meta import X86.Pilot.NC4BodyWalks4

/-! # The mixed points' loop (`New_call_4`): turns 81 to 83, decided -/

namespace X86.Pilot.NC4BodyWalks4

@[expose] public section

theorem mOk27 : ∀ u < 3, mOk (81 + u) = true := by decide +kernel

theorem mOkR27 : ∀ t, 81 ≤ t → t < 84 → mOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 81 + u := ⟨t - 81, by omega⟩
  exact mOk27 u (by omega)

end

end X86.Pilot.NC4BodyWalks4
