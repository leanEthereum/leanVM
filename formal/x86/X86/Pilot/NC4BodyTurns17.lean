module

public import X86.Pilot.NC4BodyWalks4
public meta import X86.Pilot.NC4BodyWalks4

/-! # The mixed points' loop (`New_call_4`): turns 51 to 53, decided -/

namespace X86.Pilot.NC4BodyWalks4

@[expose] public section

theorem mOk17 : ∀ u < 3, mOk (51 + u) = true := by decide +kernel

theorem mOkR17 : ∀ t, 51 ≤ t → t < 54 → mOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 51 + u := ⟨t - 51, by omega⟩
  exact mOk17 u (by omega)

end

end X86.Pilot.NC4BodyWalks4
