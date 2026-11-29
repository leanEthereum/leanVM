module

public import X86.Pilot.NC4BodyWalks4
public meta import X86.Pilot.NC4BodyWalks4

/-! # The mixed points' loop (`New_call_4`): turns 9 to 11, decided -/

namespace X86.Pilot.NC4BodyWalks4

@[expose] public section

theorem mOk03 : ∀ u < 3, mOk (9 + u) = true := by decide +kernel

theorem mOkR03 : ∀ t, 9 ≤ t → t < 12 → mOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 9 + u := ⟨t - 9, by omega⟩
  exact mOk03 u (by omega)

end

end X86.Pilot.NC4BodyWalks4
