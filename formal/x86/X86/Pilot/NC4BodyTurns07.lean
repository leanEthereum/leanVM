module

public import X86.Pilot.NC4BodyWalks4
public meta import X86.Pilot.NC4BodyWalks4

/-! # The mixed points' loop (`New_call_4`): turns 21 to 23, decided -/

namespace X86.Pilot.NC4BodyWalks4

@[expose] public section

theorem mOk07 : ∀ u < 3, mOk (21 + u) = true := by decide +kernel

theorem mOkR07 : ∀ t, 21 ≤ t → t < 24 → mOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 21 + u := ⟨t - 21, by omega⟩
  exact mOk07 u (by omega)

end

end X86.Pilot.NC4BodyWalks4
