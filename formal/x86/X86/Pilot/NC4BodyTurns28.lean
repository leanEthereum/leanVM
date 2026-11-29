module

public import X86.Pilot.NC4BodyWalks4
public meta import X86.Pilot.NC4BodyWalks4

/-! # The mixed points' loop (`New_call_4`): turns 84 to 86, decided -/

namespace X86.Pilot.NC4BodyWalks4

@[expose] public section

theorem mOk28 : ∀ u < 3, mOk (84 + u) = true := by decide +kernel

theorem mOkR28 : ∀ t, 84 ≤ t → t < 87 → mOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 84 + u := ⟨t - 84, by omega⟩
  exact mOk28 u (by omega)

end

end X86.Pilot.NC4BodyWalks4
