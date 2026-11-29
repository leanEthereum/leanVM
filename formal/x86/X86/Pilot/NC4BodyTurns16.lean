module

public import X86.Pilot.NC4BodyWalks4
public meta import X86.Pilot.NC4BodyWalks4

/-! # The mixed points' loop (`New_call_4`): turns 48 to 50, decided -/

namespace X86.Pilot.NC4BodyWalks4

@[expose] public section

theorem mOk16 : ∀ u < 3, mOk (48 + u) = true := by decide +kernel

theorem mOkR16 : ∀ t, 48 ≤ t → t < 51 → mOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 48 + u := ⟨t - 48, by omega⟩
  exact mOk16 u (by omega)

end

end X86.Pilot.NC4BodyWalks4
