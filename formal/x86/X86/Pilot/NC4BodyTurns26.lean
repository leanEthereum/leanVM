module

public import X86.Pilot.NC4BodyWalks4
public meta import X86.Pilot.NC4BodyWalks4

/-! # The mixed points' loop (`New_call_4`): turns 78 to 80, decided -/

namespace X86.Pilot.NC4BodyWalks4

@[expose] public section

theorem mOk26 : ∀ u < 3, mOk (78 + u) = true := by decide +kernel

theorem mOkR26 : ∀ t, 78 ≤ t → t < 81 → mOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 78 + u := ⟨t - 78, by omega⟩
  exact mOk26 u (by omega)

end

end X86.Pilot.NC4BodyWalks4
