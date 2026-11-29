module

public import X86.Pilot.NC4BodyWalks4
public meta import X86.Pilot.NC4BodyWalks4

/-! # The mixed points' loop (`New_call_4`): turns 111 to 113, decided -/

namespace X86.Pilot.NC4BodyWalks4

@[expose] public section

theorem mOk37 : ∀ u < 3, mOk (111 + u) = true := by decide +kernel

theorem mOkR37 : ∀ t, 111 ≤ t → t < 114 → mOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 111 + u := ⟨t - 111, by omega⟩
  exact mOk37 u (by omega)

end

end X86.Pilot.NC4BodyWalks4
