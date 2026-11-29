module

public import X86.Pilot.NC4BodyWalks4
public meta import X86.Pilot.NC4BodyWalks4

/-! # The mixed points' loop (`New_call_4`): turns 36 to 38, decided -/

namespace X86.Pilot.NC4BodyWalks4

@[expose] public section

theorem mOk12 : ∀ u < 3, mOk (36 + u) = true := by decide +kernel

theorem mOkR12 : ∀ t, 36 ≤ t → t < 39 → mOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 36 + u := ⟨t - 36, by omega⟩
  exact mOk12 u (by omega)

end

end X86.Pilot.NC4BodyWalks4
