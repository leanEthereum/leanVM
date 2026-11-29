module

public import X86.Pilot.NC4BodyWalks4
public meta import X86.Pilot.NC4BodyWalks4

/-! # The mixed points' loop (`New_call_4`): turns 114 to 116, decided -/

namespace X86.Pilot.NC4BodyWalks4

@[expose] public section

theorem mOk38 : ∀ u < 3, mOk (114 + u) = true := by decide +kernel

theorem mOkR38 : ∀ t, 114 ≤ t → t < 117 → mOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 114 + u := ⟨t - 114, by omega⟩
  exact mOk38 u (by omega)

end

end X86.Pilot.NC4BodyWalks4
