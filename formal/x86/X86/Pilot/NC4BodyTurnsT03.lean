module

public import X86.Pilot.NC4BodyWalks5
public meta import X86.Pilot.NC4BodyWalks5

/-! # `New_call_4`'s sums: `tOk` for 39 to 51, decided -/

namespace X86.Pilot.NC4BodyWalks5

@[expose] public section

theorem tOk03 : ∀ u < 13, tOk (39 + u) = true := by decide +kernel

theorem tOkR03 : ∀ t, 39 ≤ t → t < 52 → tOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 39 + u := ⟨t - 39, by omega⟩
  exact tOk03 u (by omega)

end

end X86.Pilot.NC4BodyWalks5
