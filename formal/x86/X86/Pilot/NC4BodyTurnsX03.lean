module

public import X86.Pilot.NC4BodyWalks5
public meta import X86.Pilot.NC4BodyWalks5

/-! # `New_call_4`'s sums: `xOk` for 78 to 103, decided -/

namespace X86.Pilot.NC4BodyWalks5

@[expose] public section

theorem xOk03 : ∀ u < 26, xOk (78 + u) = true := by decide +kernel

theorem xOkR03 : ∀ t, 78 ≤ t → t < 104 → xOk t = true := fun t h1 h2 => by
  obtain ⟨u, rfl⟩ : ∃ u, t = 78 + u := ⟨t - 78, by omega⟩
  exact xOk03 u (by omega)

end

end X86.Pilot.NC4BodyWalks5
