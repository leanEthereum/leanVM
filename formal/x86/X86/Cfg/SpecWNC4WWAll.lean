module

public import X86.Cfg.SpecWNC4WW0A
public import X86.Cfg.SpecWNC4WW0B
public import X86.Cfg.SpecWNC4WW1A
public import X86.Cfg.SpecWNC4WW1B
public import X86.Cfg.SpecWNC4WW2A
public import X86.Cfg.SpecWNC4WW2B
public import X86.Cfg.SpecWNC4WW3A
public import X86.Cfg.SpecWNC4WW3B
public import X86.Cfg.SpecWNC4WW4A
public import X86.Cfg.SpecWNC4WW4B

/-!
# `skip::sums`' fold body: the writes of every `wW`
-/

namespace X86.Pilot.NC4BodyWalks3

open X86.Sym X86.Code.F.New_call_abe710e4 X86.Pilot.NC4Walks X86.Pilot.NC4BodyModel2

@[expose] public section

theorem wW_w {r z : Nat} (hr : r < 5) (hz : z < 8) : allWithin (wW r z) [(0, 0, 92032)] = true := by
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega) with rfl | rfl | rfl | rfl | rfl
  · rcases Nat.lt_or_ge z 4 with h | h
    · exact wW_w0A z h
    · obtain ⟨u, rfl⟩ : ∃ u, z = u + 4 := ⟨z - 4, by omega⟩
      exact wW_w0B u (by omega)
  · rcases Nat.lt_or_ge z 4 with h | h
    · exact wW_w1A z h
    · obtain ⟨u, rfl⟩ : ∃ u, z = u + 4 := ⟨z - 4, by omega⟩
      exact wW_w1B u (by omega)
  · rcases Nat.lt_or_ge z 4 with h | h
    · exact wW_w2A z h
    · obtain ⟨u, rfl⟩ : ∃ u, z = u + 4 := ⟨z - 4, by omega⟩
      exact wW_w2B u (by omega)
  · rcases Nat.lt_or_ge z 4 with h | h
    · exact wW_w3A z h
    · obtain ⟨u, rfl⟩ : ∃ u, z = u + 4 := ⟨z - 4, by omega⟩
      exact wW_w3B u (by omega)
  · rcases Nat.lt_or_ge z 4 with h | h
    · exact wW_w4A z h
    · obtain ⟨u, rfl⟩ : ∃ u, z = u + 4 := ⟨z - 4, by omega⟩
      exact wW_w4B u (by omega)

end

end X86.Pilot.NC4BodyWalks3
