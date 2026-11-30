module

public import X86.Cfg.SpecWNC4WT00
public import X86.Cfg.SpecWNC4WT01
public import X86.Cfg.SpecWNC4WT02
public import X86.Cfg.SpecWNC4WT03
public import X86.Cfg.SpecWNC4WT04
public import X86.Cfg.SpecWNC4WT05
public import X86.Cfg.SpecWNC4WT06
public import X86.Cfg.SpecWNC4WT07
public import X86.Cfg.SpecWNC4WT08
public import X86.Cfg.SpecWNC4WT09

/-!
# `skip::sums`' fold body: the writes of every `wT`
-/

namespace X86.Pilot.NC4BodyWalks5

open X86.Sym X86.Code.F.New_call_abe710e4 X86.Pilot.NC4Walks X86.Pilot.NC4BodyModel4 X86.Pilot.NC4BodyWalks4
open X86.Pilot.EmbedRunModel (knownOf)

@[expose] public section

theorem wT_w {t : Nat} (ht : t < 130) : allWithin (wT t) [(0, 0, 92032)] = true := by
  obtain ⟨c, u, hu, rfl⟩ : ∃ c u, u < 13 ∧ t = 13 * c + u :=
    ⟨t / 13, t % 13, Nat.mod_lt _ (by decide), by omega⟩
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wT_w00 u hu
  · exact wT_w01 u hu
  · exact wT_w02 u hu
  · exact wT_w03 u hu
  · exact wT_w04 u hu
  · exact wT_w05 u hu
  · exact wT_w06 u hu
  · exact wT_w07 u hu
  · exact wT_w08 u hu
  · exact wT_w09 u hu

end

end X86.Pilot.NC4BodyWalks5
