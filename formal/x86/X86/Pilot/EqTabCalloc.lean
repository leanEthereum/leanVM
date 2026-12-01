module

public import X86.Pilot.EqTabEntry

/-!
# `multilinear::eq_table`: `calloc(16384, 1)` for `low`, and the entry's two cases

From the entry walk's `calloc` leaf to its return (`AtB`); `entry` joins it with the tail case.
-/

namespace X86.Pilot.EqTab

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.EqTabWalks X86.Code.F.Multilinear_eq_table_522dbc3e
open X86.Pilot.EqTableSerial (outOf rP nOf)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- `calloc`'s stack: the frame 112 below the return address, its window below. -/
theorem stk112 {D : Nat} {m : MachineData} (hpre : Pre D m) : Stk 112 m := by
  have hN := nums hpre
  have zR := hN.zR
  have kN := hN.kN
  have zS := hN.zS
  have hW : (W 112 m).toNat = (rspOf m).toNat - (stack + 112) := toNat_below (by omega)
  obtain ⟨wm, wn, wg, -, -⟩ := sub hpre (b := W 112 m) (n := stack + 112 + 8) (by rw [hW, kN]; omega)
    (by rw [hW, kN]; omega)
  exact ⟨by omega, wm, wn, wg, hpre.df⟩

end

end

end X86.Pilot.EqTab
