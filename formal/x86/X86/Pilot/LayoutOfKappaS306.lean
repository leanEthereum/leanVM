module

public import X86.Pilot.LayoutOfKappaKit3
import all X86.Pilot.LayoutOfKappaWalks

/-!
# `cpu::layout::layout_of`: to `col_kappa_sources` and back

From block 42: the values `[0, log_mem, taus]` stored at 504, `col_kappa_sources(log_bytecode)` into the frame's
144 (`stepK306`, to `A318`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfKappaWalks
open X86.Code.F.Layout_layout_of_b7fbef7d (code)

@[expose] public section

variable [XHostV] [AllocModel]

theorem fb8 {m : MachineData} (hpre : Pre m) : Fb m + BitVec.ofNat 64 8 = F m - 8#64 := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat _ _ (by omega), g2, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
    toNat_below (by omega), g1]
  omega

/-- The frame's byte `o + j` is data memory. -/
theorem frame_some {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {o j : Nat}
    (hoj : o + j < 944) : (d.get? (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j)).isSome := by
  rw [off2, ← Fb_add]
  exact (frameM hpre hk).1 _ (by omega)

end

end X86.Pilot.LayoutOf
