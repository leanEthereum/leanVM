module

public import X86.Pilot.LayoutOfMidPre

/-!
# `cpu::layout::layout_of`: `table_blocks`' precondition (`tbPre`)

Its window (`stack + 952` bytes below the frame's end) inside `W`; `out` and `&flushes` frame words; the side's
`Vec<Block>`, `Vec<Vec<Coord>>` and row buffers fresh at the entry, so apart from what is data memory there (the
window, the frame, the read-only objects); the coordinates' bytes in `YM`, so in `table_blocks`' `Yt`.
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfTurnWalks (nCc)

@[expose] public section

variable [XHostV] [AllocModel]

/-- The frame's bytes data memory at the entry. -/
theorem frM {m : MachineData} (hpre : Pre m) {o n : Nat} (h : o + n ≤ 944) :
    Mapped m.dmem (F m + BitVec.ofNat 64 o) n := by
  have := (frameM hpre (fun _ h => h)).1.shift (o := o + 16) (n' := n) (by omega)
  rwa [Fb_add] at this

end

end X86.Pilot.LayoutOf
