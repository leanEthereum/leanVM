module

public import X86.Pilot.LayoutOfMidPre2

/-!
# `cpu::layout::layout_of`: what a `table_blocks` call did

`table_blocks`' postcondition at a call (`TBc`, side `s`) read in the turn's terms (`TBX`): every data byte off the
side's old `Vec<Block>` buffer (`OBs`) and its `Vec<Vec<Coord>>` buffer (`VB`), fresh at the entry or a frame byte
outside the side's header, kept; data memory and the registry's entries there kept; the side's `Vec<Block>` its old
elements then one per flush; its new buffer's bytes outside the old one not data memory before. Then the frame's
bytes outside the header (`TBX.frame`) and the headers the turn reads (`TBX.hdr`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit

@[expose] public section

/-- Side `s`'s old `Vec<Block>` buffer, its `Vec<Vec<Coord>>` buffer. -/
def OBs (m : MachineData) (s : Nat) (d : DataMem) (a : BitVec 64) : Prop :=
  InRange (ptrAt d (vo m s)) (blkAt d (vo m s) 80) a
def VB (m : MachineData) (s : Nat) (d : DataMem) (a : BitVec 64) : Prop :=
  InRange (ptrAt d (hv m s)) (blkAt d (hv m s) 24) a

section
variable [XHostV] [AllocModel]

end

end

end X86.Pilot.LayoutOf
