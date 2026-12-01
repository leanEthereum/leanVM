module

public import X86.Auto.SBlockP0
public import X86.Pilot.Program

/-!
# `Sequences::block` on `Lanes` in the program (X86/Auto)

`Block_6b0bc3d6` with `self` a `Lanes` (the tag word 0): the block is the row's 64 words, or zero past it
(`Auto.SBlock.PreV0`/`PostV`); `whir_lanes::row::<F64>`, `memcpy` and `memset` (called by tail jumps) by their program
theorems. The `FoldedXf` variant is not proved.
-/

namespace X86.Pilot

@[expose] public section

/-- **`Sequences::block`, `Lanes` variant**, its contract as views. -/
theorem blockLanesV [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Block_6b0bc3d6.offset) Auto.SBlock.PreV0 Auto.SBlock.PostV :=
  Auto.SBlock.spec0 (X86.Code.F.Block_6b0bc3d6.placed h)
    (Spec.at_entry (X86.Code.F.Whir_lanes_row_47b037e3.placed h) X86.Code.F.Whir_lanes_row_47b037e3.entry_at
      (whirRow8 h))
    (memcpy h) (memset h)

end

end X86.Pilot
