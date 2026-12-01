module

public import X86.Auto.SBlockP2
public import X86.Pilot.Program

/-!
# `Sequences::block` on a `FoldedXf` in the program (X86/Auto)

`Block_6b0bc3d6` with `self` a `FoldedXf` (the tag word 2): limb `j` of the 64 words `x_at::<F128>` of the folded
lane's row (`Auto.SBlock.PreV2`/`PostV`); `whir_lanes::row::<F128>` and `x_at::<F128>` by their program theorems.
-/

namespace X86.Pilot

@[expose] public section

/-- **`Sequences::block`, `FoldedXf` variant**, its contract as views. -/
theorem blockFoldedV [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Block_6b0bc3d6.offset) Auto.SBlock.PreV2 Auto.SBlock.PostV :=
  Auto.SBlock.spec2 (X86.Code.F.Block_6b0bc3d6.placed h)
    (Spec.at_entry (X86.Code.F.Whir_lanes_row_5dede984.placed h) X86.Code.F.Whir_lanes_row_5dede984.entry_at
      (whirRow h))
    (Spec.at_entry (X86.Code.F.Xmul_x_at_5fe99578.placed h) X86.Code.F.Xmul_x_at_5fe99578.entry_at
      (xmulXAtF128 h))

end

end X86.Pilot
