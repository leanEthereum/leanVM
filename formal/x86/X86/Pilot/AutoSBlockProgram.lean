module

public import X86.Auto.SBlockP1
public import X86.Pilot.Program

/-!
# `Sequences::block` on a `StackXf` in the program (X86/Auto)

`Block_6b0bc3d6` with `self` a `StackXf` (the tag word 1): the 64 words `x_at::<F64>` of the row's coefficients
(`Auto.SBlock.PreV1`/`PostV`); `whir_lanes::row::<F64>` and `x_at::<F64>` by their program theorems. The `Lanes` and
`FoldedXf` variants are not proved.
-/

namespace X86.Pilot

@[expose] public section

/-- **`Sequences::block`, `StackXf` variant**, its contract as views. -/
theorem blockStackXfV [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Block_6b0bc3d6.offset) Auto.SBlock.PreV1 Auto.SBlock.PostV :=
  Auto.SBlock.spec1 (X86.Code.F.Block_6b0bc3d6.placed h)
    (Spec.at_entry (X86.Code.F.Whir_lanes_row_47b037e3.placed h) X86.Code.F.Whir_lanes_row_47b037e3.entry_at
      (whirRow8 h))
    (Spec.at_entry (X86.Code.F.Xmul_x_at_940e32ff.placed h) X86.Code.F.Xmul_x_at_940e32ff.entry_at (xmulXAt h))

end

end X86.Pilot
