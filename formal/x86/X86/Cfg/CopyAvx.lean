module

public import X86.Cfg.CopyRelabel

/-!
# A renamed vector operation runs as the operation

The vector operations' counterpart of `Operation.interp_relabel` (`X86.Cfg.CopyOp`).
-/

@[expose] public section

section
variable {σ : Label → Label} {L L' : Labels} (h : LabelsRel σ L L') {A : AddressSize}
include h

theorem AvxOperation.interp_relabel {w} (op : AvxOperation w) (p : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) :
    @AvxOperation.interp L' A w (op.relabel σ) p s next = @AvxOperation.interp L A w op p s next := by
  cases op <;> simp only [AvxOperation.relabel, AvxOperation.interp, AvxRegOrMem.interp_relabel h,
    AvxRegOrMem.interpNarrow_relabel h, MachineData.setAvx_relabel h, MachineData.setAvxLegacy_relabel h,
    RegOrMem.interp_relabel h, MachineData.set_relabel h, ConstExpr.interp_relabel h]

end

end
