module

public import X86.Cfg.CopyRelabel

/-!
# A renamed operation runs as the operation

Under label maps related by the renaming (`LabelsRel`), each operation's renamed copy has the operation's effects:
`Operation.interp` reads labels only through its operands' interpretations and `jcc`'s target.
-/

@[expose] public section

section
variable {σ : Label → Label} {L L' : Labels} (h : LabelsRel σ L L') {A : AddressSize}
include h

theorem Operation.interp_relabel {w} (op : Operation w) (p : Std.Rco Int64) (s : MachineData)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    @Operation.interp L' A w (op.relabel σ) p s next jmp = @Operation.interp L A w op p s next jmp := by
  cases op
  case imul d _ _ =>
    cases d <;> simp only [Operation.relabel, Operation.interp, RegOrMem.interp_relabel h, Operand.interp_relabel h,
      MachineData.set_relabel h, Option.map]
  case btc d o =>
    cases d <;> rcases o with (_ | _) | _ <;>
      simp only [Operation.relabel, Operation.interp, RegOrMem.relabel, Operand.relabel, Operand.interp,
        RegOrMem.interp, MachineData.set, AddrExpr.interp_relabel h, ConstExpr.interp_relabel h]
  case cmpxchg _ d _ | xadd _ d _ =>
    cases d <;> simp only [Operation.relabel, Operation.interp, RegOrMem.relabel, RegOrMem.interp, MachineData.set,
      AddrExpr.interp_relabel h]
  case rorx | shlx | shrx | sarx =>
    cases w <;> simp only [Operation.relabel, Operation.interp, RegOrMem.interp_relabel h, ConstExpr.interp_relabel h]
  all_goals simp only [Operation.relabel, Operation.interp, RegOrMem.interp_relabel h, Operand.interp_relabel h,
      MachineData.set_relabel h, AddrExpr.interp_relabel h, ShiftCountExpr.interpMasked_relabel h,
      BitOffset.interp_relabel h, RelRegOrMem.interp_relabel h, h.label]

end

end
