module

public import X86.Cfg.TsoKrakenTac

/-!
# Every vector operation simulates itself on a related memory

`sim_avxOperation`: as `sim_operation` for `AvxOperation.interp`, construct by construct (`sim_auto`).
-/

namespace X86.Conc

@[expose] public section

variable {Rm : DataMem → DataMem → Prop}

/-- **A vector operation run on a related memory simulates it.** -/
theorem sim_avxOperation (hR : MemSim Rm) [Labels] [AddressSize] {w : AvxWidth} (op : AvxOperation w)
    (p : Std.Rco Int64) {s : MachineData} {D : DataMem} (hD : Rm s.dmem D) {next next' : MachineData → Effects}
    (hn : ∀ t D', Rm t.dmem D' → Sim Rm (next t) (next' { t with dmem := D' })) :
    Sim Rm (op.interp p s next) (op.interp p { s with dmem := D } next') := by
  cases op
  all_goals simp only [AvxOperation.interp]
  all_goals sim_auto

end

end X86.Conc
