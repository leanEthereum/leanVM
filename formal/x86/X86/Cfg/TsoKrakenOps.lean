module

public import X86.Cfg.TsoKrakenTac

/-!
# Every general-purpose operation simulates itself on a related memory

`sim_operation`: each case of `Operation.interp` is a composition of the constructs `TsoKrakenSim` has rules for, so
`sim_auto` (`TsoKrakenTac`) applies them construct by construct, after splitting the cases whose effects branch on
their syntax (`bswap` by width, `cmpxchg`, `xadd` and `btc` by operand kind).
-/

namespace X86.Conc

@[expose] public section

variable {Rm : DataMem → DataMem → Prop}

/-- **A general-purpose operation run on a related memory simulates it.** -/
theorem sim_operation (hR : MemSim Rm) [Labels] [AddressSize] {w : Width} (op : Operation w) (p : Std.Rco Int64)
    {s : MachineData} {D : DataMem} (hD : Rm s.dmem D) {next next' : MachineData → Effects}
    {jmp jmp' : Int64 → MachineData → Effects}
    (hn : ∀ t D', Rm t.dmem D' → Sim Rm (next t) (next' { t with dmem := D' }))
    (hj : ∀ pc t D', Rm t.dmem D' → Sim Rm (jmp pc t) (jmp' pc { t with dmem := D' })) :
    Sim Rm (op.interp p s next jmp) (op.interp p { s with dmem := D } next' jmp') := by
  cases op
  case bswap => cases w <;> simp only [Operation.interp] <;> sim_auto
  case cmpxchg _ d _ | xadd _ d _ => cases d <;> simp only [Operation.interp] <;> sim_auto
  case btc d o => cases d <;> rcases o with (_ | _) | _ <;> simp only [Operation.interp] <;> sim_auto
  all_goals simp only [Operation.interp]
  all_goals sim_auto

end

end X86.Conc
