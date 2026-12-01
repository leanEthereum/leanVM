module

public import X86.Pilot.NewCall0XProgram
public import X86.Pilot.NewCall0SKit
public import X86.Pilot.NewCall0W2
public import X86.Code.F.New_call_8b9d0ddb
public import X86.Sym
public import X86.Pilot.Memset
public import X86.Pilot.NewCall0WBase
public import X86.Pilot.NewCall0SKit2
public import X86.Pilot.NewCall0SSteps7
public import X86.Pilot.NewCall0SKit4
public import X86.Pilot.NewCall0SLemmas
public import X86.Pilot.NewCall0W3
public import X86.Pilot.NewCall0W4
public import X86.Pilot.NewCall0SKit5
public import X86.Pilot.NewCall0SKit15
public import X86.Pilot.NewCall0SKit7
public import X86.Pilot.NewCall0SW682
public import X86.Pilot.NewCall0SKit9
public import X86.Pilot.NewCall0XKit5
public import X86.Pilot.NewCall0XSteps1
public import X86.Pilot.NewCall0W5
public import X86.Pilot.NewCall0SKit10
public import X86.Pilot.NewCall0SKit11
public import X86.Pilot.NewCall0SKit13
public import X86.Pilot.PathRange
public import X86.Pilot.NewCall0XKit3
public import X86.Pilot.NewCall0SKit14
public import X86.Pilot.NewCall0SKit16
public import X86.Pilot.NewCall0SKit17
public import X86.Code.F.Hints_digit_hints_05ea7afd
public import X86.Pilot.NewCall0SKit18
public import X86.Pilot.NewCall0SCopy
public import X86.Pilot.NewCall0SKit19
public import X86.Pilot.NewCall0SKit3
public import X86.Pilot.NewCall0SSteps6
public import X86.Pilot.NewCall0SKit20
public import X86.Sym.Facts
public import X86.Pilot.NewCall0SDig
public import X86.Pilot.NewCall0SKit21
public import X86.Pilot.NewCall0SLeaf
public import X86.Pilot.NewCall0XKit4
public import X86.Pilot.NewCall0XW1367
public import X86.Pilot.NewCall0XKit22
public import X86.Pilot.NewCall0XKit21
public import X86.Pilot.NewCall0SSteps4
public import X86.Pilot.NewCall0SSteps9
public import X86.Pilot.DropCall3Program
public import X86.Pilot.SweepKProgram
public import X86.Pilot.SweepPSProgram
public import X86.Pilot.SweepSTLvProgram

/-!
# `__aggregate_with`'s witness task in the program, its leanXMSS and leanSPHINCS arms by steps

`newCall0X` with the leanSPHINCS branch from its steps (`NewCall0SComp.Steps`): the slots' meaning
`NewCall0XModel.RVg` with a leanSPHINCS slot's `lean_sphincs_hints` result (`NewCall0SModel.RVs`), the precondition
`NewCall0XModel.Pg` with `NewCall0SModel.PS`; the child's meaning and precondition still parameters (`newCall0XS`).
All the leanSPHINCS steps are discharged in the program (`steps_of`, their callees `memset`, `memcpy`,
`Hasher::update`, `finalize`, `th`, `path_range`, `Hints::push`, `push_packed` and the streams' drop by their program
theorems, `malloc` and `free` by libc's; `newCall0XSP`). `Rest` is empty; `newCall0XSR` keeps its former signature
for its callers.
-/

namespace X86.Pilot

@[expose] public section

end

namespace NewCall0SProgram

@[expose] public section

variable [XHostV] [AllocModel]

/-- **The steps not yet proved**: none. -/
structure Rest (k : Nat) : Prop

end

end NewCall0SProgram

@[expose] public section

end

end X86.Pilot
