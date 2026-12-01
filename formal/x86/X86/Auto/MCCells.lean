module

public import X86.Auto.MCCellsCuts
public meta import X86.Auto.MCCellsCuts
public meta import X86.Auto.PoolNA

/-!
# `Stable_parallel_map_collect_a8689864` (`map_collect`, no allocation) by the generic wrapper

The header `(0, 1, n)` written, the closure's 32 bytes copied, the data's word after
it `1`; the tasks' family any `Family` (`NAW.specI`: its facts `NAFam` the caller's).
-/

namespace X86.Auto.MCCells

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Stable_parallel_map_collect_a8689864

@[expose] public section

/-- The wrapper's code. -/
def N : NAW where
  code := code
  jumps := jumps
  stops := sk.stops
  fsz := 64
  ret0 := cE.ret
  cD := cD

/-- The task's code. -/
abbrev task : Label := X86.Code.F.New_call_f0940e8a.sym

theorem ok : N.ok 32 task = true := by decide +kernel

end

end X86.Auto.MCCells
