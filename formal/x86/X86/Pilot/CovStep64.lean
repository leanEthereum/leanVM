module

public import X86.Pilot.CovPassKit

/-!
# `coverage::sorted_firsts`: a block's head

`step64`: block `t` at `lo < n` (`Blk`, `blocks_iff`): `mid = min (lo + w) n`, `hi = min (lo + 2 w) n`, the merge
starts at `i = lo`, `j = mid` (`passAux_step`); the bounds checks and the empty block refuted.
-/

namespace X86.Pilot.CovPass

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.Cov X86.Pilot.CovFill


@[expose] public section

/-- `lo + 2 w`. -/
def s2wS : Sym := .bin .add .W64 (.bin .add .W64 (.var 32) (.var 32)) (.var 34)

/-- `hi`. -/
def hiS : Sym := .ite (.cmp .ult .W64 s2wS (.var Reg64.rdx.idx)) s2wS (.var Reg64.rdx.idx)

/-- `mid`. -/
def midS : Sym := .ite (.not (.cmp .ult .W64 (.bin .add .W64 (.var 34) (.var 32)) (.var Reg64.rdx.idx)))
  (.var Reg64.rdx.idx) (.bin .add .W64 (.var 34) (.var 32))

/-- A block's start below `n`. -/
theorem lo_lt {n w t : Nat} (hw : 0 < w) (hn : 0 < n) (h : t < blocks n w) : 2 * w * t < n :=
  (CovModel.blocks_iff hn (by omega)).mpr h

section
variable [XHostV] [AllocModel] {k : Nat} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

end

end

end X86.Pilot.CovPass
