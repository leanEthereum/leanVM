module

public import X86.Pilot.CovEntry
public import X86.Pilot.CovExit
public import X86.Pilot.CovFill2
public import X86.Pilot.CovZeroWalks
public import X86.Cfg.Sim2HeapAdd

/-!
# `coverage::sorted_firsts` at `n = 0`

`toC32`: the entry jumps to 32. `toC40z`: `vec![0; 0]`, its empty block the heap range (`At2H.fromElemUsize`), the
registry the same. `addOut`: `out` joins the heap (`At2H.addHeap`). `toCX`: the walk to the exit's cut, `out` its
element region. `zeroExit`: the result `Vec { cap: 0, ptr: 8, len: 0 }` and `Post`. `zeroPath` composes them.
-/

namespace X86.Pilot.CovZero

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.Cov X86.Pilot.CovFill
open X86.Pilot.CovEntry


@[expose] public section

section
variable [AllocModel]

/-- At 32: the registry kept, `n = 0`. -/
def P32 (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop := Keep m0 d ∧ g Reg64.rdx.idx = 0

/-- Back from `vec![0; 0]`: its capacity (ghost 23) 0. -/
def P40 (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop := P32 m0 g d ∧ g 23 = 0

/-- At the exit: `Vec { cap: 0, ptr: 8, len: 0 }`. -/
def PX (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P32 m0 g d ∧ g 19 = 0 ∧ g 18 = BitVec.ofNat 64 8 ∧ g 20 = 0

variable [XHostV] {k : Nat} {m0 : MachineData}

omit [AllocModel] in
end

end

end X86.Pilot.CovZero
