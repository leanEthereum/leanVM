module

public import X86.Pilot.CovZero
public import X86.Pilot.CovToC40
public import X86.Pilot.CovOneWalks

/-!
# `coverage::sorted_firsts` at `n = 1`

From `c40`: `out` joins the heap (`addOut1`), the vector's block first (`At2H.permHeap`); `toC171` frees that block
(`At2H.free`), the order's word `0` kept; `toC1X` walks to the exit's cut; `oneExit` gives `Post` with the result
`Vec { cap: 1, ptr: order, len: 1 }`; `onePath` composes them after `toC40`.
-/

namespace X86.Pilot.CovOne

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.Cov X86.Pilot.CovFill


@[expose] public section

section
variable [AllocModel]

/-- Back from `free`: the order (ghost 18) live, born, its word 0; `n = 1`. -/
def P171 (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Keep m0 d ∧ HeapBlk m0 (g 18) ((g Reg64.rdx.idx).toNat * 8) d ∧ word d.dmem (g 18) = 0 ∧
    (g Reg64.rdx.idx).toNat = 1

/-- At the exit: capacity and length `n`. -/
def P1X (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P171 m0 g d ∧ g 19 = g Reg64.rdx.idx ∧ g 20 = g Reg64.rdx.idx

variable [XHostV] {k : Nat} {m0 : MachineData}

omit [AllocModel] in
end

end

end X86.Pilot.CovOne
