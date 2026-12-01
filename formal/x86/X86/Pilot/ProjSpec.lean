module

public import X86.Pilot.ProjS160

/-!
# `Terms::project`: the contract

The entry to the third division (`entry`, `step26`, `step35`, the divisions), the parts' buffer (`step44`, `step63`),
`dispatch` (`step72`), the rows (`step88`), then the summing loops as one (`sums`, `Sym.loop` on
`(row + 1) (tasks - t)`, less `1 + i` inside a task: `step99`, `step106`, `step122`), the frees (`frees`, on
`2 (tasks - b)`: `step144`, `step149`) and the return (`step160`).
-/

namespace X86.Pilot.Proj

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Project_97fe86b2
open X86.Pilot.DispatchAlloc (ADispatchSpec)

@[expose] public section

/-- The summing loops' measure before task `t`. -/
def M (m : MachineData) (t : Nat) : Nat := (row m + 1) * (tot m - t)

theorem M_succ {m : MachineData} {t : Nat} (ht : t < tot m) : M m t = M m (t + 1) + (row m + 1) := by
  unfold M
  rw [show tot m - t = (tot m - (t + 1)) + 1 by omega, Nat.mul_succ]

section
variable [AllocModel] [XHostV]

/-- The summing loops' invariant: the head before task `t`, the inner head before element `i`. -/
def LInv (k : Nat) (X : PIx) (m : MachineData) (p c q : BitVec 64) (d0 : DataMem) (n : Nat) (st : MachineState) :
    Prop :=
  (∃ t, n = M m t ∧ H99 k X m p c q d0 t st) ∨ (∃ t i, n = M m t - 1 - i ∧ I122 k X m p c q d0 t i st)

/-- The frees' invariant: the head before part `b`, after its `free`. -/
def FInv (D k : Nat) (X : PIx) (m : MachineData) (p c q : BitVec 64) (d0 : DataMem) (n : Nat) (st : MachineState) :
    Prop :=
  (∃ b, n = 2 * (tot m - b) ∧ F144 D k X m p c q d0 b st) ∨
    (∃ b, n = 2 * (tot m - b) - 1 ∧ A149 D k X m p c q d0 b st)

end

end

end X86.Pilot.Proj
