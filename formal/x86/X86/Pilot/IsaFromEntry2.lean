module

public import X86.Pilot.IsaFromEntry

/-!
# `Program::from`: back from `vec![0u64; 16 n]` to the first head

`w19` from `AtF`: `compiled` and `prog`'s end saved, the instruction loop's head at instruction 0 (`AtH`), `stacked`
all zeros (`curF0`). `entry`: `Steps.entry`.
-/

namespace X86.Pilot.IsaFrom

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Pilot.MallocKit
open X86.Code.F.From_3aa22174

@[expose] public section

section
variable [XHostV]

/-- Nothing stored yet: `stacked` is zero. -/
theorem curF0 (m : MachineData) (i : Nat) : curF m 0 0 i = 0 := by
  unfold curF
  by_cases h : i % nOf m < 0 ∨ (i % nOf m = 0 ∧ i / nOf m < 3 + 0)
  · simp only [h, ite_true]
    unfold stv
    have h3 : ¬(3 ≤ i / nOf m ∧ i / nOf m < 16) := by omega
    simp only [h3, ite_false]
  · simp only [h, ite_false]

end

section
variable [AllocModel] [XHostV]

end

end

end X86.Pilot.IsaFrom
