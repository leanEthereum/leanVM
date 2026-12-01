module

public import X86.Pilot.EqSumsS162
import all X86.Pilot.EqSumsWalks
public meta import X86.Code.F.Multilinear_eq_sums_30834eaa
public meta import X86.Sym

/-!
# `multilinear::eq_sums`: the return

`s204Ok`: from `free(lo)`'s return (`A204`), walk `w204` pops the callee-saved registers and returns; `Post` from
what `A204` carries.
-/

namespace X86.Pilot.EqSums

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqSumsWalks X86.Code.F.Multilinear_eq_sums_30834eaa

@[expose] public section

theorem popsW {m d : MachineData} (hcf : CallFrame m (B m) (ws m) d) :
    ∀ p ∈ pops, p.2 + 8 ≤ 336 ∧ word d.dmem (B m + BitVec.ofNat 64 p.2) = m.regs.get64 p.1 := by
  intro p hp
  simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, hcf.word_at (by simp [ws])⟩

section
variable [XHostV] [AllocModel]

end

end

end X86.Pilot.EqSums
