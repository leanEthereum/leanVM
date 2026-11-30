module

public import X86.Pilot.NC10RowTab

/-!
# `New_call_10`'s row: the counts' bounds as `w170`'s exit computes them

The counts' end and start less the skipped lanes and the counts' number (`ceS`, `csS`, `cnS`), each table's value
decided (`ce_eval`, `cs_eval`, `cn_eval`), and the two
bounds checks on them (`chk2_eval`, `chk3_eval`), from the table, the switch tables' entries and the width.
-/

namespace X86.Pilot.NC10RowOpKit

open X86.Sym X86.Pilot.NC10RowModel X86.Pilot.NC10RowLoopWalks

@[expose] public section

section
variable [Labels] (E : Env) {tab : Nat} (htab : tab < 6) (hcx : E.regs .rcx = BitVec.ofNat 64 tab)
  (h4 : E.load 4 0 1 = BitVec.ofNat 64 (tget cntEndT tab)) (h5 : E.load 5 0 1 = BitVec.ofNat 64 (tget cntStartT tab))
include htab hcx

include h4 in
theorem ce_eval : ceS.eval E = BitVec.ofNat 64 (tget cntEndT tab - skipOf tab) := by
  simp only [Sym.eval, SBool.eval, hcx, h4]
  revert htab
  generalize tab = x
  intro hx
  obtain rfl | rfl | rfl | rfl | rfl | rfl : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by omega
  all_goals decide

include h5 in
theorem cs_eval : csS.eval E = BitVec.ofNat 64 (csOf tab) := by
  simp only [Sym.eval, SBool.eval, hcx, h5]
  revert htab
  generalize tab = x
  intro hx
  obtain rfl | rfl | rfl | rfl | rfl | rfl : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by omega
  all_goals decide

include h4 h5 in
theorem cn_eval (hbp : E.regs .rbp = BitVec.ofNat 64 (tget rowLenT tab)) :
    cnS.eval E = BitVec.ofNat 64 (cntN tab) := by
  simp only [Sym.eval, SBool.eval, hcx, h4, h5, hbp]
  revert htab
  generalize tab = x
  intro hx
  obtain rfl | rfl | rfl | rfl | rfl | rfl : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by omega
  all_goals decide

include h4 in
/-- `ce` within the width. -/
theorem chk2_eval (h14 : E.regs .r14 = BitVec.ofNat 64 (tget widthT tab)) :
    (SBool.and (.not (.cmp .ult .W64 ceS (.reg .r14))) (.not (.cmp .eq .W64 ceS (.reg .r14)))).eval E = false := by
  simp only [Sym.eval, SBool.eval, hcx, h4, h14]
  revert htab
  generalize tab = x
  intro hx
  obtain rfl | rfl | rfl | rfl | rfl | rfl : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by omega
  all_goals decide

include h4 h5 in
/-- `cs` at most `ce`, on 32 bits. -/
theorem chk3_eval : (SBool.cmp .ult .W32 ceS csS).eval E = false := by
  simp only [Sym.eval, SBool.eval, hcx, h4, h5]
  revert htab
  generalize tab = x
  intro hx
  obtain rfl | rfl | rfl | rfl | rfl | rfl : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by omega
  all_goals decide

end

/-- The operands' end within the width, with two slots to spare. -/
theorem op2 : ∀ tab < 6, tget opEndT tab + 2 ≤ tget widthT tab ∧ 3 ≤ tget rowLenT tab := by decide +kernel

end

end X86.Pilot.NC10RowOpKit
