module

public import X86.Pilot.WitPH343S

/-!
# `Witness::prove`'s head: the zero value and the size (walks `w357a`, `w357b`, cut 357 to 368)

The size check's trap refuted (`tl m i ≤ 2 ^ 60 - 1`, `16 tl m i ≤ 2 ^ 63 - 8`), the zero value stored at 59456
from XMM0, the size `16 tl m i` in RDI.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts X86.Pilot.WitPWalks X86.Pilot.WitPWalksKit
  X86.Code.F.Prove
open X86.Pilot.StackOpenDefs (at' esAt vecE eAt)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_gone aG mapped_get none_of_kept seg8)

@[expose] public section

/-- A table's length by `n_log`, `seg_log` and the turn. -/
def tlv (n s i : Nat) : Nat := if i = 0 then 3200 * (2 ^ n / 512) * 2 ^ s else 3200 * (2 ^ n / 512) * 2 ^ s / 2

theorem tl_eq [XHost] (m : MachineData) (i : Nat) : tl m i = tlv (shapeOf m).nLog (shapeOf m).segLog i := rfl

/-- The size check passes for `t`, the size is `16 t`, as a boolean. -/
def szB (t : Nat) : Bool :=
  ((BitVec.ofNat 64 t).ult (BitVec.ofNat 64 1152921504606846975) ||
      BitVec.ofNat 64 t == BitVec.ofNat 64 1152921504606846975) &&
    ((BinOp.apply .shl .W64 (BitVec.ofNat 64 t) (BitVec.ofNat 64 4)).ult (BitVec.ofNat 64 9223372036854775800) ||
      BinOp.apply .shl .W64 (BitVec.ofNat 64 t) (BitVec.ofNat 64 4) == BitVec.ofNat 64 9223372036854775800) &&
    (BinOp.apply .shl .W64 (BitVec.ofNat 64 t) (BitVec.ofNat 64 4) == BitVec.ofNat 64 (16 * t)) &&
    decide (0 < t) && decide (16 * t < 2 ^ 63)

/-- The size check passes for `t`, the size is `16 t`. -/
def SzOk (t : Nat) : Prop :=
  ((BitVec.ofNat 64 t).ult (BitVec.ofNat 64 1152921504606846975) ||
      BitVec.ofNat 64 t == BitVec.ofNat 64 1152921504606846975) = true ∧
    ((BinOp.apply .shl .W64 (BitVec.ofNat 64 t) (BitVec.ofNat 64 4)).ult (BitVec.ofNat 64 9223372036854775800) ||
      BinOp.apply .shl .W64 (BitVec.ofNat 64 t) (BitVec.ofNat 64 4) == BitVec.ofNat 64 9223372036854775800) = true ∧
    BinOp.apply .shl .W64 (BitVec.ofNat 64 t) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * t) ∧
    0 < t ∧ 16 * t < 2 ^ 63

theorem szOk_of {t : Nat} (h : szB t = true) : SzOk t := by
  simp only [szB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Both tables' sizes pass. -/
theorem tabT : ∀ s ≤ 5, ∀ n < 64, 9 ≤ n → n + s ≤ 56 → (szB (tlv n s 0) && szB (tlv n s 1)) = true := by
  decide +kernel

/-- `n_log + seg_log ≤ 56`: `committed`'s `8 * 2 ^ stack_log` bytes do not wrap. -/
theorem tabB2 [XHost] {C : Callees} {R : Rep C} {K : Nat} {m : MachineData} [AllocModel] (hpre : Pre C R K m) :
    (shapeOf m).nLog + (shapeOf m).segLog ≤ 56 := by
  have hn := hpre.cm.2.1
  unfold NoWrap at hn
  rw [(X86.Pilot.WitPChal.run_ok hpre).2] at hn
  have h2 : 2 ^ (shapeOf m).stackLog ≤ 2 ^ 61 := by omega
  have h3 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2
  have h4 := segSlot hpre.sh
  unfold Shape.stackLog at h3
  omega

/-- **The size check passes** at turn `i`. -/
theorem szOk [XHost] {C : Callees} {R : Rep C} {K : Nat} {m : MachineData} [AllocModel] (hpre : Pre C R K m)
    {i : Nat} (hi : i < 2) : SzOk (tl m i) := by
  obtain ⟨b1, -, b3, b4⟩ := tabB hpre
  have h := tabT _ b3 _ b4 b1 (tabB2 hpre)
  rw [Bool.and_eq_true] at h
  rw [tl_eq]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · exact szOk_of h.1
  · exact szOk_of h.2

/-- The size check's condition: both bytes set. -/
theorem cond357 [Labels] (E : Env) (c1 c2 : SBool) :
    SBool.eval E (.cmp .eq .W8 (.bin .and .W8 (.bin .merge .W8 (.reg .rax) (.ite c1 (.lit 1) (.lit 0)))
      (.bin .merge .W8 (.reg .rcx) (.ite c2 (.lit 1) (.lit 0)))) (.lit 0)) =
      !(SBool.eval E c1 && SBool.eval E c2) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply]
  rw [X86.Sym.Gf2.low8_replaceLow, X86.Sym.Gf2.low8_replaceLow]
  cases SBool.eval E c1 <;> cases SBool.eval E c2 <;> decide

end

end X86.Pilot.WitPHead
