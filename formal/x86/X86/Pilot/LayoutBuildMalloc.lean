module

public import X86.Pilot.LayoutBuildIface
public import X86.Pilot.LayoutBuildWalks
public import X86.Pilot.MallocKit
public import X86.Pilot.RustAlloc
public import X86.Cfg.Tac2

/-!
# `cpu::layout::build`: `MallocOk`

The entry walk `wE`: `g_powers`' count `max(max(mem_used, prog.len()), counts)` (`gS_eval`), its check (a trap the
precondition excludes), then block 6 for a zero count (the dangling 8) or `malloc(8 count)` and `wM` to block 6 (the
null trap excluded by libc's nonnull `malloc`). Region 0 of both walks is based at `B0 m`, 752 below the entry RSP.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.LayoutBuildWalks
open X86.Code.F.Layout_build_449cb0cf (code jumps)

@[expose] public section

/-- Region 0's base: a call's return slot, 752 below the entry RSP. -/
def B0 (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 752

/-! ## Arithmetic -/

theorem maxIte (a b : BitVec 64) :
    (if (!BitVec.ult a b && !a == b) = true then a else b) = BitVec.ofNat 64 (max a.toNat b.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.max_def]
  have ha := a.isLt
  have hb := b.isLt
  by_cases h1 : a.toNat < b.toNat
  · have e : BitVec.ult a b = true := by simp [BitVec.ult, h1]
    simp only [e, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    split <;> omega
  · by_cases h2 : a = b
    · subst h2
      simp only [beq_self_eq_true, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      split <;> omega
    · have e : BitVec.ult a b = false := by simp [BitVec.ult, h1]
      have e2 : (a == b) = false := by simp [h2]
      simp only [e, e2, Bool.not_false, Bool.and_self, ↓reduceIte]
      have h3 : a.toNat ≠ b.toNat := fun h => h2 (BitVec.eq_of_toNat_eq h)
      split <;> omega

theorem maxIte2 (x c : BitVec 64) :
    (if (BitVec.ult x c || x == c) = true then c else x) = BitVec.ofNat 64 (max x.toNat c.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.max_def]
  have hx := x.isLt
  have hc := c.isLt
  by_cases h1 : x.toNat < c.toNat
  · have e : BitVec.ult x c = true := by simp [BitVec.ult, h1]
    simp only [e, Bool.true_or, ↓reduceIte]
    split <;> omega
  · by_cases h2 : x = c
    · subst h2
      simp only [beq_self_eq_true, Bool.or_true, ↓reduceIte]
      split <;> omega
    · have e : BitVec.ult x c = false := by simp [BitVec.ult, h1]
      have e2 : (x == c) = false := by simp [h2]
      simp only [e, e2, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      have h3 : x.toNat ≠ c.toNat := fun h => h2 (BitVec.eq_of_toNat_eq h)
      split <;> omega

/-- **`g_powers`' count** as the binary computes it. -/
theorem gS_eval [Labels] {E : Env} {a b c : BitVec 64} (ha : muS.eval E = a) (hb : plS.eval E = b)
    (hc : ctS.eval E = c) : gS.eval E = BitVec.ofNat 64 (gpN a.toNat b.toNat c.toNat) := by
  simp only [gS, m1S, Sym.eval, SBool.eval, ha, hb, hc, CmpOp.apply, low_W64]
  rw [maxIte, maxIte2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
    have := a.isLt; have := b.isLt; rw [Nat.max_def]; split <;> omega)]
  rfl

section
variable [AllocModel]

/-! ## The entry's numbers -/

/-- The stack's numbers. -/
structure Nums (D : Nat) (m : MachineData) : Prop where
  r0 : wN D ≤ (rspOf m).toNat
  top : (rspOf m).toNat + 8 ≤ 2 ^ 64
  w : (W D m).toNat = (rspOf m).toNat - wN D
  b0 : (B0 m).toNat = (rspOf m).toNat - 752
  f : (F m).toNat = (rspOf m).toNat - 744
  big : stack + 752 ≤ wN D

theorem nums {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) : Nums D m := by
  have r0 := h.sp
  have big : stack + 752 ≤ wN D := by unfold wN; omega
  have w : (W D m).toNat = (rspOf m).toNat - wN D := toNat_below r0
  have nw := h.wNw
  unfold NoWrap at nw
  exact ⟨r0, by omega, w, toNat_below (by omega), toNat_below (by omega), big⟩

/-- Region 0: the top 760 bytes of the window. -/
theorem reg0 {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) :
    Mapped m.dmem (B0 m) 760 ∧ NoWrap (B0 m) 760 ∧ Apart (B0 m) 760 base size := by
  have hN := nums h
  have e : B0 m = W D m + BitVec.ofNat 64 (wN D - 752) := by
    apply BitVec.eq_of_toNat_eq
    have := hN.r0
    have := hN.top
    have := hN.big
    rw [hN.b0, toNat_add_ofNat _ _ (by rw [hN.w]; omega), hN.w]
    omega
  have g := h.wG
  unfold Apart at g
  refine ⟨e ▸ h.wMap.shift (by have := hN.big; omega), ?_, ?_⟩
  · unfold NoWrap
    rw [hN.b0]
    have := hN.top
    have := hN.r0
    omega
  · unfold Apart
    rw [hN.b0]
    rw [hN.w] at g
    have := hN.r0
    have := hN.big
    omega

/-- `malloc`'s stack. -/
theorem stk {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) : Stk 752 m := by
  have hN := nums h
  have r0 := hN.r0
  have top := hN.top
  have big := hN.big
  have hw := hN.w
  have wt : (MallocKit.W 752 m).toNat = (rspOf m).toNat - (stack + 752) := by
    unfold MallocKit.W
    exact toNat_below (by omega_only [r0, big])
  have e : MallocKit.W 752 m = W D m + BitVec.ofNat 64 (wN D - (stack + 752)) := by
    apply BitVec.eq_of_toNat_eq
    rw [wt, toNat_add_ofNat _ _ (by rw [hw]; omega_only [r0, top, big]), hw]
    omega_only [r0, big]
  have g := h.wG
  unfold Apart at g
  rw [hw] at g
  refine ⟨by omega_only [r0, big], e ▸ h.wMap.shift (by omega_only [big]), ?_, ?_, h.df⟩
  · unfold NoWrap
    rw [wt]
    omega_only [top, r0, big]
  · unfold Apart
    rw [wt]
    omega_only [g, r0, big]

end

end

end X86.Pilot.LayoutBuild
