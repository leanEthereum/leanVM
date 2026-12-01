module

public import X86.Pilot.NC39DMatch
public import X86.Pilot.NC39DWalks

/-!
# `eq_sums`' fold block task: a column's turn, its tests and values

`w135`'s branch conditions as numbers (`skip_eval`, `cnt_eval`, `zero_eval`, `bnd_eval`), the slots past a column
that adds nothing (`vt_succ0`), and the row with no terms (`rowV_zero`).
-/

namespace X86.Pilot.NC39DLeaf

open X86.Sym X86.Cfg X86.Model X86.Pilot.NC39Model X86.Pilot.NC39DWalks

@[expose] public section

/-- The column ends at or before `z0`. -/
theorem skip_eval [Labels] {E : Env} {L z : BitVec 64} (hL : E.load 1 8 8 = L) (hz : E.regs .r9 = z) :
    (SBool.or (.cmp .ult .W64 (.load 1 8 8) (.reg .r9)) (.cmp .eq .W64 (.load 1 8 8) (.reg .r9))).eval E =
      decide (L.toNat ≤ z.toNat) := by
  show (CmpOp.apply .ult .W64 (E.load 1 8 8) (E.regs .r9) || CmpOp.apply .eq .W64 (E.load 1 8 8) (E.regs .r9)) = _
  rw [hL, hz, ultN, eqN]
  by_cases h : L.toNat < z.toNat
  · simp only [h, decide_true, Bool.true_or]
    exact (decide_eq_true (Nat.le_of_lt h)).symm
  · simp only [h, decide_false, Bool.false_or]
    by_cases h' : L.toNat = z.toNat
    · simp only [h', decide_true]
      exact (decide_eq_true (Nat.le_refl _)).symm
    · simp only [h', decide_false]
      exact (decide_eq_false (by omega)).symm

/-- `min(lo.len(), len - z0)`, `len - z0` not wrapping. -/
theorem cnt_eval [Labels] {E : Env} {L z N : BitVec 64} (hL : E.load 1 8 8 = L) (hz : E.regs .r9 = z)
    (hN : E.load 2 16 8 = N) (hlt : z.toNat < L.toNat) :
    cntS.eval E = BitVec.ofNat 64 (min N.toNat (L.toNat - z.toNat)) := by
  have hs : (L - z).toNat = L.toNat - z.toNat := BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_lt hlt))
  show (if CmpOp.apply .ult .W64 (E.load 2 16 8) (BinOp.apply .sub .W64 (E.load 1 8 8) (E.regs .r9)) = true
    then E.load 2 16 8 else BinOp.apply .sub .W64 (E.load 1 8 8) (E.regs .r9)) = _
  rw [hL, hz, hN, ultN]
  simp only [BinOp.apply, low_W64, ext_W64, hs, decide_eq_true_eq]
  split
  · rw [Nat.min_eq_left (by omega)]; exact toN_of N
  · rw [Nat.min_eq_right (by omega), ← hs]; exact toN_of _
where toN_of (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- `TEST cnt, cnt` then `JE`. -/
theorem zero_eval [Labels] {E : Env} {c : Nat} (hc : cntS.eval E = BitVec.ofNat 64 c) (hc64 : c < 2 ^ 64) :
    (SBool.cmp .eq .W64 (.bin .and .W64 cntS cntS) (.lit 0)).eval E = decide (c = 0) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (cntS.eval E) (cntS.eval E)) (BitVec.ofNat 64 0) = _
  rw [andZ, hc, eqN, lt64 hc64]
  rfl

/-- `hi[h]`'s bounds check. -/
theorem bnd_eval [Labels] {E : Env} {h L : BitVec 64} (hh : E.regs .rbp = h) (hL : E.load 3 16 8 = L) :
    (SBool.not (.cmp .ult .W64 (.reg .rbp) (.load 3 16 8))).eval E = decide (L.toNat ≤ h.toNat) := by
  show (!CmpOp.apply .ult .W64 (E.regs .rbp) (E.load 3 16 8)) = _
  rw [hh, hL, ultN]
  by_cases hc : h.toNat < L.toNat
  · simp only [hc, decide_true, Bool.not_true]; exact (decide_eq_false (by omega)).symm
  · simp only [hc, decide_false, Bool.not_false]; exact (decide_eq_true (by omega)).symm

/-- `reduce` of zero. -/
theorem red64_zero : ReduceMap.red64 0 0 = 0 := by decide

/-- The row with no terms is zero. -/
theorem rowV_zero {m : MachineData} {h t : Nat} (hc : cnt m h t = 0) : rowV m h t = pair 0 0 := by
  unfold rowV uw
  rw [hc]
  simp only [xs]
  rw [red64_zero]

variable [XHostV]

/-- Past a column that adds nothing. -/
theorem vt_succ0 {m : MachineData} {b i h t : Nat} {p : BitVec 64} {d : DataMem} (hV : VT m b i h t p d)
    (h0 : term m h t = 0) : VT m b i h (t + 1) p d := fun t' ht' => by
  rw [hV t' ht']
  congr 1
  by_cases e : t' = t
  · subst e; simp only [Nat.lt_irrefl, ↓reduceIte, Nat.lt_succ_self, h0]
  · by_cases l : t' < t
    · simp only [l, ↓reduceIte, show t' < t + 1 by omega]
    · simp only [l, ↓reduceIte, show ¬t' < t + 1 by omega]

/-- A column that ends at or before `z0` adds nothing. -/
theorem term_skip {m : MachineData} {h t : Nat} (hs : clt m t ≤ z0 m h) : term m h t = 0 := by
  unfold term
  simp only [show ¬(t < nz m ∧ z0 m h < clt m t) by omega, ↓reduceIte]

end

end X86.Pilot.NC39DLeaf
