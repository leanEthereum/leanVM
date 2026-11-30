module

public import X86.Pilot.ProjArith
public import X86.Pilot.TWPArith

/-!
# `Terms::project`: the rows while summing

`accV c q w`: word `w` of sequence `q`'s row after the tasks before `c` (its ranges below `c`); `accP c i q w` with the
first `i` elements of task `c` added. From zero (`accP_zero`) one element (`accP_el`) and one task (`accP_next`) at a
time to the result (`accP_end`).
-/

namespace X86.Pilot.Proj

open X86.Pilot.TWP (xsR xsR_self xsR_succ)

@[expose] public section

/-- Word `w` of sequence `qq`'s row after the tasks before `c`. -/
def accV (X : PIx) (m : MachineData) (c qq w : Nat) : BitVec 64 :=
  xsR (fun kk => X.val m (qq * nR m + kk) w) 0 (min (nR m) (c - qq * nR m))

/-- With the first `i` elements of task `c`. -/
def accP (X : PIx) (m : MachineData) (c i qq w : Nat) : BitVec 64 :=
  accV X m c qq w ^^^ (if qq = c / nR m ∧ w < 2 * i then X.val m c w else 0)

/-- **The rows' words** at `q` in `d`: the tasks before `c` and `i` elements of task `c` added. -/
def RowsAt (X : PIx) (m : MachineData) (q : BitVec 64) (c i : Nat) (d : DataMem) : Prop :=
  ∀ qq < nSeq m, ∀ w < 2 * row m, word d (q + BitVec.ofNat 64 (16 * (qq * row m) + 8 * w)) = accP X m c i qq w

theorem accP_zero (X : PIx) (m : MachineData) (qq w : Nat) : accP X m 0 0 qq w = 0 := by
  unfold accP accV
  rw [Nat.zero_sub, Nat.min_zero, xsR_self]
  simp

/-- One more task. -/
theorem accV_succ (X : PIx) (m : MachineData) (c qq w : Nat) :
    accV X m (c + 1) qq w = accV X m c qq w ^^^ (if qq = c / nR m then X.val m c w else 0) := by
  have hn := nR_pos m
  have hdm := Nat.div_add_mod c (nR m)
  have hml := Nat.mod_lt c hn
  have e1 : (qq + 1) * nR m = qq * nR m + nR m := Nat.succ_mul _ _
  unfold accV
  rcases Nat.lt_trichotomy qq (c / nR m) with hl | he | hg
  · have h1 : (qq + 1) * nR m ≤ c := (Nat.le_div_iff_mul_le hn).mp hl
    have : ¬qq = c / nR m := by omega
    simp only [this, ite_false]
    rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
    exact BitVec.xor_zero.symm
  · have : qq = c / nR m := he
    simp only [this, ite_true]
    rw [← this]
    have h2 : qq * nR m + c % nR m = c := by rw [Nat.mul_comm, this]; exact hdm
    rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega), show c + 1 - qq * nR m = (c - qq * nR m) + 1 by
      omega, xsR_succ _ (Nat.zero_le _), show qq * nR m + (c - qq * nR m) = c by omega]
  · have h1 : c < qq * nR m := by
      have := (Nat.div_lt_iff_lt_mul hn).mp hg
      omega
    have : ¬qq = c / nR m := by omega
    simp only [this, ite_false]
    rw [show c + 1 - qq * nR m = 0 by omega, show c - qq * nR m = 0 by omega]
    exact BitVec.xor_zero.symm

/-- One more element of task `c`. -/
theorem accP_el (X : PIx) (m : MachineData) (c i qq w : Nat) :
    accP X m c (i + 1) qq w =
      accP X m c i qq w ^^^ (if qq = c / nR m ∧ (w = 2 * i ∨ w = 2 * i + 1) then X.val m c w else 0) := by
  unfold accP
  rw [BitVec.xor_assoc]
  congr 1
  by_cases hq : qq = c / nR m
  · by_cases hw : w < 2 * i
    · have : ¬(w = 2 * i ∨ w = 2 * i + 1) := by omega
      simp [hq, hw, this, show w < 2 * (i + 1) by omega]
    · by_cases hw2 : w = 2 * i ∨ w = 2 * i + 1
      · simp [hq, hw, hw2, show w < 2 * (i + 1) by omega]
      · simp [hq, hw, hw2, show ¬w < 2 * (i + 1) by omega]
  · simp [hq]

/-- Task `c` done. -/
theorem accP_next (X : PIx) (m : MachineData) {c w : Nat} (qq : Nat) (hw : w < 2 * row m) :
    accP X m c (row m) qq w = accP X m (c + 1) 0 qq w := by
  unfold accP
  rw [accV_succ]
  by_cases hq : qq = c / nR m
  · simp [hq, hw]
  · simp [hq]

/-- All tasks done: the result. -/
theorem accP_end (X : PIx) (m : MachineData) {qq : Nat} (hq : qq < nSeq m) (w : Nat) :
    accP X m (tot m) 0 qq w = rowV X m qq w := by
  unfold accP accV rowV
  have h1 : qq * nR m + nR m ≤ tot m := by
    unfold tot
    rw [← Nat.succ_mul, Nat.mul_comm (nR m)]
    exact Nat.mul_le_mul_right _ hq
  simp only [show ¬w < 2 * 0 by omega, and_false, ite_false]
  rw [Nat.min_eq_left (by omega)]
  exact BitVec.xor_zero

end

end X86.Pilot.Proj
