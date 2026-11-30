module

public import X86.Pilot.ProjAcc
public import X86.Pilot.ProjLoopKit

/-!
# `Terms::project`: one element added to the rows

The inner loop's body adds element `i` of task `t`'s part into its sequence's row: `RowsAt t i` to `RowsAt t (i + 1)`
(`rows_el`); after the task's last element, the next task's start (`rows_next`).
-/

namespace X86.Pilot.Proj

open X86 X86.Sym

@[expose] public section

theorem rows_next {X : PIx} {m : MachineData} {q : BitVec 64} {t : Nat} {d : DataMem} (h : RowsAt X m q t (row m) d) :
    RowsAt X m q (t + 1) 0 d := fun qq hq w hw => by
  rw [← accP_next X m qq hw]
  exact h qq hq w hw

/-- Word index `2 (qq row) + w` against the element `e`: distinct. -/
theorem idx_ne {m : MachineData} {qq a i w : Nat} (hw : w < 2 * row m) (hi : i < row m)
    (hn : ¬(qq = a ∧ (w = 2 * i ∨ w = 2 * i + 1))) :
    2 * (qq * row m) + w ≠ 2 * (a * row m + i) ∧ 2 * (qq * row m) + w ≠ 2 * (a * row m + i) + 1 := by
  rcases Nat.lt_trichotomy qq a with h | h | h
  · have : qq * row m + row m ≤ a * row m := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h
    omega
  · subst h
    omega
  · have : a * row m + row m ≤ qq * row m := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h
    omega

/-- **One element added.** -/
theorem rows_el {X : PIx} {m : MachineData} {q : BitVec 64} {t i : Nat} {d d' : DataMem} (hr : RowsAt X m q t i d)
    (ht : t < tot m) (hi : i < row m) (hq : q.toNat + 16 * (nSeq m * row m) ≤ 2 ^ 64)
    {Y : BitVec 64 → Prop} (hY : ∀ x, Y x → ¬InRange q (16 * (nSeq m * row m)) x)
    (hs : SameOutside d d' (fun x => InRange (q + BitVec.ofNat 64 (16 * (t / nR m * row m + i))) 16 x ∨ Y x))
    (h0 : word d' (q + BitVec.ofNat 64 (16 * (t / nR m * row m + i))) =
      word d (q + BitVec.ofNat 64 (16 * (t / nR m * row m + i))) ^^^ X.val m t (2 * i))
    (h1 : word d' (q + BitVec.ofNat 64 (16 * (t / nR m * row m + i) + 8)) =
      word d (q + BitVec.ofNat 64 (16 * (t / nR m * row m + i) + 8)) ^^^ X.val m t (2 * i + 1)) :
    RowsAt X m q t (i + 1) d' := by
  intro qq hqq w hw
  have sr := seq_row ht
  have hql : qq * row m + row m ≤ nSeq m * row m := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hqq
  rw [accP_el]
  by_cases hsel : qq = t / nR m ∧ (w = 2 * i ∨ w = 2 * i + 1)
  · obtain ⟨rfl, hw' | hw'⟩ := hsel
    · subst hw'
      rw [show 16 * (t / nR m * row m) + 8 * (2 * i) = 16 * (t / nR m * row m + i) by omega, h0,
        show 16 * (t / nR m * row m + i) = 16 * (t / nR m * row m) + 8 * (2 * i) by omega,
        hr _ hqq _ (by omega)]
      simp
    · subst hw'
      rw [show 16 * (t / nR m * row m) + 8 * (2 * i + 1) = 16 * (t / nR m * row m + i) + 8 by omega, h1,
        show 16 * (t / nR m * row m + i) + 8 = 16 * (t / nR m * row m) + 8 * (2 * i + 1) by omega,
        hr _ hqq _ (by omega)]
      simp
  · simp only [hsel, ite_false]
    rw [show accP X m t i qq w ^^^ 0 = accP X m t i qq w from BitVec.xor_zero, ← hr qq hqq w hw]
    obtain ⟨n1, n2⟩ := idx_ne hw hi hsel
    refine hs.word fun j hj hx => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    have e1 : (q + BitVec.ofNat 64 (16 * (t / nR m * row m + i))).toNat = q.toNat + 16 * (t / nR m * row m + i) :=
      toNat_add_ofNat _ _ (by omega)
    rcases hx with hx | hx
    · rw [inRange_iff (by rw [e1]; omega), e1, toNat_add_ofNat _ _ (by omega)] at hx
      omega
    · exact hY _ hx ((inRange_iff hq).mpr (by rw [toNat_add_ofNat _ _ (by omega)]; omega))

end

end X86.Pilot.Proj
