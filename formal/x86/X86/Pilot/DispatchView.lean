module

public import X86.Pilot.DispatchKit

/-!
# A task's entry from a dispatch entry: what carries over

A `DispatchKit.TaskIn` agrees with the dispatch entry only on the footprint, so a task's precondition is rebuilt from
the dispatch entry's facts: a range mapped there is mapped at the task's entry (`mapped_of_agree`), a word there is
the same word (`word_of_agree`), and a range the task's stack misses byte by byte is apart from it
(`apart_of_notIn`, both nonempty).
-/

namespace X86.Pilot.DispatchKit

open X86 X86.Sym

@[expose] public section

/-- A byte of a range that does not wrap is in it. -/
theorem inRange_self {a : BitVec 64} {n i : Nat} (hn : NoWrap a n) (hi : i < n) :
    InRange a n (a + BitVec.ofNat 64 i) := by
  unfold NoWrap at hn
  range_omega

/-- A range mapped in `d` is mapped in `d'` if they agree on it. -/
theorem mapped_of_agree {d d' : DataMem} {a : BitVec 64} {n : Nat} (hm : Mapped d a n) (hn : NoWrap a n)
    (h : ∀ p, InRange a n p → d'.get? p = d.get? p) : Mapped d' a n := fun i hi => by
  rw [h _ (inRange_self hn hi)]
  exact hm i hi

/-- A word inside a range two memories agree on is the same in both. -/
theorem word_of_agree {d d' : DataMem} {a : BitVec 64} {n o : Nat} (hn : NoWrap a n) (ho : o + 8 ≤ n)
    (h : ∀ p, InRange a n p → d'.get? p = d.get? p) :
    word d' (a + BitVec.ofNat 64 o) = word d (a + BitVec.ofNat 64 o) :=
  word_congr fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h _ (inRange_self hn (by omega))

/-- Two nonempty ranges that share no byte are apart. -/
theorem apart_of_notIn {a b : BitVec 64} {n k : Nat} (hn0 : 0 < n) (hk0 : 0 < k)
    (h : ∀ p, InRange a n p → ¬ InRange b k p) : Apart a n b k := by
  unfold Apart
  refine Classical.byContradiction fun hc => ?_
  have hc1 : b.toNat < a.toNat + n := by omega
  have hc2 : a.toNat < b.toNat + k := by omega
  rcases Nat.le_total a.toNat b.toNat with hab | hab
  · refine h b ?_ ?_
    · unfold InRange
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hab)]
      omega
    · unfold InRange
      simp only [BitVec.sub_self, BitVec.toNat_zero]
      omega
  · refine h a ?_ ?_
    · unfold InRange
      simp only [BitVec.sub_self, BitVec.toNat_zero]
      omega
    · unfold InRange
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hab)]
      omega

/-- A task's stack does not wrap. -/
theorem stack_nw {m1 : MachineData} {S : Nat} (h : StackOk m1 S) : NoWrap (X86.End.stackWin S m1) (S + 8) := by
  obtain ⟨h1, h2, -⟩ := h
  unfold NoWrap X86.End.stackWin
  rw [toNat_below h1]
  omega

end

end X86.Pilot.DispatchKit
