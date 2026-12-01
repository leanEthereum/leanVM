module

public import X86.Pilot.T0Bridge

/-!
# Per-family facts for thread 0's dispatch bridge: shared helpers

`Reads F K` and `TaskEntry` per family (`T0Fam1`, ...), the same shape as `T0Bridge.reads_famB`. Here the words of
a range two memories agree on, and the empty range.
-/

namespace X86.Pilot.T0FamKit

open Std X86 X86.End X86.Pilot.DispatchKit X86.Pilot.T0Bridge

@[expose] public section

/-- A word at offset `o` of a range two memories agree on. -/
theorem wag {d d' : DataMem} {a : BitVec 64} {n o : Nat} (hn : n ≤ 2 ^ 64) (ho : o + 8 ≤ n)
    (h : ∀ p, InRange a n p → d'.get? p = d.get? p) :
    word d' (a + BitVec.ofNat 64 o) = word d (a + BitVec.ofNat 64 o) :=
  word_congr fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h _ (X86.Conc.inRange_ofNat' (by omega) hn)

/-- The word at the start of a range two memories agree on. -/
theorem wag0 {d d' : DataMem} {a : BitVec 64} {n : Nat} (hn : n ≤ 2 ^ 64) (ho : 8 ≤ n)
    (h : ∀ p, InRange a n p → d'.get? p = d.get? p) : word d' a = word d a := by
  have := wag (o := 0) hn ho h
  rwa [BitVec.add_zero] at this

theorem not_inRange_zero {a p : BitVec 64} : ¬ InRange a 0 p := by
  unfold InRange
  omega

/-- Registers do not see the memory. -/
theorem dataOf_upd (c : MachineData) (d d' : DataMem) :
    dataOf { c with dmem := d' } = dataOf { c with dmem := d } := rfl

theorem nOf_upd (c : MachineData) (d d' : DataMem) :
    nOf { c with dmem := d' } = nOf { c with dmem := d } := rfl

/-- An empty range's `k * (s - s)` bytes. -/
theorem no0 {a p : BitVec 64} {k s : Nat} : ¬ InRange a (k * (s - s)) p := by
  rw [Nat.sub_self, Nat.mul_zero]
  exact not_inRange_zero

end

end X86.Pilot.T0FamKit
