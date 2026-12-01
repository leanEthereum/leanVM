/-
  Rv64mcFaithful.ProofF.Heap.Used

  **The allocator's `used` is at most the heap's size**: the blocks in use are pairwise disjoint inside the heap
  (`Canon`), so their sizes sum to at most `top - bottom` (`GhostOk.used_le`). Below the image's heap end this gives
  the bound the inlined `used += size` stores need (`GhostOk.used_lt`). One copy, shared by every machine proof
  (pilot P0 had two: `BytecodeNew/Used.lean`'s over `Finset`, `RingSwitch/AllocStep.lean`'s over lists; this is the
  second, which needs no `Finset`).

  ## Main results

  * `sum_split`, `sum_size_le`, `sum_le_of_disj`
  * `GhostOk.used_le`, `GhostOk.used_lt`
-/

import Rv64mc.Heap.Frame

namespace Rv64mc.Heap

open Rv64mc.Heap.Llff

/-- A list's sizes, split by a predicate. -/
theorem sum_split (l : List Hole) (q : Hole → Bool) : (l.map Hole.size).sum =
    ((l.filter q).map Hole.size).sum + ((l.filter fun c => !q c).map Hole.size).sum := by
  induction l with
  | nil => simp
  | cons c t ih => by_cases h : q c <;> simp [h, ih] <;> omega

/-- **Blocks pairwise apart within `[lo, hi)` add up to at most `hi - lo`**, by induction on a length bound. -/
theorem sum_size_le : ∀ (n : Nat) (l : List Hole), l.length ≤ n → ∀ lo hi : Nat,
    (∀ b ∈ l, lo ≤ b.addr ∧ b.stop ≤ hi) → l.Pairwise Disj → (l.map Hole.size).sum ≤ hi - lo
  | _, [], _, _, _, _, _ => by simp
  | 0, _ :: _, hl, _, _, _, _ => by simp at hl
  | n + 1, b :: rest, hl, lo, hi, hin, hp => by
    obtain ⟨hd, hr⟩ := List.pairwise_cons.1 hp
    have hb := hin b (by simp)
    have hlA := List.length_filter_le (fun c : Hole => decide (c.stop ≤ b.addr)) rest
    have hlB := List.length_filter_le (fun c : Hole => !decide (c.stop ≤ b.addr)) rest
    simp only [List.length_cons] at hl
    have hA := sum_size_le n (rest.filter fun c => decide (c.stop ≤ b.addr)) (by omega) lo b.addr
      (fun c hc => by
        obtain ⟨hc, hcs⟩ := List.mem_filter.1 hc
        have := hin c (by simp [hc]); simp at hcs; exact ⟨this.1, hcs⟩)
      (hr.filter _)
    have hB := sum_size_le n (rest.filter fun c => !decide (c.stop ≤ b.addr)) (by omega) b.stop hi
      (fun c hc => by
        obtain ⟨hc, hcs⟩ := List.mem_filter.1 hc
        have := hin c (by simp [hc]); simp at hcs
        have hdc := hd c hc
        simp only [Disj] at hdc
        exact ⟨by omega, this.2⟩)
      (hr.filter _)
    simp only [List.map_cons, List.sum_cons]
    rw [sum_split rest fun c => decide (c.stop ≤ b.addr)]
    simp only [Hole.stop] at hb hA hB ⊢
    omega

/-- **Blocks pairwise disjoint inside `[lo, hi)`** have sizes summing to at most `hi - lo`. -/
theorem sum_le_of_disj {bs : List Hole} {lo hi : Nat} (h : bs.Pairwise Disj)
    (hin : ∀ b ∈ bs, lo ≤ b.addr ∧ b.stop ≤ hi) : (bs.map Hole.size).sum ≤ hi - lo :=
  sum_size_le _ bs le_rfl lo hi hin h

/-- **`used` is at most the heap's size.** -/
theorem GhostOk.used_le {ae : AllocEnv} {h : LHeap} {live : List Hole} (hg : GhostOk ae h live) :
    h.used ≤ ae.top - ae.bottom := by
  obtain ⟨hb, ht, hc, hu⟩ := hg
  rw [hu, ← hb, ← ht]
  exact sum_le_of_disj (List.pairwise_append.1 hc.disj).2.1 fun b hb' =>
    ⟨(hc.block b hb').2.2.2.1, (hc.block b hb').2.2.2.2⟩

/-- **`used` below `2^62`** in a heap ending below the input and heap window's end. -/
theorem GhostOk.used_lt {ae : AllocEnv} {h : LHeap} {live : List Hole} (hg : GhostOk ae h live)
    (ht : ae.top ≤ 0x78000000) : h.used < 2 ^ 62 := by
  have := GhostOk.used_le hg; omega

/-- info: 'Rv64mc.Heap.GhostOk.used_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms GhostOk.used_lt

end Rv64mc.Heap
