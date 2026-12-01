/-
  Rv64mcFaithful.ProofF.BytecodeNew.Used

  **The allocator's `used` is at most the heap's size**: the blocks in use are pairwise disjoint inside the heap
  (`Canon`), so their sizes sum to at most `top - bottom` (`GhostOk.used_le`). Below the image's heap end this gives
  the bounds the inlined `used += size` stores need (`GhostOk.used_lt`).

  ## Main results

  * `sum_le_of_disj`, `GhostOk.used_le`, `GhostOk.used_lt`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Defs

namespace Rv64mc.ProofF.BytecodeNew

open Rv64mc.Heap Rv64mc.Heap.Llff

/-- The bytes of the blocks of `bs`. -/
def blkSet : List Hole → Finset Nat
  | [] => ∅
  | b :: bs => Finset.Ico b.addr b.stop ∪ blkSet bs

theorem mem_blkSet {bs : List Hole} {x : Nat} : x ∈ blkSet bs ↔ ∃ b ∈ bs, b.Mem x := by
  induction bs with
  | nil => simp [blkSet]
  | cons b bs ih => simp [blkSet, ih, Hole.Mem]

/-- **Pairwise disjoint blocks**: their sizes sum to the number of their bytes. -/
theorem card_blkSet : ∀ {bs : List Hole}, bs.Pairwise Disj → (blkSet bs).card = (bs.map Hole.size).sum
  | [], _ => rfl
  | b :: bs, h => by
    obtain ⟨hb, hbs⟩ := List.pairwise_cons.1 h
    rw [blkSet, Finset.card_union_of_disjoint, card_blkSet hbs, Nat.card_Ico]
    · simp [Hole.stop]
    · rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨c, hc, hcx⟩ := mem_blkSet.1 hx'
      have := hb c hc
      simp only [Finset.mem_Ico, Hole.stop] at hx
      simp only [Disj, Hole.Mem, Hole.stop] at this hcx
      omega

/-- **Blocks pairwise disjoint inside `[lo, hi)`** have sizes summing to at most `hi - lo`. -/
theorem sum_le_of_disj {bs : List Hole} {lo hi : Nat} (h : bs.Pairwise Disj)
    (hin : ∀ b ∈ bs, lo ≤ b.addr ∧ b.stop ≤ hi) : (bs.map Hole.size).sum ≤ hi - lo := by
  rw [← card_blkSet h, ← Nat.card_Ico lo hi]
  refine Finset.card_le_card fun x hx => ?_
  obtain ⟨b, hb, hbx⟩ := mem_blkSet.1 hx
  have := hin b hb
  simp only [Hole.Mem] at hbx
  simp only [Finset.mem_Ico]
  omega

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

end Rv64mc.ProofF.BytecodeNew

/-- info: 'Rv64mc.ProofF.BytecodeNew.GhostOk.used_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.GhostOk.used_lt
