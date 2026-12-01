/-
  Rv64mcFaithful.ProofF.Alloc.Deallocate.WalkMem

  The pure half of `deallocate`'s walk (`Cursor::try_insert_after` over the holes, labels 45 to 68): the model's
  walk one hole on (`insertWalk_next`) and at the insertion point (`insertWalk_link`), the hole list's shape with the
  freed block inserted after the current hole (`ListOk.insert`), and the headers after the code links it in
  (`link_holes`).

  ## Main results

  * `insertWalk_next`, `insertWalk_link`, `ListOk.insert`, `link_holes`
-/

import Rv64mcFaithful.ProofF.Alloc.Deallocate.MergeMem

namespace Rv64mc.ProofF.Alloc.Deallocate

open Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Alloc.AllocateFirstFit

/-- The walk moves on past a hole `nx` that starts at or below the block. -/
theorem insertWalk_next {top : Nat} {nd c nx : Hole} {r : List Hole} (h : nx.addr ≤ nd.addr) :
    insertWalk top nd c (nx :: r) = (insertWalk top nd nx r).map (c :: ·) := by
  simp [insertWalk, show ¬ nd.addr < nx.addr by omega]

/-- **The insertion point**: the block after `c` and before the next hole, apart from both. -/
theorem insertWalk_link {top : Nat} {nd c : Hole} {r : List Hole} (hc : c.stop ≤ nd.addr)
    (hr : ∀ nx r', r = nx :: r' → nd.addr < nx.addr ∧ nd.stop ≤ nx.addr) :
    insertWalk top nd c r = some (mergeNext top 2 c (nd :: r)) := by
  cases r with
  | nil => simp [insertWalk, hc]
  | cons nx r' =>
    obtain ⟨h1, h2⟩ := hr nx r' rfl
    simp [insertWalk, h1, h2, hc]

theorem disj_symm {a b : Hole} (h : Disj a b) : Disj b a := h.symm

/-- **The freed block inserted after the current hole** keeps the shape: it lies in the heap and apart from every
hole. -/
theorem ListOk.insert {lo hi : Nat} {pre r : List Hole} {c nd : Hole} (hl : ListOk lo hi (pre ++ c :: r))
    (hnd : nd.addr % 8 = 0 ∧ 16 ≤ nd.size ∧ lo ≤ nd.addr ∧ nd.stop ≤ hi)
    (hdj : ∀ g ∈ pre ++ c :: r, Disj g nd) : ListOk lo hi (pre ++ c :: nd :: r) := by
  obtain ⟨h1, h2⟩ := hl
  refine ⟨fun g hg => ?_, ?_⟩
  · simp only [List.mem_append, List.mem_cons] at hg
    rcases hg with hg | rfl | rfl | hg
    · exact h1 g (by simp [hg])
    · exact h1 g (by simp)
    · exact hnd
    · exact h1 g (by simp [hg])
  · have e : pre ++ c :: nd :: r = (pre ++ [c]) ++ nd :: r := by simp
    rw [e, List.pairwise_middle disj_symm, List.pairwise_cons]
    refine ⟨fun g hg => (hdj g (by simpa using hg)).symm, by simpa using h2⟩

/-- **The headers after the link**: the current hole's `next` word the block's address, the block's `next` word
what the current hole's was, every other word kept. -/
theorem link_holes {mem mem' : Nat → Nat} {f e : Nat} {pre r : List Hole} {c nd : Hole}
    (hok : ∀ g ∈ pre ++ c :: nd :: r, 16 ≤ g.size) (hd : (pre ++ c :: nd :: r).Pairwise Disj)
    (hf : ∀ g ∈ pre ++ c :: nd :: r, ¬ g.Mem f) (hfB : f < 2 ^ 64)
    (hB : ∀ g ∈ pre ++ c :: nd :: r, g.stop ≤ 2 ^ 64) (hseg : Seg mem f pre e)
    (hcur : HolesAt mem 0 8 e (c :: r)) (hnd : mem nd.addr = nd.size)
    (hk : ∀ x, x < 2 ^ 64 → x ≠ c.addr + 8 → x ≠ nd.addr + 8 → mem' x = mem x)
    (h1 : mem' (c.addr + 8) = nd.addr) (h2 : mem' (nd.addr + 8) = mem (c.addr + 8)) :
    Seg mem' f pre e ∧ HolesAt mem' 0 8 e (c :: nd :: r) := by
  have hc := hok c (by simp)
  have hn := hok nd (by simp)
  have hcB := hB c (by simp)
  have hnB := hB nd (by simp)
  simp only [Hole.stop] at hcB hnB
  have hX : ∀ x, x < 2 ^ 64 → (∀ g ∈ c :: nd :: r, ¬ g.Mem x) → mem' x = mem x := fun x hb hx => by
    have a1 := hx c (by simp); have a2 := hx nd (by simp)
    simp only [Hole.Mem, Hole.stop] at a1 a2
    exact hk x hb (by omega) (by omega)
  obtain ⟨hs, he, heB⟩ := seg_keep_out (fun g hg => hok g (List.mem_append_left _ hg)) hd hf hfB hB hseg hX
  rw [List.pairwise_append, List.pairwise_cons, List.pairwise_cons] at hd
  have dcn := hd.2.1.1 nd (by simp)
  simp only [Disj, Hole.stop] at dcn
  have hdr : ∀ g ∈ r, ∀ x, g.Mem x → x ≠ c.addr + 8 ∧ x ≠ nd.addr + 8 := fun g hg x hm => by
    have d1 := hd.2.1.1 g (by simp [hg]); have d2 := hd.2.1.2.1 g hg
    simp only [Disj, Hole.Mem, Hole.stop] at d1 d2 hm
    omega
  refine ⟨hs, by rw [hX e heB he]; exact hcur.1, ?_, h1, ?_, ?_⟩
  · rw [Nat.add_zero, hk _ (by omega) (by omega) (by omega)]
    simpa using hcur.2.1
  · rw [Nat.add_zero, hk _ (by omega) (by omega) (by omega), hnd]
  · refine holesAt_frame' (fun g hg => hok g (by simp [hg])) hcur.2.2 h2 fun x ⟨g, hg, hm⟩ => ?_
    have hgB := hB g (by simp [hg])
    have hm' := hm
    simp only [Hole.Mem, Hole.stop] at hm' hgB
    exact hk x (by omega) (hdr g hg x hm).1 (hdr g hg x hm).2

end Rv64mc.ProofF.Alloc.Deallocate
