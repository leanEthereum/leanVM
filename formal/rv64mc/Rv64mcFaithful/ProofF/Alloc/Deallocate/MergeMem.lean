/-
  Rv64mcFaithful.ProofF.Alloc.Deallocate.MergeMem

  The pure half of `deallocate`'s merge loop (`Cursor::try_merge_next_n`, labels 69 to 99): the hole list's shape it
  keeps (`ListOk`), and the headers after a merge of the cursor with the next hole (`merge_holes`) or after the last
  hole grows to the heap's end (`grow_holes`), from stores inside the holes involved.

  ## Main definitions

  * `ListOk`

  ## Main results

  * `seg_keep_out`, `merge_holes`, `grow_holes`, `ListOk.merge`, `ListOk.move`, `checkMergeTop_eq`,
    `checkMergeTop_grow`
-/

import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFit.Seg

namespace Rv64mc.ProofF.Alloc.Deallocate

open Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Alloc.AllocateFirstFit

/-- The holes' shape the merge loop keeps: 8-aligned, at least a header, inside `[lo, hi)`, pairwise disjoint. -/
def ListOk (lo hi : Nat) (L : List Hole) : Prop :=
  (∀ g ∈ L, g.addr % 8 = 0 ∧ 16 ≤ g.size ∧ lo ≤ g.addr ∧ g.stop ≤ hi) ∧ L.Pairwise Disj

variable {mem mem' : Nat → Nat}

/-- **The headers before the cursor survive** stores apart from the holes `X` from the cursor on, and the cell
`e` lies in none of them. -/
theorem seg_keep_out {f e : Nat} {pre X : List Hole} (hok : ∀ g ∈ pre, 16 ≤ g.size)
    (hd : (pre ++ X).Pairwise Disj) (hf : ∀ g ∈ pre ++ X, ¬ g.Mem f) (hfB : f < 2 ^ 64)
    (hB : ∀ g ∈ pre ++ X, g.stop ≤ 2 ^ 64) (hseg : Seg mem f pre e)
    (hk : ∀ x, x < 2 ^ 64 → (∀ g ∈ X, ¬ g.Mem x) → mem' x = mem x) :
    Seg mem' f pre e ∧ (∀ g ∈ X, ¬ g.Mem e) ∧ e < 2 ^ 64 := by
  rw [List.pairwise_append] at hd
  have hout : ∀ x, (x = f ∨ ∃ g ∈ pre, g.Mem x) → (∀ g ∈ X, ¬ g.Mem x) ∧ x < 2 ^ 64 := by
    rintro x (rfl | ⟨g, hg, hm⟩)
    · exact ⟨fun g' hg' hm' => hf g' (List.mem_append_right _ hg') hm', hfB⟩
    · refine ⟨fun g' hg' hm' => (hd.2.2 g hg g' hg').not_mem hm hm', ?_⟩
      have := hB g (List.mem_append_left _ hg); simp only [Hole.Mem] at hm; omega
  have hx' : ∀ x, SegR f pre x → x = f ∨ ∃ g ∈ pre, g.Mem x := fun x hx =>
    (segR_spec hok hd.1 (fun g hg => hf g (List.mem_append_left _ hg)) hseg hx).2
  have hev : e = f ∨ ∃ g ∈ pre, g.Mem e := by
    rcases seg_last hseg with ⟨-, rfl⟩ | ⟨g', hg', rfl⟩
    · exact .inl rfl
    · have := hok g' hg'
      exact .inr ⟨g', hg', by simp only [Hole.Mem, Hole.stop]; omega⟩
  exact ⟨seg_frame hseg fun x hx => hk x (hout x (hx' x hx)).2 (hout x (hx' x hx)).1, (hout e hev).1,
    (hout e hev).2⟩

/-- **A merge's headers**: the cursor `h` and the next hole `nx` touch, the stores lie in `[h, nx.stop)`, the
cursor's `size` word is the sum and its `next` word the next hole's. -/
theorem merge_holes {f e : Nat} {pre r : List Hole} {h nx : Hole} (hok : ∀ g ∈ pre ++ h :: nx :: r, 16 ≤ g.size)
    (hd : (pre ++ h :: nx :: r).Pairwise Disj) (hf : ∀ g ∈ pre ++ h :: nx :: r, ¬ g.Mem f) (hfB : f < 2 ^ 64)
    (hB : ∀ g ∈ pre ++ h :: nx :: r, g.stop ≤ 2 ^ 64) (hseg : Seg mem f pre e)
    (hcur : HolesAt mem 0 8 e (h :: nx :: r)) (ht : h.stop = nx.addr)
    (hk : ∀ x, x < 2 ^ 64 → (x < h.addr ∨ nx.stop ≤ x) → mem' x = mem x) (hsz : mem' h.addr = h.size + nx.size)
    (hnx : mem' (h.addr + 8) = mem (nx.addr + 8)) :
    Seg mem' f pre e ∧ HolesAt mem' 0 8 e (⟨h.addr, h.size + nx.size⟩ :: r) := by
  have hX : ∀ x, x < 2 ^ 64 → (∀ g ∈ h :: nx :: r, ¬ g.Mem x) → mem' x = mem x := fun x hb hx => by
    have h1 := hx h (by simp); have h2 := hx nx (by simp)
    simp only [Hole.Mem, Hole.stop] at h1 h2 ht
    exact hk x hb (by simp only [Hole.stop]; omega)
  obtain ⟨hs, he, heB⟩ := seg_keep_out (fun g hg => hok g (List.mem_append_left _ hg)) hd hf hfB hB hseg hX
  rw [List.pairwise_append, List.pairwise_cons, List.pairwise_cons] at hd
  have hr : ∀ g ∈ r, ∀ x, g.Mem x → x < h.addr ∨ nx.stop ≤ x := fun g hg x hm => by
    have d1 := hd.2.1.1 g (by simp [hg]); have d2 := hd.2.1.2.1 g hg
    simp only [Disj, Hole.Mem, Hole.stop] at d1 d2 hm ht ⊢; omega
  refine ⟨hs, ?_, hsz, holesAt_frame' (fun g hg => hok g (by simp [hg])) hcur.2.2.2.2 hnx
    fun x ⟨g, hg, hm⟩ => hk x ?_ (hr g hg x hm)⟩
  · rw [hX e heB (fun g hg => he g hg)]
    exact hcur.1
  · have := hB g (by simp [hg]); simp only [Hole.Mem] at hm; omega

/-- **The last hole grown to the heap's end**: the store lies in `h`, its `size` word the new size. -/
theorem grow_holes {f e s : Nat} {pre : List Hole} {h : Hole} (hok : ∀ g ∈ pre ++ [h], 16 ≤ g.size)
    (hd : (pre ++ [h]).Pairwise Disj) (hf : ∀ g ∈ pre ++ [h], ¬ g.Mem f) (hfB : f < 2 ^ 64)
    (hB : ∀ g ∈ pre ++ [h], g.stop ≤ 2 ^ 64) (hseg : Seg mem f pre e) (hcur : HolesAt mem 0 8 e [h])
    (hk : ∀ x, x < 2 ^ 64 → x ≠ h.addr → mem' x = mem x) (hsz : mem' h.addr = s) :
    Seg mem' f pre e ∧ HolesAt mem' 0 8 e [⟨h.addr, s⟩] := by
  have hg := hok h (by simp)
  have hgB := hB h (by simp)
  have hX : ∀ x, x < 2 ^ 64 → (∀ g ∈ [h], ¬ g.Mem x) → mem' x = mem x := fun x hb hx => by
    have h1 := hx h (by simp)
    exact hk x hb fun he => h1 (he ▸ ⟨Nat.le_refl _, by simp only [Hole.stop]; omega⟩)
  obtain ⟨hs, he, heB⟩ := seg_keep_out (fun g hg => hok g (List.mem_append_left _ hg)) hd hf hfB hB hseg hX
  refine ⟨hs, by rw [hX e heB he]; exact hcur.1, hsz, ?_⟩
  show mem' (h.addr + 8) = 0
  simp only [Hole.stop] at hgB
  rw [hk _ (by omega) (by omega)]
  exact hcur.2.2

theorem checkMergeTop_eq {h : Hole} {top : Nat} (hn : ¬ (h.stop < top ∧ top < alignUp h.stop 8 + 16)) :
    checkMergeTop h top = h := by
  unfold checkMergeTop minSize
  split
  · exact absurd ‹_› hn
  · rfl

theorem checkMergeTop_grow {h : Hole} {top : Nat} (h1 : h.stop < top) (h2 : top < alignUp h.stop 8 + 16) :
    checkMergeTop h top = ⟨h.addr, h.size + (top - h.stop)⟩ := by
  unfold checkMergeTop minSize
  split
  · rfl
  · rename_i hn; exact absurd ⟨h1, h2⟩ hn

theorem ListOk.merge {lo hi : Nat} {pre r : List Hole} {h nx : Hole} (hl : ListOk lo hi (pre ++ h :: nx :: r))
    (ht : h.stop = nx.addr) : ListOk lo hi (pre ++ ⟨h.addr, h.size + nx.size⟩ :: r) := by
  obtain ⟨h1, h2⟩ := hl
  have hh := h1 h (by simp); have hn := h1 nx (by simp)
  simp only [Hole.stop] at hh hn ht
  rw [List.pairwise_append, List.pairwise_cons, List.pairwise_cons] at h2
  refine ⟨fun g hg => ?_, ?_⟩
  · rcases List.mem_append.1 hg with hg | hg
    · exact h1 g (List.mem_append_left _ hg)
    rcases List.mem_cons.1 hg with rfl | hg
    · simp only [Hole.stop]; omega
    · exact h1 g (by simp [hg])
  · rw [List.pairwise_append, List.pairwise_cons]
    refine ⟨h2.1, ⟨fun g hg => ?_, h2.2.1.2.2⟩, fun a ha b hb => ?_⟩
    · have d1 := h2.2.1.1 g (by simp [hg]); have d2 := h2.2.1.2.1 g hg
      have := h1 g (by simp [hg])
      simp only [Disj, Hole.stop] at d1 d2 this ⊢; omega
    · rcases List.mem_cons.1 hb with rfl | hb
      · have d1 := h2.2.2 a ha h (by simp); have d2 := h2.2.2 a ha nx (by simp)
        have := h1 a (List.mem_append_left _ ha)
        simp only [Disj, Hole.stop] at d1 d2 this ⊢; omega
      · exact h2.2.2 a ha b (by simp [hb])

theorem ListOk.move {lo hi : Nat} {pre r : List Hole} {h nx : Hole} (hl : ListOk lo hi (pre ++ h :: nx :: r)) :
    ListOk lo hi ((pre ++ [h]) ++ nx :: r) := by
  simpa using hl

end Rv64mc.ProofF.Alloc.Deallocate
