/-
  Rv64mc.Heap.SortLoop

  `group_by_word`'s eight `counting_sort` passes on the model of `linked_list_allocator` (`Rv64mc.Heap.Llff`), in the
  order `crates/verifier/src/bytecode.rs` makes the calls. One pass, with `x` the current copy of the pairs (`S`
  bytes):

  1. `counting_sort` allocates `starts`, `vec![0; 257]` of `usize`: 2056 bytes (`sortLoop`'s `stS`);
  2. it allocates `sorted = items.to_vec()`: `S` bytes;
  3. it returns, dropping `starts`;
  4. the caller's assignment `pairs = ...` drops the old copy `x`.

  **The bound** (`sortLoop_hi`): from any canonical state whose top is at most `τ`, for any number of passes and any
  `S ≥ 2056` the top never exceeds `τ + 3S + 2072`, and the final copy ends there. The input copy may have any size
  (the first pass's is the `Filter` collect's `16 * cap` buffer): it ends below `τ`. For `S < 2056` (fewer than 129
  pairs), `sortLoop_vtop` charges each pass `2056 + S`: at most `8 * 4104 = 32832` bytes for the eight passes.

  The proof rests on a window invariant: every pass gives back what it takes except that the copy moves, so every
  byte of `[τ, heap end)` outside the current copy stays free (`Window`). A free stretch of
  `s + 16` bytes at `b` brings an allocation of `s` down to
  `b` (`alloc_le_region`); three cases on the current copy's address then place `starts` and the next copy.

  The worst case measured from adversarial entry states is `τ + 2056 + 2S`; this module proves the weaker
  `τ + 2072 + 3S`, which needs no knowledge of which hole `starts` spoils. The `2S` form is open.

  ## Main definitions

  * `sortLoop`: `k` passes, with the highest top reached after any allocation

  ## Main results

  * `Canon.free_of_hi_le`: everything from the top to the heap's end is free
  * `Canon.alloc_free`: an allocation removes exactly its block from the free bytes
  * `Canon.alloc_le_region`: first fit lands no higher than a free stretch of the request plus `minSize`
  * `sortLoop_hi`: the bound above
  * `sortLoop_vtop`: the bound for any `S`, `τ + k (2056 + S)` after `k` passes
  * `sortLoop_some`: with `τ + 4S + 4200` bytes of heap no pass fails (the room is distinct from the bound)
-/

import Rv64mc.Heap.Bound
import Mathlib.Tactic.Linarith

namespace Rv64mc.Heap.Llff

/-- Every byte from the top to the heap's end is free. -/
theorem Canon.free_of_hi_le {l : HoleList} {live : List Hole} (hc : Canon l live) {z : Nat} (hz : l.hi ≤ z)
    (hzt : z < l.top) : Free l.holes z := by
  have hb : l.bottom ≤ z := by
    unfold HoleList.hi topOf at hz
    rcases holes_cases l.holes with he | ⟨init, last, he⟩
    · simp only [he, List.getLast?_nil] at hz; omega
    · simp only [he, List.getLast?_append, List.getLast?_singleton, Option.some_or] at hz
      have := hc.hole last (by rw [he]; simp)
      split at hz <;> simp only [Hole.stop] at * <;> omega
  obtain ⟨b, hb', hbz⟩ := hc.cover z hb hzt
  rcases List.mem_append.1 hb' with h | h
  · exact ⟨b, h, hbz⟩
  · have := hc.stop_le_hi h; simp only [Hole.Mem, Hole.stop] at *; omega

/-- **An allocation takes exactly its block out of the free bytes** (alignment dividing 8). -/
theorem Canon.alloc_free {l l' : HoleList} {live : List Hole} (hc : Canon l live) {size align p s : Nat}
    (hal : align ∣ 8) (ha : l.allocate size align = some (p, s, l')) (z : Nat) :
    Free l'.holes z ↔ Free l.holes z ∧ ¬ (p ≤ z ∧ z < p + s) := by
  unfold HoleList.allocate at ha
  obtain ⟨⟨p', hs'⟩, hf, he⟩ := Option.map_eq_some_iff.1 ha
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  obtain ⟨pre, h, post, hsplit, -, hsu, hp, hl'⟩ :=
    (firstFit_spec _ _ _ hal (alignSize_spec size).2
      (fun g hg => ⟨(hc.hole g hg).2.1, (hc.hole g hg).2.2.1⟩) _ _).1 hf
  have hs := hc.sorted; rw [hsplit] at hs
  have hpre : ∀ g ∈ pre, g.stop < h.addr := fun g hg => (List.pairwise_append.1 hs).2.2 g hg h (by simp)
  have hpost : ∀ g ∈ post, h.stop < g.addr := fun g hg => List.rel_of_pairwise_cons (List.pairwise_append.1 hs).2.1 hg
  have hsz : alignSize size ≤ h.size := by unfold suits at hsu; omega
  simp only [Free, hl', hsplit, List.mem_append, List.mem_cons]
  constructor
  · rintro ⟨g, hg, hgz⟩
    rcases hg with (hg | hg) | hg
    · have := hpre g hg; simp only [Hole.Mem, Hole.stop] at *
      exact ⟨⟨g, Or.inl hg, hgz.1, hgz.2⟩, by omega⟩
    · split at hg
      · simp at hg
      · simp only [List.mem_singleton] at hg; subst hg; simp only [Hole.Mem, Hole.stop] at *
        exact ⟨⟨h, Or.inr (Or.inl rfl), by omega, by omega⟩, by omega⟩
    · have := hpost g hg; simp only [Hole.Mem, Hole.stop] at *
      exact ⟨⟨g, Or.inr (Or.inr hg), hgz.1, hgz.2⟩, by omega⟩
  · rintro ⟨⟨g, hg, hgz⟩, hn⟩
    rcases hg with hg | hg | hg
    · exact ⟨g, Or.inl (Or.inl hg), hgz⟩
    · subst hg
      by_cases he : g.size = alignSize size
      · simp only [Hole.Mem, Hole.stop] at *; omega
      · refine ⟨⟨g.addr + alignSize size, g.size - alignSize size⟩, Or.inl (Or.inr ?_), ?_⟩
        · simp [he]
        · simp only [Hole.Mem, Hole.stop] at *; omega
    · exact ⟨g, Or.inr hg, hgz⟩

/-- **First fit lands no higher than a free stretch of the request plus `minSize`.** -/
theorem Canon.alloc_le_region {l l' : HoleList} {live : List Hole} (hc : Canon l live) {size align p s b : Nat}
    (hal : align ∣ 8) (ha : l.allocate size align = some (p, s, l'))
    (hfree : ∀ z, b ≤ z → z < b + s + minSize → Free l.holes z) : p ≤ b := by
  obtain ⟨g, hg, hga, hgs⟩ := hc.region_in_hole (a := b) (n := s + minSize) (by simp [minSize]) hfree
  have := hc.alloc_le_suits hal ha hg (Or.inr (by simp only [Hole.stop] at hgs; omega))
  omega

/-- `k` passes of `group_by_word`'s sort loop from `(l, x)`: allocate `starts` (`stS` bytes), allocate the copy
(`S` bytes), free `starts`, free the old copy. The result: the final list, the final copy, and the highest top reached
after any allocation. -/
def sortLoop (S stS align : Nat) : Nat → HoleList → Hole → Option (HoleList × Hole × Nat)
  | 0, l, x => some (l, x, l.hi)
  | k + 1, l, x => do
    let (q, t, l₁) ← l.allocate stS align
    let (p, s, l₂) ← l₁.allocate S align
    let l₃ ← l₂.deallocate q t
    let l₄ ← l₃.deallocate x.addr x.size
    let (l', x', m) ← sortLoop S stS align k l₄ ⟨p, s⟩
    pure (l', x', max (max l₁.hi l₂.hi) m)

/-- The window invariant: every byte of `[τ, heap end)` outside the current copy is free. -/
def Window (l : HoleList) (x : Hole) (τ : Nat) : Prop := ∀ z, τ ≤ z → z < l.top → ¬ x.Mem z → Free l.holes z

theorem hole_ne_of_disj {a b : Hole} (ha : 0 < a.size) (h : Disj a b) : a ≠ b := by
  rintro rfl; simp only [Disj, Hole.stop] at h; omega

/-- **One pass of the sort loop.** -/
theorem Canon.sort_pass {l l₁ l₂ l₃ l₄ : HoleList} {x : Hole} {E : List Hole} {S align τ q t p s : Nat}
    (hc : Canon l (x :: E)) (hal : align ∣ 8) (hS : alignSize S = S) (hS2 : 2056 ≤ S)
    (hx : x.size = S ∨ x.stop ≤ τ) (hE : ∀ e ∈ E, e.stop ≤ τ) (hbot : l.bottom ≤ τ)
    (hroom : τ + 3 * S + 4200 ≤ l.top)
    (hxB : x.stop ≤ τ + 3 * S + 2072) (hw : Window l x τ)
    (ha₁ : l.allocate 2056 align = some (q, t, l₁)) (ha₂ : l₁.allocate S align = some (p, s, l₂))
    (hd₃ : l₂.deallocate q t = some l₃) (hd₄ : l₃.deallocate x.addr x.size = some l₄) :
    s = S ∧ l₁.hi ≤ τ + 3 * S + 2072 ∧ l₂.hi ≤ τ + 3 * S + 2072 ∧ Canon l₄ (⟨p, s⟩ :: E) ∧
      p + s ≤ τ + 3 * S + 2072 ∧ l₄.bottom = l.bottom ∧ l₄.top = l.top ∧ Window l₄ ⟨p, s⟩ τ := by
  obtain ⟨ht, hb₁, ht₁, -⟩ := hc.alloc_spec hal ha₁
  have ht' : t = 2056 := by rw [ht]; decide
  subst ht'
  have hc₁ := allocate_canon l l₁ _ 2056 align q 2056 hc (pow_of_dvd_eight hal) ha₁
  obtain ⟨hs, hb₂, ht₂, -⟩ := hc₁.alloc_spec hal ha₂
  have hs' : S = s := by rw [hs, hS]
  subst hs'
  have hc₂ := allocate_canon l₁ l₂ _ S align p S hc₁ (pow_of_dvd_eight hal) (by rw [← hS] at ha₂ ⊢; exact ha₂)
  have hxk := hc.block x (by simp)
  have hxtop : x.stop ≤ l.top := hxk.2.2.2.2
  have hfree0 := fun z => hc.alloc_free hal ha₁ z
  have hfree1 := fun z => hc₁.alloc_free hal ha₂ z
  -- where `starts` and the copy land
  have hW : ∀ b n, τ ≤ b → b + n ≤ l.top → (x.stop ≤ b ∨ b + n ≤ x.addr) → ∀ z, b ≤ z → z < b + n →
      Free l.holes z := fun b n h1 h2 h3 z hz1 hz2 =>
    hw z (by omega) (by omega) (by simp only [Hole.Mem, Hole.stop] at *; omega)
  have hland : q + 2056 ≤ τ + 3 * S + 2072 ∧ p + S ≤ τ + 3 * S + 2072 := by
    by_cases hA : τ + S + 2072 ≤ x.addr
    · have hq := hc.alloc_le_region hal ha₁ (b := τ)
        (hW τ (2056 + minSize) le_rfl (by simp only [minSize]; omega) (Or.inr (by simp only [minSize]; omega)))
      have hp := hc₁.alloc_le_region hal ha₂ (b := τ + 2056) fun z h1 h2 => (hfree0 z).2
        ⟨hW (τ + 2056) (S + minSize) (by omega) (by simp only [minSize]; omega)
          (Or.inr (by simp only [minSize]; omega)) z h1 h2, by omega⟩
      exact ⟨by omega, by omega⟩
    · by_cases hB : τ + 2072 ≤ x.addr
      · have hq := hc.alloc_le_region hal ha₁ (b := τ)
          (hW τ (2056 + minSize) le_rfl (by simp only [minSize]; omega) (Or.inr (by simp only [minSize]; omega)))
        have hp := hc₁.alloc_le_region hal ha₂ (b := x.stop) fun z h1 h2 => (hfree0 z).2
          ⟨hW x.stop (S + minSize) (by simp only [Hole.stop]; omega)
            (by simp only [Hole.stop, minSize] at *; omega) (Or.inl le_rfl) z h1 h2,
            by simp only [Hole.stop] at *; omega⟩
        simp only [Hole.stop] at *
        exact ⟨by omega, by omega⟩
      · have hq := hc.alloc_le_region hal ha₁ (b := max x.stop τ)
          (hW _ (2056 + minSize) (le_max_right _ _) (by simp only [Hole.stop, minSize] at *; omega)
            (Or.inl (le_max_left _ _)))
        have hp := hc₁.alloc_le_region hal ha₂ (b := max x.stop τ + 2056) fun z h1 h2 => (hfree0 z).2
          ⟨hW _ (S + minSize) (by omega) (by simp only [Hole.stop, minSize] at *; omega)
            (Or.inl (by omega)) z h1 h2, by omega⟩
        simp only [Hole.stop] at *
        exact ⟨by omega, by omega⟩
  -- the tops
  have hhi : l.hi ≤ max τ x.stop := hc.hi_le (by omega) (by omega) fun b hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact le_max_right _ _
    · exact le_trans (hE b hb) (le_max_left _ _)
  have h₁ := (hc.alloc_hi hal ha₁).2
  have h₂ := (hc₁.alloc_hi hal ha₂).2
  -- the frees
  have hqm : (⟨q, 2056⟩ : Hole) ∈ (⟨p, S⟩ :: ⟨q, 2056⟩ :: x :: E : List Hole) := by simp
  obtain ⟨l₃', hd', hc₃, hb₃, ht₃⟩ := deallocate_canon l₂ _ _ hc₂ hqm
  rw [hd₃] at hd'; cases hd'
  have hfree2 := fun z => deallocate_free l₂ l₃ _ _ hc₂ hqm hd₃ z
  have hdisj := (List.pairwise_append.1 hc₂.disj).2.1
  have hpq : (⟨p, S⟩ : Hole) ≠ ⟨q, 2056⟩ :=
    hole_ne_of_disj (by simp; omega) ((List.pairwise_cons.1 hdisj).1 _ (by simp))
  rw [List.erase_cons_tail (by simpa using hpq), List.erase_cons_head] at hc₃
  have hxm : x ∈ (⟨p, S⟩ :: x :: E : List Hole) := by simp
  obtain ⟨l₄', hd'', hc₄, hb₄, ht₄⟩ := deallocate_canon l₃ _ _ hc₃ hxm
  rw [hd₄] at hd''; cases hd''
  have hfree3 := fun z => deallocate_free l₃ l₄ _ _ hc₃ hxm hd₄ z
  have hpx : (⟨p, S⟩ : Hole) ≠ x :=
    hole_ne_of_disj (by simp; omega) ((List.pairwise_cons.1 (List.pairwise_append.1 hc₃.disj).2.1).1 _ (by simp))
  rw [List.erase_cons_tail (by simpa using hpx), List.erase_cons_head] at hc₄
  have hmx : max τ x.stop ≤ τ + 3 * S + 2072 := max_le (by omega) hxB
  have hl₁ : l₁.hi ≤ τ + 3 * S + 2072 :=
    le_trans h₁ (max_le (le_trans hhi hmx) hland.1)
  refine ⟨rfl, hl₁, le_trans h₂ (max_le hl₁ hland.2), hc₄, hland.2, by rw [hb₄, hb₃, hb₂, hb₁],
    by rw [ht₄, ht₃, ht₂, ht₁], ?_⟩
  · intro z hz1 hz2 hzy
    rw [ht₄, ht₃, ht₂, ht₁] at hz2
    refine (hfree3 z).2 ?_
    by_cases hzx : x.Mem z
    · exact Or.inr hzx
    · left; refine (hfree2 z).2 ?_
      by_cases hzq : (⟨q, 2056⟩ : Hole).Mem z
      · exact Or.inr hzq
      · left; refine (hfree1 z).2 ⟨(hfree0 z).2 ⟨hw z hz1 hz2 hzx, ?_⟩, ?_⟩
        · simp only [Hole.Mem, Hole.stop] at hzq; omega
        · simp only [Hole.Mem, Hole.stop] at hzy; omega

/-- The sort loop's passes keep the window, the canonical form and the bound. -/
theorem sortLoop_inv {S align τ T : Nat} (hal : align ∣ 8) (hS : alignSize S = S) (hS2 : 2056 ≤ S)
    (hroom : τ + 3 * S + 4200 ≤ T) :
    ∀ (k : Nat) (l : HoleList) (x : Hole) (E : List Hole) (l' : HoleList) (x' : Hole) (m : Nat),
      Canon l (x :: E) → (x.size = S ∨ x.stop ≤ τ) → (∀ e ∈ E, e.stop ≤ τ) → l.bottom ≤ τ → l.top = T →
      x.stop ≤ τ + 3 * S + 2072 → Window l x τ → l.hi ≤ τ + 3 * S + 2072 →
      sortLoop S 2056 align k l x = some (l', x', m) →
      m ≤ τ + 3 * S + 2072 ∧ x'.stop ≤ τ + 3 * S + 2072 ∧ Canon l' (x' :: E) ∧ l'.top = T
  | 0, l, x, E, l', x', m, hc, _, _, _, hT, hxB, _, hhi, h => by
    simp only [sortLoop, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨hhi, hxB, hc, hT⟩
  | k + 1, l, x, E, l', x', m, hc, hx, hE, hbot, hT, hxB, hw, _, h => by
    simp only [sortLoop, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨q, t, l₁⟩, ha₁, ⟨p, s, l₂⟩, ha₂, l₃, hd₃, l₄, hd₄, ⟨l'', x'', m'⟩, hr, he⟩ := h
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨hsS, h₁, h₂, hc₄, hy, hb₄, ht₄, hw₄⟩ :=
      hc.sort_pass hal hS hS2 hx hE hbot (by rw [hT]; exact hroom) hxB hw ha₁ ha₂ hd₃ hd₄
    have hc₄' := hc₄
    obtain ⟨hm, hx', hc', hT'⟩ := sortLoop_inv hal hS hS2 hroom k l₄ ⟨p, s⟩ E l'' x'' m' hc₄ (Or.inl hsS) hE
      (by rw [hb₄]; exact hbot) (by rw [ht₄, hT]) hy hw₄
      (hc₄'.hi_le (by rw [hb₄]; omega) (by rw [ht₄]; omega) fun b hb => by
        rcases List.mem_cons.1 hb with rfl | hb
        · exact hy
        · have := hE b hb; omega) hr
    exact ⟨max_le (max_le h₁ h₂) hm, hx', hc', hT'⟩

/-- **The sort loop's bound**: `k` passes of `counting_sort` (`starts` of 2056 bytes, then the copy of `S` bytes,
`starts` freed, the old copy freed) from any canonical state whose top is at most `τ` keep the top at most
`τ + 3S + 2072` after every allocation, and the final copy ends there; the canonical form holds on return with the
final copy in place of the input. For `2056 ≤ S` (`m ≥ 129` pairs) and a heap with `τ + 3S + 4200` bytes of room. -/
theorem sortLoop_hi {S align τ k : Nat} (hal : align ∣ 8) (hS : alignSize S = S) (hS2 : 2056 ≤ S)
    {l l' : HoleList} {x x' : Hole} {E : List Hole} {m : Nat} (hc : Canon l (x :: E))
    (hτ : l.hi ≤ τ) (hroom : τ + 3 * S + 4200 ≤ l.top) (h : sortLoop S 2056 align k l x = some (l', x', m)) :
    m ≤ τ + 3 * S + 2072 ∧ x'.stop ≤ τ + 3 * S + 2072 ∧ Canon l' (x' :: E) ∧ l'.top = l.top := by
  have hxs := hc.stop_le_hi (List.mem_cons_self ..)
  have hxk := hc.block x (by simp)
  refine sortLoop_inv hal hS hS2 hroom k l x E l' x' m hc (Or.inr (by omega))
    (fun e he => le_trans (hc.stop_le_hi (List.mem_cons_of_mem _ he)) hτ)
    (by simp only [Hole.stop] at *; omega) rfl (by omega)
    (fun z h1 h2 _ => hc.free_of_hi_le (by omega) h2) (by omega) h

/-- **The sort loop does not fail given room**: with `τ + 4S + 4200` bytes of heap, every pass's two allocations
succeed (`Canon.alloc_ok`: before `starts` the top is at most `τ + 3S + 2072`, before the copy at most 2056 more)
and its two frees never panic (`deallocate_canon`). -/
theorem sortLoop_some {S align τ T : Nat} (hal : align ∣ 8) (hS : alignSize S = S) (hS2 : 2056 ≤ S)
    (hroom : τ + 4 * S + 4200 ≤ T) :
    ∀ (k : Nat) (l : HoleList) (x : Hole) (E : List Hole),
      Canon l (x :: E) → (x.size = S ∨ x.stop ≤ τ) → (∀ e ∈ E, e.stop ≤ τ) → l.bottom ≤ τ → l.top = T →
      x.stop ≤ τ + 3 * S + 2072 → Window l x τ → ∃ r, sortLoop S 2056 align k l x = some r
  | 0, l, x, _, _, _, _, _, _, _, _ => ⟨_, rfl⟩
  | k + 1, l, x, E, hc, hx, hE, hbot, hT, hxB, hw => by
    have hhi : l.hi ≤ max τ x.stop := hc.hi_le (by omega) (by omega) fun b hb => by
      rcases List.mem_cons.1 hb with rfl | hb
      · exact le_max_right _ _
      · exact le_trans (hE b hb) (le_max_left _ _)
    have h2056 : alignSize 2056 = 2056 := by decide
    obtain ⟨⟨q, t, l₁⟩, ha₁⟩ := hc.alloc_ok (size := 2056) hal (by
      rw [h2056]; simp only [minSize]; have := le_max_iff.1 (le_refl (max τ x.stop)); omega)
    obtain ⟨ht, -, -, -⟩ := hc.alloc_spec hal ha₁
    rw [h2056] at ht; subst ht
    have hc₁ := allocate_canon l l₁ _ 2056 align q 2056 hc (pow_of_dvd_eight hal) ha₁
    have h₁ := hc.alloc_hi hal ha₁
    obtain ⟨⟨p, s, l₂⟩, ha₂⟩ := hc₁.alloc_ok (size := S) hal (by
      rw [hS]; obtain ⟨-, -, ht₁, -⟩ := hc.alloc_spec hal ha₁; rw [ht₁]; simp only [minSize]; omega)
    obtain ⟨hs, -, -, -⟩ := hc₁.alloc_spec hal ha₂
    have hs' : S = s := by rw [hs, hS]
    subst hs'
    have hc₂ := allocate_canon l₁ l₂ _ S align p S hc₁ (pow_of_dvd_eight hal) (by rw [← hS] at ha₂ ⊢; exact ha₂)
    have hqm : (⟨q, 2056⟩ : Hole) ∈ (⟨p, S⟩ :: ⟨q, 2056⟩ :: x :: E : List Hole) := by simp
    obtain ⟨l₃, hd₃, hc₃, -, -⟩ := deallocate_canon l₂ _ _ hc₂ hqm
    change l₂.deallocate q 2056 = some l₃ at hd₃
    have hxq : x ≠ ⟨q, 2056⟩ := fun h => by
      have := (List.pairwise_cons.1 (List.pairwise_append.1 hc₁.disj).2.1).1 x (by simp)
      rw [h] at this; simp only [Disj, Hole.stop] at this; omega
    obtain ⟨l₄, hd₄, -, -, -⟩ := deallocate_canon l₃ _ x hc₃ (List.mem_erase_of_ne hxq |>.2 (by simp))
    obtain ⟨-, -, -, hc₄, hy, hb₄, ht₄, hw₄⟩ :=
      hc.sort_pass hal hS hS2 hx hE hbot (by omega) hxB hw ha₁ ha₂ hd₃ hd₄
    obtain ⟨r, hr⟩ := sortLoop_some hal hS hS2 hroom k l₄ ⟨p, S⟩ E hc₄ (Or.inl rfl) hE
      (by rw [hb₄]; exact hbot) (by rw [ht₄, hT]) hy hw₄
    exact ⟨(r.1, r.2.1, max (max l₁.hi l₂.hi) r.2.2), by
      simp only [sortLoop, ha₁, ha₂, hd₃, hd₄, hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def]⟩

/-- One pass of the sort loop, any `S`: the canonical form with the copy in place of the input, and the vtop rules. -/
theorem Canon.sort_step {l l₁ l₂ l₃ l₄ : HoleList} {x : Hole} {E : List Hole} {S align q t p s : Nat}
    (hc : Canon l (x :: E)) (hal : align ∣ 8) (hS : alignSize S = S)
    (ha₁ : l.allocate 2056 align = some (q, t, l₁)) (ha₂ : l₁.allocate S align = some (p, s, l₂))
    (hd₃ : l₂.deallocate q t = some l₃) (hd₄ : l₃.deallocate x.addr x.size = some l₄) :
    s = S ∧ Canon l₄ (⟨p, s⟩ :: E) ∧ l₁.hi ≤ l.hi + 2056 ∧ l₂.hi ≤ l.hi + 2056 + S ∧ p + S ≤ l.hi + 2056 + S ∧
      l₄.hi ≤ l.hi + 2056 + S := by
  obtain ⟨ht, -, -, -⟩ := hc.alloc_spec hal ha₁
  have ht' : t = 2056 := by rw [ht]; decide
  subst ht'
  have hc₁ := allocate_canon l l₁ _ 2056 align q 2056 hc (pow_of_dvd_eight hal) ha₁
  obtain ⟨hs, -, -, -⟩ := hc₁.alloc_spec hal ha₂
  have hs' : S = s := by rw [hs, hS]
  subst hs'
  have hc₂ := allocate_canon l₁ l₂ _ S align p S hc₁ (pow_of_dvd_eight hal) (by rw [← hS] at ha₂ ⊢; exact ha₂)
  have h₁ := hc.alloc_hi hal ha₁
  have h₂ := hc₁.alloc_hi hal ha₂
  have hqm : (⟨q, 2056⟩ : Hole) ∈ (⟨p, S⟩ :: ⟨q, 2056⟩ :: x :: E : List Hole) := by simp
  obtain ⟨l₃', hd', hc₃, -, -⟩ := deallocate_canon l₂ _ _ hc₂ hqm
  rw [hd₃] at hd'; cases hd'
  have h₃ := hc₂.dealloc_hi hqm hd₃
  have hS0 : 0 < S := by have := (alignSize_spec S).1; rw [hS] at this; simp only [minSize] at this; omega
  have hdisj := (List.pairwise_append.1 hc₂.disj).2.1
  have hpq : (⟨p, S⟩ : Hole) ≠ ⟨q, 2056⟩ :=
    hole_ne_of_disj (by simpa using hS0) ((List.pairwise_cons.1 hdisj).1 _ (by simp))
  rw [List.erase_cons_tail (by simpa using hpq), List.erase_cons_head] at hc₃
  have hxm : x ∈ (⟨p, S⟩ :: x :: E : List Hole) := by simp
  obtain ⟨l₄', hd'', hc₄, -, -⟩ := deallocate_canon l₃ _ _ hc₃ hxm
  rw [hd₄] at hd''; cases hd''
  have h₄ := hc₃.dealloc_hi hxm hd₄
  have hpx : (⟨p, S⟩ : Hole) ≠ x :=
    hole_ne_of_disj (by simpa using hS0) ((List.pairwise_cons.1 (List.pairwise_append.1 hc₃.disj).2.1).1 _ (by simp))
  rw [List.erase_cons_tail (by simpa using hpx), List.erase_cons_head] at hc₄
  refine ⟨rfl, hc₄, ?_, ?_, ?_, ?_⟩ <;> omega

/-- **The sort loop's bound for any `S`** (the blocks with fewer than 129 pairs, where `sortLoop_hi` does not apply):
`k` passes from a canonical state whose top is at most `τ` keep the top at most `τ + k (2056 + S)`, and the final
copy ends there. -/
theorem sortLoop_vtop {S align : Nat} (hal : align ∣ 8) (hS : alignSize S = S) :
    ∀ (k : Nat) (l : HoleList) (x : Hole) (E : List Hole) (l' : HoleList) (x' : Hole) (m τ : Nat),
      Canon l (x :: E) → l.hi ≤ τ → sortLoop S 2056 align k l x = some (l', x', m) →
      m ≤ τ + k * (2056 + S) ∧ x'.stop ≤ τ + k * (2056 + S) ∧ Canon l' (x' :: E)
  | 0, l, x, E, l', x', m, τ, hc, hτ, h => by
    simp only [sortLoop, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have := hc.stop_le_hi (List.mem_cons_self ..)
    exact ⟨by omega, by omega, hc⟩
  | k + 1, l, x, E, l', x', m, τ, hc, hτ, h => by
    simp only [sortLoop, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨q, t, l₁⟩, ha₁, ⟨p, s, l₂⟩, ha₂, l₃, hd₃, l₄, hd₄, ⟨l'', x'', m'⟩, hr, he⟩ := h
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨-, hc₄, h₁, h₂, -, h₄⟩ := hc.sort_step hal hS ha₁ ha₂ hd₃ hd₄
    obtain ⟨hm, hx', hc'⟩ := sortLoop_vtop hal hS k l₄ ⟨p, s⟩ E l'' x'' m' (τ + (2056 + S)) hc₄ (by omega) hr
    refine ⟨max_le (max_le (by nlinarith) (by nlinarith)) (by nlinarith), by nlinarith, hc'⟩

/-! ## Axioms -/

/-- info: 'Rv64mc.Heap.Llff.Canon.alloc_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Canon.alloc_free

/-- info: 'Rv64mc.Heap.Llff.Canon.alloc_le_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Canon.alloc_le_region

/-- info: 'Rv64mc.Heap.Llff.sortLoop_hi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sortLoop_hi

/-- info: 'Rv64mc.Heap.Llff.sortLoop_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sortLoop_some

/-- info: 'Rv64mc.Heap.Llff.sortLoop_vtop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sortLoop_vtop

end Rv64mc.Heap.Llff
