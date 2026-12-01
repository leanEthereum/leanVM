/-
  Rv64mc.Heap.Bound

  Heap bounds for `linked_list_allocator`'s first fit (`Rv64mc.Heap.Llff`) in the canonical form (`Canon`), for
  requests of alignment at most 8. The quantity bounded is `HoleList.hi`, the end of the highest block in use.

  ## Main results

  * `Canon.hi_le`, `Canon.stop_le_hi`: the top is the least bound of the blocks in use
  * `Canon.alloc_hi`, `Canon.dealloc_hi`: an allocation of `s` raises the top by at most `s`; a free never raises it
    (the "vtop" rules, sound from any canonical state)
  * `Canon.alloc_le_suits`: first fit lands no higher than any hole that suits the request
  * `Canon.region_in_hole`, `Canon.freed_suits`: a freed block's hole suits a request of its size
  * `Canon.alloc_ok`: an allocation cannot fail while the top plus the request plus `minSize` fits the heap
  * `copyLoop_hi`: the copy loop (allocate a copy, free the old block, repeated) never takes the top more than one
    copy above its entry top, from any canonical state, the input block of any size that suits the copy's
-/

import Rv64mc.Heap.Canon
import Mathlib.Tactic.IntervalCases

namespace Rv64mc.Heap.Llff

/-! ## The top -/

/-- The end of the highest block in use (`topOf`). -/
def HoleList.hi (l : HoleList) : Nat := topOf l.holes l.top

theorem hole_pos {l : HoleList} {live : List Hole} (hc : Canon l live) {h : Hole} (hh : h ∈ l.holes) :
    minSize ≤ h.size := (hc.hole h hh).1

/-- The holes of a canonical list as `init ++ [last]`. -/
theorem holes_cases (hs : List Hole) : hs = [] ∨ ∃ init last, hs = init ++ [last] := by
  rcases List.eq_nil_or_concat hs with h | ⟨L, b, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨L, b, by simpa using h⟩

theorem Canon.addr_le_hi {l : HoleList} {live : List Hole} (hc : Canon l live) {h : Hole} (hh : h ∈ l.holes) :
    h.addr ≤ l.hi := by
  unfold HoleList.hi topOf
  rcases holes_cases l.holes with he | ⟨init, last, he⟩
  · simp [he] at hh
  · have hs := hc.sorted; rw [he] at hs hh
    simp only [he, List.getLast?_append, List.getLast?_singleton, Option.some_or]
    have hlast := hc.hole last (by rw [he]; simp)
    rcases List.mem_append.1 hh with hi | hi
    · have := (List.pairwise_append.1 hs).2.2 h hi last (by simp)
      split <;> simp only [Hole.stop] at * <;> omega
    · simp at hi; subst hi; split <;> simp only [Hole.stop] at * <;> omega

theorem Canon.hi_le_top {l : HoleList} {live : List Hole} (hc : Canon l live) : l.hi ≤ l.top := by
  unfold HoleList.hi topOf
  rcases holes_cases l.holes with he | ⟨init, last, he⟩
  · simp [he]
  · simp only [he, List.getLast?_append, List.getLast?_singleton, Option.some_or]
    have := hc.hole last (by rw [he]; simp)
    split <;> simp only [Hole.stop] at * <;> omega

theorem Canon.stop_le_hi {l : HoleList} {live : List Hole} (hc : Canon l live) {b : Hole} (hb : b ∈ live) :
    b.stop ≤ l.hi := by
  have hbk := hc.block b hb
  unfold HoleList.hi topOf
  rcases holes_cases l.holes with he | ⟨init, last, he⟩
  · simp only [he, List.getLast?_nil]; exact hbk.2.2.2.2
  · simp only [he, List.getLast?_append, List.getLast?_singleton, Option.some_or]
    split
    · have hd := hc.disj; rw [he] at hd
      have := (List.pairwise_append.1 hd).2.2 last (by simp) b hb
      simp only [Disj, Hole.stop, minSize] at *; omega
    · exact hbk.2.2.2.2

/-- **The top is the least bound of the blocks in use.** -/
theorem Canon.hi_le {l : HoleList} {live : List Hole} (hc : Canon l live) {t : Nat} (hbt : l.bottom ≤ t)
    (htt : t ≤ l.top) (h : ∀ b ∈ live, b.stop ≤ t) : l.hi ≤ t := by
  rcases Nat.lt_or_ge t l.hi with hlt | hge
  swap; · exact hge
  obtain ⟨g, hg, hgt⟩ := hc.cover t hbt (by have := hc.hi_le_top; omega)
  rcases List.mem_append.1 hg with hg | hg
  · -- `t` lies in hole `g`; the byte at `g.stop` is in use and ends above `t`
    have hgk := hc.hole g hg
    by_cases hgs : g.stop < l.top
    · obtain ⟨c, hc', hct⟩ := hc.cover g.stop (by simp only [Hole.Mem, Hole.stop] at *; omega) hgs
      rcases List.mem_append.1 hc' with hc' | hc'
      · rcases List.mem_iff_append.1 hg with ⟨A, B, hAB⟩
        have hs := hc.sorted; rw [hAB] at hs hc'
        rcases List.mem_append.1 hc' with hcA | hcB
        · have := (List.pairwise_append.1 hs).2.2 c hcA g (by simp)
          simp only [Hole.Mem, Hole.stop] at *; omega
        · rcases List.mem_cons.1 hcB with rfl | hcB
          · simp only [Hole.Mem, Hole.stop] at *; omega
          · have := List.rel_of_pairwise_cons (List.pairwise_append.1 hs).2.1 hcB
            simp only [Hole.Mem, Hole.stop] at *; omega
      · have := h c hc'; simp only [Hole.Mem, Hole.stop] at *; omega
    · -- `g` reaches the end: it is the last hole and the top is its address
      have hgl : l.holes.getLast? = some g := by
        rcases holes_cases l.holes with he | ⟨init, last, he⟩
        · simp [he] at hg
        · have hs := hc.sorted; rw [he] at hs hg ⊢
          simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or]
          rcases List.mem_append.1 hg with hgi | hgi
          · have := (List.pairwise_append.1 hs).2.2 g hgi last (by simp)
            have := hc.hole last (by rw [he]; simp)
            simp only [Hole.stop] at *; omega
          · simp at hgi; rw [hgi]
      have : l.hi = g.addr := by
        have hst : g.stop = l.top := by simp only [Hole.stop] at hgk hgs ⊢; omega
        unfold HoleList.hi topOf; rw [hgl]; simp [hst]
      simp only [Hole.Mem] at hgt; omega
  · have := h g hg; simp only [Hole.Mem, Hole.stop] at *; omega

/-! ## Allocation -/

theorem pow_of_dvd_eight {a : Nat} (h : a ∣ 8) : ∃ k, a = 2 ^ k := by
  have := Nat.le_of_dvd (by decide) h
  interval_cases a <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ |
    (exfalso; revert h; decide)

/-- For alignment dividing 8, a successful allocation is the front of the first suitable hole. -/
theorem Canon.alloc_spec {l l' : HoleList} {live : List Hole} (hc : Canon l live) {size align p s : Nat}
    (hal : align ∣ 8) (ha : l.allocate size align = some (p, s, l')) :
    s = alignSize size ∧ l'.bottom = l.bottom ∧ l'.top = l.top ∧
      ∃ h ∈ l.holes, p = h.addr ∧ suits h.size s ∧ ∀ g ∈ l.holes, suits g.size s → h.addr ≤ g.addr := by
  unfold HoleList.allocate at ha
  obtain ⟨⟨p', hs'⟩, hf, he⟩ := Option.map_eq_some_iff.1 ha
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  have h8 := (alignSize_spec size).2
  have hm := (alignSize_spec size).1
  obtain ⟨pre, h, post, hsplit, hpre, hsu, hp, -⟩ :=
    (firstFit_spec _ _ _ hal h8 (fun g hg => ⟨(hc.hole g hg).2.1, (hc.hole g hg).2.2.1⟩) _ _).1 hf
  refine ⟨rfl, rfl, rfl, h, by rw [hsplit]; simp, hp, hsu, fun g hg hgs => ?_⟩
  rw [hsplit] at hg
  have hs := hc.sorted; rw [hsplit] at hs
  rcases List.mem_append.1 hg with hg | hg
  · exact absurd hgs (hpre g hg)
  · rcases List.mem_cons.1 hg with rfl | hg
    · exact le_refl _
    · have := List.rel_of_pairwise_cons (List.pairwise_append.1 hs).2.1 hg
      simp only [Hole.stop] at this; omega

/-- **First fit lands no higher than any suitable hole.** -/
theorem Canon.alloc_le_suits {l l' : HoleList} {live : List Hole} (hc : Canon l live) {size align p s : Nat}
    (hal : align ∣ 8) (ha : l.allocate size align = some (p, s, l')) {g : Hole} (hg : g ∈ l.holes)
    (hgs : suits g.size s) : p ≤ g.addr := by
  obtain ⟨-, -, -, h, -, rfl, -, hmin⟩ := hc.alloc_spec hal ha
  exact hmin g hg hgs

/-- **An allocation raises the top by at most its size**, and lands at or below the top. -/
theorem Canon.alloc_hi {l l' : HoleList} {live : List Hole} (hc : Canon l live) {size align p s : Nat}
    (hal : align ∣ 8) (ha : l.allocate size align = some (p, s, l')) :
    p ≤ l.hi ∧ l'.hi ≤ max l.hi (p + s) := by
  obtain ⟨-, hb, ht, h, hh, rfl, hsu, -⟩ := hc.alloc_spec hal ha
  have hc' := allocate_canon l l' live size align h.addr s hc
    (pow_of_dvd_eight hal) ha
  have hpa := hc.addr_le_hi hh
  have hk := hc.hole h hh
  refine ⟨hpa, hc'.hi_le (by rw [hb]; omega) ?_ fun b hb' => ?_⟩
  · have := hc.hi_le_top; rw [ht]; simp only [suits, Hole.stop, minSize] at *; omega
  · rcases List.mem_cons.1 hb' with rfl | hb'
    · simp only [Hole.stop]; omega
    · have := hc.stop_le_hi hb'; omega

/-- **Freeing never raises the top.** -/
theorem Canon.dealloc_hi {l l' : HoleList} {live : List Hole} (hc : Canon l live) {b : Hole} (hb : b ∈ live)
    (hd : l.deallocate b.addr b.size = some l') : l'.hi ≤ l.hi := by
  obtain ⟨l'', hd', hc', hbot, htop⟩ := deallocate_canon l live b hc hb
  rw [hd] at hd'; cases hd'
  have := hc.stop_le_hi hb; have := (hc.block b hb)
  refine hc'.hi_le ?_ (by rw [htop]; exact hc.hi_le_top) fun c hcm => hc.stop_le_hi (List.mem_of_mem_erase hcm)
  rw [hbot]; simp only [Hole.stop] at *; omega

/-- A free region of a canonical list lies in one hole. -/
theorem Canon.region_in_hole {l : HoleList} {live : List Hole} (hc : Canon l live) {a n : Nat} (hn : 0 < n)
    (hfree : ∀ x, a ≤ x → x < a + n → Free l.holes x) : ∃ g ∈ l.holes, g.addr ≤ a ∧ a + n ≤ g.stop := by
  obtain ⟨g, hg, hga⟩ := hfree a le_rfl (by omega)
  refine ⟨g, hg, hga.1, ?_⟩
  rcases Nat.lt_or_ge (a + n) g.stop with hlt' | hge
  · exact Nat.le_of_lt hlt'
  by_cases heq : a + n = g.stop
  · exact Nat.le_of_eq heq
  have hlt : g.stop < a + n := by omega
  obtain ⟨c, hc', hcx⟩ := hfree g.stop (by simp only [Hole.Mem] at hga; omega) hlt
  rcases List.mem_iff_append.1 hg with ⟨A, B, hAB⟩
  have hs := hc.sorted; rw [hAB] at hs hc'
  rcases List.mem_append.1 hc' with hcA | hcB
  · have := (List.pairwise_append.1 hs).2.2 c hcA g (by simp)
    simp only [Hole.Mem, Hole.stop] at *; omega
  · rcases List.mem_cons.1 hcB with rfl | hcB
    · simp only [Hole.Mem, Hole.stop] at *; omega
    · have := List.rel_of_pairwise_cons (List.pairwise_append.1 hs).2.1 hcB
      simp only [Hole.Mem, Hole.stop] at *; omega

/-- Two holes of a canonical list sharing a byte are equal. -/
theorem Canon.hole_eq {l : HoleList} {live : List Hole} (hc : Canon l live) {g g' : Hole} (hg : g ∈ l.holes)
    (hg' : g' ∈ l.holes) {x : Nat} (hx : g.Mem x) (hx' : g'.Mem x) : g = g' := by
  by_contra hne
  rcases List.mem_iff_append.1 hg with ⟨A, B, hAB⟩
  have hs := hc.sorted; rw [hAB] at hs hg'
  rcases List.mem_append.1 hg' with hA | hB
  · have := (List.pairwise_append.1 hs).2.2 g' hA g (by simp)
    simp only [Hole.Mem, Hole.stop] at *; omega
  · rcases List.mem_cons.1 hB with rfl | hB
    · exact hne rfl
    · have := List.rel_of_pairwise_cons (List.pairwise_append.1 hs).2.1 hB
      simp only [Hole.Mem, Hole.stop] at *; omega

/-- **A freed block's hole suits its size**: the block, alone or merged with whole holes of at least `minSize`. -/
theorem Canon.freed_suits {l l' : HoleList} {live : List Hole} (hc : Canon l live) {b : Hole} (hb : b ∈ live)
    (hd : l.deallocate b.addr b.size = some l') :
    ∃ g ∈ l'.holes, g.addr ≤ b.addr ∧ b.stop ≤ g.stop ∧ suits g.size b.size := by
  obtain ⟨l'', hd', hc', -, -⟩ := deallocate_canon l live b hc hb
  rw [hd] at hd'; cases hd'
  have hbk := hc.block b hb
  have hfree := deallocate_free l l' live b hc hb hd
  obtain ⟨g, hg, hga, hgs⟩ := hc'.region_in_hole (a := b.addr) (n := b.size) (by simp only [minSize] at hbk; omega)
    fun x h1 h2 => (hfree x).2 (Or.inr ⟨h1, h2⟩)
  refine ⟨g, hg, hga, hgs, ?_⟩
  by_cases hsz : g.size = b.size
  · exact Or.inl hsz
  · right
    -- a byte of `g` outside `b` was free before; its hole lies inside `g`, beside `b`
    obtain ⟨z, hzg, hzb⟩ : ∃ z, g.Mem z ∧ ¬ b.Mem z := by
      by_cases hlo : g.addr < b.addr
      · exact ⟨g.addr, ⟨le_rfl, by simp only [Hole.stop] at *; omega⟩, fun h => by
          simp only [Hole.Mem] at h; omega⟩
      · exact ⟨b.stop, ⟨by simp only [Hole.stop] at *; omega, by simp only [Hole.stop] at *; omega⟩,
          fun h => by simp only [Hole.Mem] at h; omega⟩
    obtain ⟨k, hk, hkz⟩ := ((hfree z).1 ⟨g, hg, hzg⟩).resolve_right hzb
    obtain ⟨g', hg', hg'a, hg's⟩ := hc'.region_in_hole (a := k.addr) (n := k.size)
      (by have := hc.hole k hk; simp only [minSize] at this; omega)
      fun x h1 h2 => (hfree x).2 (Or.inl ⟨k, hk, h1, h2⟩)
    have hgg : g' = g := hc'.hole_eq hg' hg (x := z)
      ⟨by simp only [Hole.Mem] at hkz; omega, by simp only [Hole.Mem, Hole.stop] at *; omega⟩ hzg
    subst hgg
    have hkb := (List.pairwise_append.1 hc.disj).2.2 k hk b hb
    have := hc.hole k hk
    simp only [Disj, Hole.stop, minSize] at *; omega


/-- **No failure below the heap's end**: the top hole suits any request that fits above the top with a header. -/
theorem Canon.alloc_ok {l : HoleList} {live : List Hole} (hc : Canon l live) {size align : Nat} (hal : align ∣ 8)
    (h : l.hi + alignSize size + minSize ≤ l.top) : ∃ r, l.allocate size align = some r := by
  refine allocate_of_suits l live size align hc hal ?_
  unfold HoleList.hi topOf at h
  rcases holes_cases l.holes with he | ⟨init, last, he⟩
  · simp only [he, List.getLast?_nil] at h; simp only [minSize] at h; omega
  · simp only [he, List.getLast?_append, List.getLast?_singleton, Option.some_or] at h
    by_cases hl : last.stop = l.top
    · simp only [hl, ↓reduceIte] at h
      refine ⟨last, by rw [he]; simp, Or.inr ?_⟩
      simp only [Hole.stop] at hl; omega
    · simp only [hl, ↓reduceIte] at h; simp only [minSize] at h; omega

/-! ## The copy loop -/

/-- `k` passes of the copy loop from `(l, x)`: allocate a copy of `S` bytes at alignment `align`, then free the old
block. The result: the final list, the final block, and the highest top reached after any allocation. -/
def copyLoop (S align : Nat) : Nat → HoleList → Hole → Option (HoleList × Hole × Nat)
  | 0, l, x => some (l, x, l.hi)
  | k + 1, l, x => do
    let (p, s, l₁) ← l.allocate S align
    let l₂ ← l₁.deallocate x.addr x.size
    let (l', x', m) ← copyLoop S align k l₂ ⟨p, s⟩
    pure (l', x', max l₁.hi m)

/-- One pass of the copy loop from a state with a hole suiting `S` that starts at most `S` below `U`. -/
theorem Canon.copy_pass {l l₁ l₂ : HoleList} {x : Hole} {E : List Hole} {S align p s U : Nat}
    (hc : Canon (l) (x :: E)) (hal : align ∣ 8) (hS : alignSize S = S) (hx : x.size = S)
    (hU : l.hi ≤ U) (hxU : x.stop ≤ U) (hg : ∃ g ∈ l.holes, suits g.size S ∧ g.addr + S ≤ U)
    (ha : l.allocate S align = some (p, s, l₁)) (hd : l₁.deallocate x.addr x.size = some l₂) :
    s = S ∧ l₁.hi ≤ U ∧ l₂.hi ≤ U ∧ Canon l₂ (⟨p, s⟩ :: E) ∧ (⟨p, s⟩ : Hole).stop ≤ U ∧
      ∃ g ∈ l₂.holes, suits g.size S ∧ g.addr + S ≤ U := by
  obtain ⟨rfl, -, -, -⟩ := hc.alloc_spec hal ha
  rw [hS] at ha ⊢
  obtain ⟨g, hgm, hgs, hgU⟩ := hg
  have hpg := hc.alloc_le_suits hal ha hgm hgs
  have hc₁ := allocate_canon l l₁ (x :: E) S align p S hc (pow_of_dvd_eight hal) ha
  have hxm : x ∈ (⟨p, S⟩ :: x :: E : List Hole) := by simp
  have hd₁ := hc₁.dealloc_hi hxm hd
  have hal₁ := hc.alloc_hi hal ha
  obtain ⟨l₂', hd', hc₂, -, -⟩ := deallocate_canon l₁ _ x hc₁ hxm
  rw [hd] at hd'; cases hd'
  have hne : (⟨p, S⟩ : Hole) ≠ x := by
    intro h
    have := (List.pairwise_cons.1 (List.pairwise_append.1 hc₁.disj).2.1).1 x (by simp)
    rw [h] at this; simp only [Disj, Hole.stop] at this; have := (hc.block x (by simp)).1
    simp only [minSize] at *; omega
  have herase : (⟨p, S⟩ :: x :: E : List Hole).erase x = ⟨p, S⟩ :: E := by
    rw [List.erase_cons_tail (by simpa using hne), List.erase_cons_head]
  rw [herase] at hc₂
  obtain ⟨g', hg'm, hg'a, -, hg's⟩ := hc₁.freed_suits hxm hd
  refine ⟨rfl, ?_, ?_, hc₂, ?_, g', hg'm, by rw [← hx]; exact hg's, ?_⟩
  · simp only [Hole.stop] at *; omega
  · simp only [Hole.stop] at *; omega
  · simp only [Hole.stop] at *; omega
  · simp only [Hole.stop] at *; omega

/-- A hole that suits a block that suits `s` suits `s`. -/
theorem suits_trans {a b c : Nat} (h₁ : suits a b) (h₂ : suits b c) : suits a c := by
  unfold suits minSize at *; omega

/-- The copy loop's later passes keep the top at most `U`. -/
theorem copyLoop_inv {S align : Nat} (hal : align ∣ 8) (hS : alignSize S = S) (U : Nat) :
    ∀ (k : Nat) (l : HoleList) (x : Hole) (E : List Hole) (l' : HoleList) (x' : Hole) (m : Nat),
      Canon l (x :: E) → x.size = S → l.hi ≤ U → x.stop ≤ U →
      (∃ g ∈ l.holes, suits g.size S ∧ g.addr + S ≤ U) → copyLoop S align k l x = some (l', x', m) →
      m ≤ U ∧ x'.stop ≤ U ∧ Canon l' (x' :: E)
  | 0, l, x, E, l', x', m, hc, _, hU, hxU, _, h => by
    simp only [copyLoop, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨hU, hxU, hc⟩
  | k + 1, l, x, E, l', x', m, hc, hx, hU, hxU, hg, h => by
    simp only [copyLoop, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨p, s, l₁⟩, ha, l₂, hd, ⟨l'', x'', m'⟩, hr, he⟩ := h
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨rfl, h₁, h₂, hc₂, hy, hg₂⟩ := hc.copy_pass hal hS hx hU hxU hg ha hd
    obtain ⟨hm, hx', hc'⟩ := copyLoop_inv hal hS U k l₂ ⟨p, _⟩ E l'' x'' m' hc₂ rfl h₂ hy hg₂ hr
    exact ⟨max_le h₁ hm, hx', hc'⟩

/-- **The copy loop** (`counting_sort`'s copies without its `starts` buffer: allocate a copy, free the old one,
repeated): from any canonical state whose top is at most `τ`, the top never exceeds `τ + S`, and the final copy ends
there too. The input block may be larger (the first pass's is a `Vec`'s capacity buffer), so long as its size
suits `S`. The copies alternate between two slots; no hole below the entry top need be known. -/
theorem copyLoop_hi {S align : Nat} (hal : align ∣ 8) (hS : alignSize S = S) {k : Nat} {l l' : HoleList}
    {x x' : Hole} {E : List Hole} {m τ : Nat} (hc : Canon l (x :: E)) (hx : suits x.size S) (hτ : l.hi ≤ τ)
    (h : copyLoop S align k l x = some (l', x', m)) : m ≤ τ + S ∧ x'.stop ≤ τ + S ∧ Canon l' (x' :: E) := by
  have hxs := hc.stop_le_hi (List.mem_cons_self ..)
  cases k with
  | zero =>
    simp only [copyLoop, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨by omega, by omega, hc⟩
  | succ k =>
    simp only [copyLoop, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨p, s, l₁⟩, ha, l₂, hd, ⟨l'', x'', m'⟩, hr, he⟩ := h
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨rfl, -, -, -⟩ := hc.alloc_spec hal ha
    simp only [hS] at ha hd hr
    have hal₁ := hc.alloc_hi hal ha
    have hc₁ := allocate_canon l l₁ (x :: E) S align p S hc (pow_of_dvd_eight hal) ha
    have hxm : x ∈ (⟨p, S⟩ :: x :: E : List Hole) := by simp
    obtain ⟨l₂', hd', hc₂, -, -⟩ := deallocate_canon l₁ _ x hc₁ hxm
    rw [hd] at hd'; cases hd'
    have hne : (⟨p, S⟩ : Hole) ≠ x := by
      intro he
      have := (List.pairwise_cons.1 (List.pairwise_append.1 hc₁.disj).2.1).1 x (by simp)
      rw [he] at this; simp only [Disj, Hole.stop] at this; have := (hc.block x (by simp)).1
      simp only [minSize] at *; omega
    rw [List.erase_cons_tail (by simpa using hne), List.erase_cons_head] at hc₂
    obtain ⟨g', hg'm, hg'a, -, hg's⟩ := hc₁.freed_suits hxm hd
    have h₂ := hc₁.dealloc_hi hxm hd
    have hU : l₁.hi ≤ τ + S := by omega
    obtain ⟨hm, hx', hc'⟩ := copyLoop_inv hal hS (τ + S) k l₂ ⟨p, S⟩ E l'' x'' m' hc₂ rfl (by omega)
      (by simp only [Hole.stop]; omega)
      ⟨g', hg'm, suits_trans hg's hx, by simp only [Hole.stop, suits, minSize] at *; omega⟩ hr
    exact ⟨max_le hU hm, hx', hc'⟩

/-! ## Axioms -/

/-- info: 'Rv64mc.Heap.Llff.Canon.alloc_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Canon.alloc_spec

/-- info: 'Rv64mc.Heap.Llff.Canon.copy_pass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Canon.copy_pass

/-- info: 'Rv64mc.Heap.Llff.copyLoop_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms copyLoop_inv

/-- info: 'Rv64mc.Heap.Llff.Canon.addr_le_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Canon.addr_le_hi

/-- info: 'Rv64mc.Heap.Llff.Canon.hi_le_top' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Canon.hi_le_top

/-- info: 'Rv64mc.Heap.Llff.Canon.hole_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Canon.hole_eq


/-- info: 'Rv64mc.Heap.Llff.Canon.hi_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Canon.hi_le

/-- info: 'Rv64mc.Heap.Llff.Canon.stop_le_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Canon.stop_le_hi

/-- info: 'Rv64mc.Heap.Llff.Canon.alloc_hi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Canon.alloc_hi

/-- info: 'Rv64mc.Heap.Llff.Canon.dealloc_hi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Canon.dealloc_hi

/-- info: 'Rv64mc.Heap.Llff.Canon.alloc_le_suits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Canon.alloc_le_suits

/-- info: 'Rv64mc.Heap.Llff.Canon.region_in_hole' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Canon.region_in_hole

/-- info: 'Rv64mc.Heap.Llff.Canon.freed_suits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Canon.freed_suits

/-- info: 'Rv64mc.Heap.Llff.Canon.alloc_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Canon.alloc_ok

/-- info: 'Rv64mc.Heap.Llff.copyLoop_hi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms copyLoop_hi

end Rv64mc.Heap.Llff
