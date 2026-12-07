/-
  Rv64mc.Heap.Canon

  The canonical form of `linked_list_allocator`'s hole list (`Rv64mc.Heap.Llff`): the holes are exactly the heap
  minus the blocks in use, in address order, pairwise non-adjacent, each at least `minSize` and 8-aligned. `Heap::init`
  establishes it, `allocate_first_fit` (any power-of-two alignment) and `deallocate` of a block in use keep it, and
  under it `deallocate` never panics.

  For alignment at most 8 (the guest's: every request it makes), the allocation is the front of the first hole in
  address order that `suits` the aligned size: the whole hole when the sizes are equal, else a hole that keeps at least
  `minSize` behind the block. A hole of `s + 8` bytes does not suit `s`.

  ## Main definitions

  * `Hole.Mem`, `Disj`, `suits`, `Canon`, `Free`

  ## Main results

  * `canon_init`, `canon_init_guest`: `Heap::init` gives the canonical form with nothing in use (at the guest's heap)
  * `firstFit_spec`: for alignment dividing 8, the first suitable hole's front
  * `allocate_canon`, `allocate_of_suits`: allocation keeps the form; it fails only where no hole suits
  * `deallocate_canon`, `deallocate_free`: freeing a block in use never panics, keeps the form, and frees exactly
    the block's bytes
-/

import Rv64mc.Heap.Llff

namespace Rv64mc.Heap.Llff

/-- Address `x` lies in block `b`. -/
def Hole.Mem (b : Hole) (x : Nat) : Prop := b.addr ≤ x ∧ x < b.stop

/-- Two blocks do not overlap. -/
def Disj (a b : Hole) : Prop := a.stop ≤ b.addr ∨ b.stop ≤ a.addr

/-- A hole of `y` bytes takes an 8-aligned request of `s` bytes at alignment at most 8 (`split_current`): exactly, or
leaving a back padding that holds a `Hole` header. -/
def suits (y s : Nat) : Prop := y = s ∨ s + minSize ≤ y

instance (y s : Nat) : Decidable (suits y s) := inferInstanceAs (Decidable (_ ∨ _))

/-- **The canonical form** of hole list `l` with the blocks `live` in use. -/
structure Canon (l : HoleList) (live : List Hole) : Prop where
  align : 8 ∣ l.bottom ∧ 8 ∣ l.top
  sorted : l.holes.Pairwise fun a b => a.stop < b.addr
  hole : ∀ h ∈ l.holes, minSize ≤ h.size ∧ 8 ∣ h.addr ∧ 8 ∣ h.size ∧ l.bottom ≤ h.addr ∧ h.stop ≤ l.top
  block : ∀ b ∈ live, minSize ≤ b.size ∧ 8 ∣ b.addr ∧ 8 ∣ b.size ∧ l.bottom ≤ b.addr ∧ b.stop ≤ l.top
  disj : (l.holes ++ live).Pairwise Disj
  cover : ∀ x, l.bottom ≤ x → x < l.top → ∃ b ∈ l.holes ++ live, b.Mem x

/-- The free bytes: those in some hole. -/
def Free (hs : List Hole) (x : Nat) : Prop := ∃ h ∈ hs, h.Mem x

/-! ### Blocks and alignment -/

theorem alignUp_eight {x : Nat} (h : 8 ∣ x) : alignUp x 8 = x := by
  unfold alignUp; omega

theorem le_alignUp (x a : Nat) (ha : 0 < a) : x ≤ alignUp x a := by
  have h1 := Nat.div_add_mod' (x + a - 1) a
  have h2 := Nat.mod_lt (x + a - 1) ha
  unfold alignUp; omega

theorem Disj.symm {a b : Hole} (h : Disj a b) : Disj b a := Or.symm h

theorem Disj.not_mem {a b : Hole} (h : Disj a b) {x : Nat} (ha : a.Mem x) : ¬ b.Mem x := by
  simp only [Disj, Hole.Mem, Hole.stop] at *; omega

theorem disj_of_mem {a b : Hole} (ha : 0 < a.size) (hb : 0 < b.size) (h : ∀ x, a.Mem x → ¬ b.Mem x) : Disj a b := by
  simp only [Disj, Hole.Mem, Hole.stop] at *
  by_contra hn
  by_cases hab : a.addr ≤ b.addr
  · exact h b.addr ⟨hab, by omega⟩ ⟨Nat.le_refl _, by omega⟩
  · exact h a.addr ⟨Nat.le_refl _, by omega⟩ ⟨by omega, by omega⟩

theorem disj_of_lt {a b : Hole} (h : a.stop < b.addr) : Disj a b := Or.inl (Nat.le_of_lt h)

/-- Replacing the blocks `H` by blocks `Q` inside them keeps a disjoint family disjoint. -/
theorem pairwise_disj_sub {H Q R : List Hole} (hold : (H ++ R).Pairwise Disj) (hQ : Q.Pairwise Disj)
    (hQ0 : ∀ q ∈ Q, 0 < q.size) (hR0 : ∀ e ∈ R, 0 < e.size) (hin : ∀ q ∈ Q, ∀ x, q.Mem x → ∃ g ∈ H, g.Mem x) :
    (Q ++ R).Pairwise Disj := by
  rw [List.pairwise_append] at hold ⊢
  refine ⟨hQ, hold.2.1, fun q hq e he => disj_of_mem (hQ0 q hq) (hR0 e he) fun x hx => ?_⟩
  obtain ⟨g, hg, hgx⟩ := hin q hq x hx
  exact (hold.2.2 g hg e he).not_mem hgx

theorem perm_count {l₁ l₂ : List Hole} (h : ∀ a, l₁.count a = l₂.count a) : l₁.Perm l₂ :=
  List.perm_iff_count.2 h

/-! ### The canonical form -/

namespace Canon

variable {l : HoleList} {live : List Hole}

theorem mem (hc : Canon l live) {e : Hole} (he : e ∈ l.holes ++ live) :
    minSize ≤ e.size ∧ 8 ∣ e.addr ∧ 8 ∣ e.size ∧ l.bottom ≤ e.addr ∧ e.stop ≤ l.top := by
  rcases List.mem_append.1 he with h | h
  exacts [hc.hole e h, hc.block e h]

theorem eq_of_mem (hc : Canon l live) {d e : Hole} (hd : d ∈ l.holes ++ live) (he : e ∈ l.holes ++ live) {x : Nat}
    (hdx : d.Mem x) (hex : e.Mem x) : d = e := by
  by_contra hne
  have hp : (l.holes ++ live).Pairwise fun a b => a ≠ b → Disj a b :=
    hc.disj.imp fun {a b} (h : Disj a b) (_ : a ≠ b) => h
  have hf : (l.holes ++ live).Pairwise (flip fun a b => a ≠ b → Disj a b) :=
    hc.disj.imp fun {a b} (h : Disj a b) (_ : b ≠ a) => h.symm
  have := List.Pairwise.forall_of_forall_of_flip (fun _ _ h => absurd rfl h) hp hf hd he hne
  exact this.not_mem hdx hex

theorem hole_live (hc : Canon l live) {g b : Hole} (hg : g ∈ l.holes) (hb : b ∈ live) : Disj g b :=
  (List.pairwise_append.1 hc.disj).2.2 g hg b hb

/-- No block starts 8 bytes above `bottom`: those 8 bytes would need a block of at least 16. -/
theorem addr_ne (hc : Canon l live) {e : Hole} (he : e ∈ l.holes ++ live) : e.addr ≠ l.bottom + 8 := by
  intro h
  have he' := hc.mem he
  simp only [Hole.stop, minSize] at he'
  obtain ⟨d, hd, hdx⟩ := hc.cover l.bottom (Nat.le_refl _) (by omega)
  have hd' := hc.mem hd
  simp only [Hole.Mem, Hole.stop, minSize] at hd' hdx
  have := hc.eq_of_mem hd he (x := e.addr) (by simp only [Hole.Mem, Hole.stop]; omega)
    (by simp only [Hole.Mem, Hole.stop]; omega)
  subst this; omega

/-- No block ends 8 bytes below `top`. -/
theorem stop_ne (hc : Canon l live) {e : Hole} (he : e ∈ l.holes ++ live) : e.stop + 8 ≠ l.top := by
  intro h
  have he' := hc.mem he
  simp only [Hole.stop, minSize] at he' h
  obtain ⟨d, hd, hdx⟩ := hc.cover e.stop (by simp only [Hole.stop]; omega) (by simp only [Hole.stop]; omega)
  have hd' := hc.mem hd
  simp only [Hole.Mem, Hole.stop, minSize] at hd' hdx
  have := hc.eq_of_mem hd he (x := e.addr + e.size - 8) (by simp only [Hole.Mem, Hole.stop]; omega)
    (by simp only [Hole.Mem, Hole.stop]; omega)
  subst this; omega

end Canon

/-! ### Allocation -/

/-- For alignment dividing 8, `splitHole` succeeds exactly on a hole that suits the request. -/
theorem splitHole_small (h : Hole) (s align : Nat) (hal : align ∣ 8) (ha : 8 ∣ h.addr) (h8 : 8 ∣ s) :
    splitHole h s align =
      if suits h.size s then some (h.addr, if h.size = s then [] else [⟨h.addr + s, h.size - s⟩]) else none := by
  have h0 : h.addr % align = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hal ha)
  have hu : alignUp (h.addr + s) 8 = h.addr + s := alignUp_eight (by omega)
  unfold splitHole
  simp only [h0, ↓reduceIte, hu, Hole.stop, minSize, List.nil_append]
  by_cases hsu : suits h.size s
  · simp only [hsu, ↓reduceIte]
    unfold suits minSize at hsu
    by_cases e : h.size = s
    · simp [e]
    · have h1 : ¬ h.size < s := by omega
      have h2 : ¬ h.addr + h.size < h.addr + s := by omega
      have h3 : ¬ h.size - s = 0 := by omega
      have h4 : h.addr + s + 16 ≤ h.addr + h.size := by omega
      have h5 : h.addr + h.size - (h.addr + s) = h.size - s := by omega
      simp only [h1, h2, h4, h5, h3, e, ↓reduceIte]
  · simp only [hsu, ↓reduceIte]
    unfold suits minSize at hsu
    split_ifs <;> first | rfl | omega

theorem firstFit_split {hs : List Hole} {s align p : Nat} {hs' : List Hole}
    (h : firstFit hs s align = some (p, hs')) :
    ∃ pre g post pieces, hs = pre ++ g :: post ∧ hs' = pre ++ pieces ++ post ∧
      splitHole g s align = some (p, pieces) := by
  induction hs generalizing hs' with
  | nil => simp [firstFit] at h
  | cons g t ih =>
    simp only [firstFit] at h
    split at h
    · rename_i q pieces hq
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], g, t, pieces, rfl, rfl, hq⟩
    · obtain ⟨⟨p', r⟩, hr, he⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨pre, g', post, pieces, h1, h2, h3⟩ := ih hr
      exact ⟨g :: pre, g', post, pieces, by simp [h1], by simp [h2], h3⟩

theorem eight_dvd_align {align a : Nat} (hal : ∃ k, align = 2 ^ k) (ha : 8 ∣ a) (h0 : a % align ≠ 0) :
    8 ∣ align := by
  obtain ⟨k, rfl⟩ := hal
  by_cases hk : k ≤ 3
  · exact absurd (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 hk) ha)) h0
  · exact Nat.pow_dvd_pow 2 (by omega : 3 ≤ k)

/-- A split for any power-of-two alignment: the block and the pieces lie in the hole and cover it, the pieces are
sorted with gaps, apart from the block, at least `minSize` and 8-aligned. -/
theorem splitHole_spec {h : Hole} {s align p : Nat} {pieces : List Hole} (hal : ∃ k, align = 2 ^ k)
    (ha : 8 ∣ h.addr) (hs8 : 8 ∣ h.size) (h8 : 8 ∣ s) (hs0 : 0 < s) (hsp : splitHole h s align = some (p, pieces)) :
    (8 ∣ p ∧ h.addr ≤ p ∧ p + s ≤ h.stop) ∧
      (∀ g ∈ pieces, minSize ≤ g.size ∧ 8 ∣ g.addr ∧ 8 ∣ g.size ∧ h.addr ≤ g.addr ∧ g.stop ≤ h.stop) ∧
      pieces.Pairwise (fun a b => a.stop < b.addr) ∧ (∀ g ∈ pieces, Disj ⟨p, s⟩ g) ∧
      ∀ x, h.Mem x → (⟨p, s⟩ : Hole).Mem x ∨ ∃ g ∈ pieces, g.Mem x := by
  unfold splitHole at hsp
  by_cases h0 : h.addr % align = 0
  · have hu : alignUp (h.addr + s) 8 = h.addr + s := alignUp_eight (by omega)
    simp only [h0, ↓reduceIte, List.nil_append, hu] at hsp
    split_ifs at hsp <;> simp only [Option.some.injEq, Prod.mk.injEq] at hsp <;> obtain ⟨rfl, rfl⟩ := hsp <;>
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> simp [Hole.stop, minSize, Hole.Mem, Disj] at * <;> omega
  · have h8a := eight_dvd_align hal ha h0
    have hq1 := le_alignUp (h.addr + minSize) align (by obtain ⟨k, rfl⟩ := hal; exact Nat.two_pow_pos k)
    have hq2 : 8 ∣ alignUp (h.addr + minSize) align := Nat.dvd_trans h8a (Nat.dvd_mul_left _ _)
    generalize alignUp (h.addr + minSize) align = q at hsp hq1 hq2
    have hu : alignUp (q + s) 8 = q + s := alignUp_eight (by omega)
    simp only [h0, ↓reduceIte, hu] at hsp
    split_ifs at hsp <;> simp only [Option.some.injEq, Prod.mk.injEq] at hsp <;> obtain ⟨rfl, rfl⟩ := hsp <;>
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> simp [Hole.stop, minSize, Hole.Mem, Disj] at * <;> omega

theorem firstFit_of_suits {hs : List Hole} {s align : Nat} (hal : align ∣ 8) (h8 : 8 ∣ s)
    (ha : ∀ h ∈ hs, 8 ∣ h.addr) {g : Hole} (hg : g ∈ hs) (hsu : suits g.size s) :
    ∃ r, firstFit hs s align = some r := by
  induction hs with
  | nil => simp at hg
  | cons g' t ih =>
    simp only [firstFit, splitHole_small g' s align hal (ha g' (List.mem_cons_self ..)) h8]
    by_cases hs' : suits g'.size s
    · simp [hs']
    · have hgt : g ∈ t := by
        rcases List.mem_cons.1 hg with rfl | h
        · exact absurd hsu hs'
        · exact h
      obtain ⟨r, hr⟩ := ih (fun h hh => ha h (List.mem_cons_of_mem _ hh)) hgt
      simp [hs', hr]

theorem alignSize_spec (size : Nat) : minSize ≤ alignSize size ∧ 8 ∣ alignSize size := by
  unfold alignSize alignUp minSize; omega

/-- Replacing hole `h` by `pieces` and a block `blk` in use, all inside `h` and covering it, keeps the form. -/
theorem Canon.replace {l : HoleList} {live : List Hole} (hc : Canon l live) {pre post pieces : List Hole}
    {h blk : Hole} (hh : l.holes = pre ++ h :: post)
    (hblk : minSize ≤ blk.size ∧ 8 ∣ blk.addr ∧ 8 ∣ blk.size ∧ h.addr ≤ blk.addr ∧ blk.stop ≤ h.stop)
    (P1 : ∀ g ∈ pieces, minSize ≤ g.size ∧ 8 ∣ g.addr ∧ 8 ∣ g.size ∧ h.addr ≤ g.addr ∧ g.stop ≤ h.stop)
    (P2 : pieces.Pairwise fun a b => a.stop < b.addr) (P3 : ∀ g ∈ pieces, Disj blk g)
    (P4 : ∀ x, h.Mem x → blk.Mem x ∨ ∃ g ∈ pieces, g.Mem x) :
    Canon { l with holes := pre ++ pieces ++ post } (blk :: live) := by
  have hmem : ∀ e, e ∈ pre ∨ e = h ∨ e ∈ post → e ∈ l.holes := fun e he => by
    rw [hh]; simp only [List.mem_append, List.mem_cons]; tauto
  have hhh := hc.hole h (hmem h (by simp))
  simp only [Hole.stop, minSize] at hblk P1 hhh
  refine ⟨hc.align, ?_, ?_, ?_, ?_, ?_⟩
  · have hs := hc.sorted
    rw [hh, List.pairwise_append, List.pairwise_cons] at hs
    obtain ⟨hpre, ⟨hhpost, hpost⟩, hcross⟩ := hs
    rw [List.append_assoc, List.pairwise_append, List.pairwise_append]
    refine ⟨hpre, ⟨P2, hpost, fun a ha b hb => ?_⟩, fun a ha b hb => ?_⟩
    · have := P1 a ha; have := hhpost b hb; simp only [Hole.stop] at *; omega
    · rcases List.mem_append.1 hb with hb | hb
      · have := P1 b hb; have := hcross a ha h (by simp); simp only [Hole.stop] at *; omega
      · exact hcross a ha b (List.mem_cons_of_mem _ hb)
  · intro g hg
    simp only [List.mem_append] at hg
    rcases hg with (hg | hg) | hg
    · exact hc.hole g (hmem g (.inl hg))
    · have := P1 g hg; simp only [Hole.stop, minSize] at *; omega
    · exact hc.hole g (hmem g (.inr (.inr hg)))
  · intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · simp only [Hole.stop, minSize] at *; omega
    · exact hc.block b hb
  · have hold : ([h] ++ (pre ++ post ++ live)).Pairwise Disj := by
      refine (List.Perm.pairwise_iff (fun h => Disj.symm h) ?_).1 hc.disj
      rw [hh]; exact perm_count fun a => by simp [List.count_append, List.count_cons]; omega
    have hnew := pairwise_disj_sub (Q := blk :: pieces) hold
      (List.pairwise_cons.2 ⟨P3, P2.imp disj_of_lt⟩)
      (fun q hq => by
        rcases List.mem_cons.1 hq with rfl | hq
        · omega
        · have := P1 q hq; omega)
      (fun e he => by
        have := hc.mem (l := l) (e := e) (by rw [hh]; simp only [List.mem_append, List.mem_cons] at he ⊢; tauto)
        simp only [minSize] at this; omega)
      (fun q hq x hx => ⟨h, by simp, by
        rcases List.mem_cons.1 hq with rfl | hq
        · simp only [Hole.Mem, Hole.stop] at *; omega
        · have := P1 q hq; simp only [Hole.Mem, Hole.stop] at *; omega⟩)
    refine (List.Perm.pairwise_iff (fun h => Disj.symm h) ?_).1 hnew
    exact perm_count fun a => by simp [List.count_append, List.count_cons]; omega
  · intro x hx1 hx2
    obtain ⟨e, he, hex⟩ := hc.cover x hx1 hx2
    rw [hh] at he
    simp only [List.mem_append, List.mem_cons] at he ⊢
    rcases he with (he | rfl | he) | he
    · exact ⟨e, by simp [he], hex⟩
    · rcases P4 x hex with hb | ⟨g, hg, hgx⟩
      · exact ⟨blk, by simp, hb⟩
      · exact ⟨g, by simp [hg], hgx⟩
    · exact ⟨e, by simp [he], hex⟩
    · exact ⟨e, by simp [he], hex⟩

theorem canon_init (bottom size : Nat) (hb : 8 ∣ bottom) (hs : minSize ≤ size / 8 * 8) :
    Canon (LHeap.init bottom size).list [] := by
  simp only [minSize] at hs
  refine ⟨⟨hb, by simp [LHeap.init]; omega⟩, by simp [LHeap.init], ?_, by simp, by simp [LHeap.init], ?_⟩
  · simp [LHeap.init, Hole.stop, minSize]; omega
  · intro x h1 h2
    exact ⟨⟨bottom, size / 8 * 8⟩, by simp [LHeap.init], by simp [LHeap.init, Hole.Mem, Hole.stop] at *; omega⟩

/-- info: 'Rv64mc.Heap.Llff.canon_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms canon_init

/-- `canon_init` at the guest's heap, `0x20000000..0x78000000`. -/
theorem canon_init_guest : Canon (LHeap.init 0x20000000 (0x78000000 - 0x20000000)).list [] :=
  canon_init _ _ (by decide) (by decide)

/-- info: 'Rv64mc.Heap.Llff.canon_init_guest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms canon_init_guest

/-- For alignment dividing 8 and an 8-aligned request on 8-aligned holes, first fit takes the front of the first
suitable hole. -/
theorem firstFit_spec (hs : List Hole) (s align : Nat) (hal : align ∣ 8) (h8 : 8 ∣ s)
    (ha : ∀ h ∈ hs, 8 ∣ h.addr ∧ 8 ∣ h.size) (p : Nat) (hs' : List Hole) :
    firstFit hs s align = some (p, hs') ↔
      ∃ pre h post, hs = pre ++ h :: post ∧ (∀ g ∈ pre, ¬ suits g.size s) ∧ suits h.size s ∧ p = h.addr ∧
        hs' = pre ++ (if h.size = s then [] else [⟨h.addr + s, h.size - s⟩]) ++ post := by
  induction hs generalizing hs' with
  | nil => simp [firstFit]
  | cons g t ih =>
    have ht : ∀ h ∈ t, 8 ∣ h.addr ∧ 8 ∣ h.size := fun h hh => ha h (List.mem_cons_of_mem _ hh)
    simp only [firstFit, splitHole_small g s align hal (ha g (List.mem_cons_self ..)).1 h8]
    by_cases hsu : suits g.size s
    · simp only [hsu, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨[], g, t, rfl, by simp, hsu, rfl, by simp⟩
      · rintro ⟨pre, h, post, he, hpre, -, rfl, rfl⟩
        rcases pre with _ | ⟨g', pre⟩
        · simp only [List.nil_append, List.cons.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          simp
        · simp only [List.cons_append, List.cons.injEq] at he
          obtain ⟨rfl, -⟩ := he
          exact absurd hsu (hpre _ (by simp))
    · simp only [hsu, ↓reduceIte, Option.map_eq_some_iff]
      constructor
      · rintro ⟨⟨p', r⟩, hr, he⟩
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        obtain ⟨pre, h, post, h1, h2, h3, h4, h5⟩ := (ih ht r).1 hr
        refine ⟨g :: pre, h, post, by simp [h1], fun g' hg' => ?_, h3, h4, by simp [h5]⟩
        rcases List.mem_cons.1 hg' with rfl | hg'
        exacts [hsu, h2 g' hg']
      · rintro ⟨pre, h, post, he, hpre, hh, rfl, rfl⟩
        rcases pre with _ | ⟨g', pre⟩
        · simp only [List.nil_append, List.cons.injEq] at he
          obtain ⟨rfl, -⟩ := he
          exact absurd hh hsu
        · simp only [List.cons_append, List.cons.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact ⟨(h.addr, pre ++ (if h.size = s then [] else [⟨h.addr + s, h.size - s⟩]) ++ post),
            (ih ht _).2 ⟨pre, h, post, rfl, fun g hg => hpre g (by simp [hg]), hh, rfl, rfl⟩, by simp⟩

/-- info: 'Rv64mc.Heap.Llff.firstFit_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms firstFit_spec

theorem allocate_canon (l l' : HoleList) (live : List Hole) (size align p s : Nat) (hc : Canon l live)
    (hal : ∃ k, align = 2 ^ k) (ha : l.allocate size align = some (p, s, l')) : Canon l' (⟨p, s⟩ :: live) := by
  unfold HoleList.allocate at ha
  obtain ⟨⟨p', hs'⟩, hf, he⟩ := Option.map_eq_some_iff.1 ha
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  obtain ⟨pre, h, post, pieces, h1, rfl, h3⟩ := firstFit_split hf
  obtain ⟨-, h8, h8', -, -⟩ := hc.hole h (by rw [h1]; simp)
  have hsz := alignSize_spec size
  obtain ⟨hB, P1, P2, P3, P4⟩ := splitHole_spec hal h8 h8' hsz.2 (by simp only [minSize] at hsz; omega) h3
  exact hc.replace h1 ⟨hsz.1, hB.1, hsz.2, hB.2.1, hB.2.2⟩ P1 P2 P3 P4

/-- info: 'Rv64mc.Heap.Llff.allocate_canon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms allocate_canon

/-- For alignment dividing 8, allocation fails only where no hole suits the aligned size. -/
theorem allocate_of_suits (l : HoleList) (live : List Hole) (size align : Nat) (hc : Canon l live) (hal : align ∣ 8)
    (h : ∃ g ∈ l.holes, suits g.size (alignSize size)) : ∃ r, l.allocate size align = some r := by
  obtain ⟨g, hg, hsu⟩ := h
  obtain ⟨r, hr⟩ := firstFit_of_suits hal (alignSize_spec size).2 (fun h hh => (hc.hole h hh).2.1) hg hsu
  exact ⟨(r.1, alignSize size, { l with holes := r.2 }), by simp [HoleList.allocate, hr]⟩

/-- info: 'Rv64mc.Heap.Llff.allocate_of_suits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms allocate_of_suits

/-! ### Deallocation -/

/-- `hs'` is `hs` with the block `b` added as one hole `M` that absorbs the holes `mid` touching it. -/
def Glued (hs : List Hole) (b : Hole) (hs' : List Hole) : Prop :=
  ∃ pre mid post M, hs = pre ++ mid ++ post ∧ hs' = pre ++ M :: post ∧
    (∀ x, M.Mem x ↔ b.Mem x ∨ ∃ g ∈ mid, g.Mem x) ∧ M.addr ≤ b.addr ∧ b.stop ≤ M.stop ∧
    (M.addr = b.addr ∨ ∃ g ∈ mid, M.addr = g.addr) ∧ (M.stop = b.stop ∨ ∃ g ∈ mid, M.stop = g.stop) ∧
    (∀ g ∈ pre, g.stop < M.addr) ∧ ∀ g ∈ post, M.stop < g.addr

/-- `Glued` with nothing before `M`, which starts at `b`. -/
def GluedR (hs : List Hole) (b : Hole) (hs' : List Hole) : Prop :=
  ∃ mid post M, hs = mid ++ post ∧ hs' = M :: post ∧
    (∀ x, M.Mem x ↔ b.Mem x ∨ ∃ g ∈ mid, g.Mem x) ∧ M.addr = b.addr ∧ b.stop ≤ M.stop ∧
    (M.stop = b.stop ∨ ∃ g ∈ mid, M.stop = g.stop) ∧ ∀ g ∈ post, M.stop < g.addr

theorem GluedR.self (b : Hole) : GluedR [] b [b] :=
  ⟨[], [], b, rfl, rfl, by simp, rfl, Nat.le_refl _, .inl rfl, by simp⟩

theorem GluedR.glued {hs hs' : List Hole} {b : Hole} (h : GluedR hs b hs') : Glued hs b hs' := by
  obtain ⟨mid, post, M, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨[], mid, post, M, by simp [h1], by simp [h2], h3, Nat.le_of_eq h4, h5, .inl h4, h6, by simp, h7⟩

/-- `b` merged into the hole `c` just below it. -/
theorem GluedR.left {hs hs' : List Hole} {b c : Hole} (e : c.stop = b.addr)
    (h : GluedR hs ⟨c.addr, c.size + b.size⟩ hs') : Glued (c :: hs) b hs' := by
  obtain ⟨mid, post, M, h1, h2, h3, h4, h5, h6, h7⟩ := h
  simp only [Hole.stop] at e h4 h5 h6
  refine ⟨[], c :: mid, post, M, by simp [h1], by simp [h2], fun x => ?_, by omega, by simp only [Hole.stop]; omega,
    .inr ⟨c, by simp, h4⟩, ?_, by simp, h7⟩
  · have hC : (⟨c.addr, c.size + b.size⟩ : Hole).Mem x ↔ b.Mem x ∨ c.Mem x := by
      simp only [Hole.Mem, Hole.stop]; omega
    rw [h3, hC]; simp only [List.mem_cons, exists_eq_or_imp]; tauto
  · rcases h6 with h6 | ⟨g, hg, h6⟩
    · exact .inl (by simp only [Hole.stop]; omega)
    · exact .inr ⟨g, by simp [hg], h6⟩

/-- `b` not touching the hole `c` below it. -/
theorem Glued.cons {hs hs' : List Hole} {b c : Hole} (h : Glued hs b hs') (hc : c.stop < b.addr)
    (hcs : ∀ g ∈ hs, c.stop < g.addr) : Glued (c :: hs) b (c :: hs') := by
  obtain ⟨pre, mid, post, M, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨c :: pre, mid, post, M, by simp [h1], by simp [h2], h3, h4, h5, h6, h7, fun g hg => ?_, h9⟩
  rcases List.mem_cons.1 hg with rfl | hg
  · rcases h6 with e | ⟨g', hg', e⟩
    · omega
    · rw [e]; exact hcs g' (by rw [h1]; simp [hg'])
  · exact h8 g hg

theorem mergeNext_one (top : Nat) (b nx : Hole) (rest : List Hole) :
    mergeNext top 1 b (nx :: rest) =
      if b.stop = nx.addr then ⟨b.addr, b.size + nx.size⟩ :: rest else b :: nx :: rest := by
  simp only [mergeNext]

theorem mergeNext_two (top : Nat) (c b : Hole) (rest : List Hole) :
    mergeNext top 2 c (b :: rest) =
      if c.stop = b.addr then mergeNext top 1 ⟨c.addr, c.size + b.size⟩ rest else c :: mergeNext top 1 b rest := by
  simp only [mergeNext]

/-- `b` merged with the hole `nx` above it when they touch. -/
theorem gluedR_one (top : Nat) {b nx : Hole} {rest : List Hole} (hs : (nx :: rest).Pairwise fun a b => a.stop < b.addr)
    (hb : b.stop ≤ nx.addr) : GluedR (nx :: rest) b (mergeNext top 1 b (nx :: rest)) := by
  have hr := (List.pairwise_cons.1 hs).1
  rw [mergeNext_one]
  split_ifs with e
  · refine ⟨[nx], rest, ⟨b.addr, b.size + nx.size⟩, rfl, rfl, fun x => ?_, rfl, ?_, .inr ⟨nx, by simp, ?_⟩,
      fun g hg => ?_⟩
    · simp only [Hole.Mem, Hole.stop, List.mem_singleton, exists_eq_left] at *; omega
    · simp only [Hole.stop]; omega
    · simp only [Hole.stop] at *; omega
    · have := hr g hg; simp only [Hole.stop] at *; omega
  · refine ⟨[], nx :: rest, b, rfl, rfl, by simp, rfl, Nat.le_refl _, .inl rfl, fun g hg => ?_⟩
    rcases List.mem_cons.1 hg with rfl | hg
    · omega
    · have := hr g hg; simp only [Hole.stop] at *; omega

/-- `deallocate`'s walk from a hole at or below `b`. -/
theorem insertWalk_glued (top : Nat) (b : Hole) (hb0 : 0 < b.size)
    (hT : ∀ h : Hole, h.stop = b.stop → checkMergeTop h top = h) :
    ∀ (rest : List Hole) (c : Hole), (c :: rest).Pairwise (fun a b => a.stop < b.addr) → c.addr ≤ b.addr →
      (∀ g ∈ c :: rest, Disj g b) → ∃ hs', insertWalk top b c rest = some hs' ∧ Glued (c :: rest) b hs'
  | [], c, _, hca, hd => by
    have hcb : c.stop ≤ b.addr := by have := hd c (by simp); simp only [Disj, Hole.stop] at *; omega
    simp only [insertWalk, hcb, ↓reduceIte, Option.some.injEq, exists_eq_left']
    by_cases e : c.stop = b.addr
    · have hm : mergeNext top 2 c [b] = [⟨c.addr, c.size + b.size⟩] := by
        simp only [mergeNext, e, ↓reduceIte]
        rw [hT _ (by simp only [Hole.stop] at e ⊢; omega)]
      rw [hm]; exact GluedR.left e (GluedR.self _)
    · have hm : mergeNext top 2 c [b] = [c, b] := by simp only [mergeNext, e, ↓reduceIte, hT]
      rw [hm]; exact (GluedR.self b).glued.cons (by omega) (by simp)
  | nx :: rest, c, hs, hca, hd => by
    have hcn := (List.pairwise_cons.1 hs).1
    by_cases hlt : b.addr < nx.addr
    · have hbn : b.stop ≤ nx.addr := by
        have := hd nx (by simp); simp only [Disj, Hole.stop] at *; omega
      have hcb : c.stop ≤ b.addr := by
        have := hd c (by simp); have := hcn nx (by simp); simp only [Disj, Hole.stop] at *; omega
      simp only [insertWalk, hlt, hbn, hcb, and_self, ↓reduceIte, Option.some.injEq, exists_eq_left']
      rw [mergeNext_two]
      split_ifs with e
      · exact GluedR.left e (gluedR_one top hs.of_cons (by simp only [Hole.stop] at *; omega))
      · exact (gluedR_one top hs.of_cons hbn).glued.cons (by omega) hcn
    · obtain ⟨hs', h1, h2⟩ := insertWalk_glued top b hb0 hT rest nx hs.of_cons (by omega)
        (fun g hg => hd g (List.mem_cons_of_mem _ hg))
      refine ⟨c :: hs', by simp [insertWalk, hlt, h1], h2.cons ?_ hcn⟩
      have := hcn nx (by simp); simp only [Hole.stop] at *; omega

theorem deallocate_glued {l : HoleList} {live : List Hole} {b : Hole} (hc : Canon l live) (hb : b ∈ live) :
    ∃ hs', l.deallocate b.addr b.size = some { l with holes := hs' } ∧ Glued l.holes b hs' := by
  have hball : b ∈ l.holes ++ live := List.mem_append_right _ hb
  have hbm := hc.mem hball
  have hbot := hc.addr_ne hball
  have htop := hc.stop_ne hball
  have hal := hc.align
  simp only [Hole.stop, minSize] at hbm htop
  have hB : checkMergeBottom b l.bottom = b := by
    unfold checkMergeBottom
    split_ifs
    · cases b; simp only [Hole.mk.injEq, minSize] at *; omega
    · rfl
  have hT : ∀ h : Hole, h.stop = b.stop → checkMergeTop h l.top = h := by
    intro h e
    unfold checkMergeTop
    rw [e, alignUp_eight (by simp only [Hole.stop]; omega)]
    split_ifs with h
    · simp only [Hole.stop, minSize] at h; omega
    · rfl
  have hd : ∀ g ∈ l.holes, Disj g b := fun g hg => hc.hole_live hg hb
  have hs := hc.sorted
  have hnode : (⟨b.addr, b.size⟩ : Hole) = b := rfl
  unfold HoleList.deallocate
  split
  · rename_i hh
    refine ⟨[b], by simp [hnode, hB, hT b rfl], ?_⟩
    rw [hh]; exact (GluedR.self b).glued
  · rename_i f rest hh
    rw [hh] at hs hd
    dsimp only
    simp only [hnode]
    split_ifs with h1 h2
    · refine ⟨_, rfl, ?_⟩
      rw [hh, hB]; exact (gluedR_one l.top hs h2).glued
    · have := hd f (by simp); simp only [Disj, Hole.stop] at *; omega
    · obtain ⟨hs', e1, e2⟩ := insertWalk_glued l.top b (by omega) hT rest f hs (by omega) hd
      exact ⟨hs', by rw [e1]; rfl, hh ▸ e2⟩

theorem free_glued {hs hs' : List Hole} {b : Hole} (hg : Glued hs b hs') (x : Nat) :
    Free hs' x ↔ Free hs x ∨ b.Mem x := by
  obtain ⟨pre, mid, post, M, rfl, rfl, hM, -⟩ := hg
  unfold Free
  simp only [List.mem_append, List.mem_cons]
  constructor
  · rintro ⟨h, hh, hx⟩
    rcases hh with hh | rfl | hh
    · exact .inl ⟨h, by simp [hh], hx⟩
    · rcases (hM x).1 hx with hb | ⟨g, hg, hgx⟩
      · exact .inr hb
      · exact .inl ⟨g, by simp [hg], hgx⟩
    · exact .inl ⟨h, by simp [hh], hx⟩
  · rintro (⟨h, hh, hx⟩ | hb)
    · rcases hh with (hh | hh) | hh
      · exact ⟨h, .inl hh, hx⟩
      · exact ⟨M, .inr (.inl rfl), (hM x).2 (.inr ⟨h, hh, hx⟩)⟩
      · exact ⟨h, .inr (.inr hh), hx⟩
    · exact ⟨M, .inr (.inl rfl), (hM x).2 (.inl hb)⟩

theorem Canon.glued {l : HoleList} {live : List Hole} {b : Hole} {hs' : List Hole} (hc : Canon l live)
    (hb : b ∈ live) (hg : Glued l.holes b hs') : Canon { l with holes := hs' } (live.erase b) := by
  obtain ⟨pre, mid, post, M, hh, rfl, hM, hMa, hMs, hsa, hss, hpre, hpost⟩ := hg
  have hmem : ∀ e, e ∈ pre ∨ e ∈ mid ∨ e ∈ post → e ∈ l.holes := fun e he => by
    rw [hh]; simp only [List.mem_append]; tauto
  have hball := hc.mem (List.mem_append_right _ hb)
  have hMf : minSize ≤ M.size ∧ 8 ∣ M.addr ∧ 8 ∣ M.size ∧ l.bottom ≤ M.addr ∧ M.stop ≤ l.top := by
    simp only [Hole.stop, minSize] at *
    rcases hsa with e1 | ⟨g1, hg1, e1⟩ <;> rcases hss with e2 | ⟨g2, hg2, e2⟩
    · omega
    · have := hc.hole g2 (hmem g2 (by tauto)); simp only [Hole.stop, minSize] at *; omega
    · have := hc.hole g1 (hmem g1 (by tauto)); simp only [Hole.stop, minSize] at *; omega
    · have := hc.hole g1 (hmem g1 (by tauto)); have := hc.hole g2 (hmem g2 (by tauto))
      simp only [Hole.stop, minSize] at *; omega
  refine ⟨hc.align, ?_, ?_, ?_, ?_, ?_⟩
  · have hs := hc.sorted
    rw [hh, List.pairwise_append, List.pairwise_append] at hs
    obtain ⟨⟨hpre', -, -⟩, hpost', hcross⟩ := hs
    rw [List.pairwise_append, List.pairwise_cons]
    refine ⟨hpre', ⟨hpost, hpost'⟩, fun a ha c hc' => ?_⟩
    rcases List.mem_cons.1 hc' with rfl | hc'
    · exact hpre a ha
    · exact hcross a (List.mem_append_left _ ha) c hc'
  · intro g hg
    simp only [List.mem_append, List.mem_cons] at hg
    rcases hg with hg | rfl | hg
    · exact hc.hole g (hmem g (.inl hg))
    · exact hMf
    · exact hc.hole g (hmem g (.inr (.inr hg)))
  · exact fun e he => hc.block e (List.mem_of_mem_erase he)
  · have hR : ∀ e ∈ pre ++ post ++ live.erase b, e ∈ l.holes ++ live := fun e he => by
      simp only [List.mem_append] at he ⊢
      rcases he with (he | he) | he
      · exact .inl (hmem e (.inl he))
      · exact .inl (hmem e (.inr (.inr he)))
      · exact .inr (List.mem_of_mem_erase he)
    have hold : ((b :: mid) ++ (pre ++ post ++ live.erase b)).Pairwise Disj := by
      refine (List.Perm.pairwise_iff (fun h => Disj.symm h) ?_).1 hc.disj
      rw [hh]
      refine (List.Perm.append_left _ (List.perm_cons_erase hb)).trans ?_
      generalize live.erase b = E
      exact perm_count fun a => by simp [List.count_append, List.count_cons]; omega
    have hnew := pairwise_disj_sub (Q := [M]) hold (by simp)
      (fun q hq => by simp only [List.mem_singleton] at hq; subst hq; simp only [minSize] at hMf; omega)
      (fun e he => by have := hc.mem (hR e he); simp only [minSize] at this; omega)
      (fun q hq x hx => by
        simp only [List.mem_singleton] at hq; subst hq
        rcases (hM x).1 hx with h | ⟨g, hg, hgx⟩
        · exact ⟨b, by simp, h⟩
        · exact ⟨g, by simp [hg], hgx⟩)
    refine (List.Perm.pairwise_iff (fun h => Disj.symm h) ?_).1 hnew
    generalize live.erase b = E
    exact perm_count fun a => by simp [List.count_append, List.count_cons]; omega
  · intro x hx1 hx2
    obtain ⟨e, he, hex⟩ := hc.cover x hx1 hx2
    rw [hh] at he
    simp only [List.mem_append, List.mem_cons] at he ⊢
    rcases he with ((he | he) | he) | he
    · exact ⟨e, .inl (.inl he), hex⟩
    · exact ⟨M, .inl (.inr (.inl rfl)), (hM x).2 (.inr ⟨e, he, hex⟩)⟩
    · exact ⟨e, .inl (.inr (.inr he)), hex⟩
    · by_cases heb : e = b
      · subst heb; exact ⟨M, .inl (.inr (.inl rfl)), (hM x).2 (.inl hex)⟩
      · exact ⟨e, .inr (List.mem_erase_of_ne heb |>.2 he), hex⟩

theorem deallocate_canon (l : HoleList) (live : List Hole) (b : Hole) (hc : Canon l live) (hb : b ∈ live) :
    ∃ l', l.deallocate b.addr b.size = some l' ∧ Canon l' (live.erase b) ∧ l'.bottom = l.bottom ∧ l'.top = l.top := by
  obtain ⟨hs', h1, h2⟩ := deallocate_glued hc hb
  exact ⟨_, h1, hc.glued hb h2, rfl, rfl⟩

/-- info: 'Rv64mc.Heap.Llff.deallocate_canon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms deallocate_canon

theorem deallocate_free (l l' : HoleList) (live : List Hole) (b : Hole) (hc : Canon l live) (hb : b ∈ live)
    (hd : l.deallocate b.addr b.size = some l') (x : Nat) : Free l'.holes x ↔ Free l.holes x ∨ b.Mem x := by
  obtain ⟨hs', h1, h2⟩ := deallocate_glued hc hb
  rw [h1, Option.some.injEq] at hd
  subst hd
  exact free_glued h2 x

/-- info: 'Rv64mc.Heap.Llff.deallocate_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms deallocate_free

end Rv64mc.Heap.Llff
