/-
  Rv64mcFaithful.ProofF.Alloc.AllocateFirstFit.Seg

  The pure half of `allocate_first_fit`'s proof: the hole list's headers split at a hole (`Seg`, the headers of a
  prefix of the list, from the `next` word that points at its first hole to the `next` word of its last), which
  words the headers read (`SegR`, and every word of the holes for `HolesAt`), and `firstFit` over a prefix that
  `splitHole` rejects throughout. Addresses are `Nat`, `Hole`'s `size` at offset 0 and `next` at 8.

  ## Main definitions

  * `Seg`, `SegR`

  ## Main results

  * `holesAt_append`, `holesAt_split`, `seg_snoc`, `seg_last`: `HolesAt` of a list is `Seg` of a prefix and
    `HolesAt` of the rest
  * `seg_frame`, `segR_spec`, `holesAt_frame'`, `holesAt_frame`: what the headers read, and that a store elsewhere
    keeps them
  * `firstFit_append`, `firstFit_snoc`, `firstFit_none_of_lt`, `splitHole_aligned`: `firstFit` past a prefix
-/

import Rv64mc.Heap.Canon

namespace Rv64mc.ProofF.Alloc.AllocateFirstFit

open Rv64mc.Heap Rv64mc.Heap.Llff

/-- The headers of the holes `pre` in list order, from the `next` word at `f` that points at the first to the
`next` word at `e` of the last (`f = e` for no hole). -/
def Seg (mem : Nat → Nat) : Nat → List Hole → Nat → Prop
  | f, [], e => f = e
  | f, h :: t, e => mem f = h.addr ∧ mem h.addr = h.size ∧ Seg mem (h.addr + 8) t e

/-- The words `Seg mem f pre e` reads: each `next` word but `e`, and each `size` word. -/
def SegR : Nat → List Hole → Nat → Prop
  | _, [], _ => False
  | f, h :: t, x => x = f ∨ x = h.addr ∨ SegR (h.addr + 8) t x

variable {mem mem' : Nat → Nat}

theorem holesAt_append {f e : Nat} {pre hs : List Hole} (h1 : Seg mem f pre e) (h2 : HolesAt mem 0 8 e hs) :
    HolesAt mem 0 8 f (pre ++ hs) := by
  induction pre generalizing f with
  | nil => cases h1; exact h2
  | cons g t ih => exact ⟨h1.1, by simpa using h1.2.1, ih h1.2.2⟩

theorem holesAt_split {f : Nat} {pre hs : List Hole} (h : HolesAt mem 0 8 f (pre ++ hs)) :
    ∃ e, Seg mem f pre e ∧ HolesAt mem 0 8 e hs := by
  induction pre generalizing f with
  | nil => exact ⟨f, rfl, h⟩
  | cons g t ih =>
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨e, he, hr⟩ := ih h3
    exact ⟨e, ⟨h1, by simpa using h2, he⟩, hr⟩

theorem seg_snoc {f e : Nat} {pre : List Hole} {g : Hole} (h1 : Seg mem f pre e) (ha : mem e = g.addr)
    (hs : mem g.addr = g.size) : Seg mem f (pre ++ [g]) (g.addr + 8) := by
  induction pre generalizing f with
  | nil => cases h1; exact ⟨ha, hs, rfl⟩
  | cons h t ih => exact ⟨h1.1, h1.2.1, ih h1.2.2⟩

theorem seg_last {f e : Nat} {pre : List Hole} (h : Seg mem f pre e) :
    (pre = [] ∧ e = f) ∨ ∃ g ∈ pre, e = g.addr + 8 := by
  induction pre generalizing f with
  | nil => exact .inl ⟨rfl, h.symm⟩
  | cons g t ih =>
    rcases ih h.2.2 with ⟨rfl, he⟩ | ⟨g', hg', he⟩
    · exact .inr ⟨g, by simp, he⟩
    · exact .inr ⟨g', by simp [hg'], he⟩

theorem seg_frame {f e : Nat} {pre : List Hole} (h : Seg mem f pre e) (hk : ∀ x, SegR f pre x → mem' x = mem x) :
    Seg mem' f pre e := by
  induction pre generalizing f with
  | nil => exact h
  | cons g t ih =>
    exact ⟨by rw [hk f (.inl rfl)]; exact h.1, by rw [hk g.addr (.inr (.inl rfl))]; exact h.2.1,
      ih h.2.2 fun x hx => hk x (.inr (.inr hx))⟩

/-- **What the headers read**: the words of the holes and `f`, never `e`, where the holes are disjoint, hold a
header each, and `f` lies in none of them. -/
theorem segR_spec {f e x : Nat} {pre : List Hole} (hok : ∀ g ∈ pre, 16 ≤ g.size) (hd : pre.Pairwise Disj)
    (hf : ∀ g ∈ pre, ¬ g.Mem f) (h : Seg mem f pre e) (hx : SegR f pre x) :
    x ≠ e ∧ (x = f ∨ ∃ g ∈ pre, g.Mem x) := by
  induction pre generalizing f with
  | nil => exact hx.elim
  | cons g t ih =>
    have hg := hok g (by simp)
    have hgf := hf g (by simp)
    obtain ⟨-, -, h3⟩ := h
    rw [List.pairwise_cons] at hd
    -- `e` lies in the last hole
    have he : (t = [] ∧ e = g.addr + 8) ∨ ∃ g' ∈ t, e = g'.addr + 8 := seg_last h3
    have hfe : f ≠ e := fun hfe => by
      rcases he with ⟨-, rfl⟩ | ⟨g', hg', rfl⟩
      · exact hgf ⟨by omega, by simp only [Hole.stop]; omega⟩
      · exact hf g' (by simp [hg']) ⟨by omega, by have := hok g' (by simp [hg']); simp only [Hole.stop]; omega⟩
    have hae : g.addr ≠ e := fun hae => by
      rcases he with ⟨-, rfl⟩ | ⟨g', hg', rfl⟩
      · omega
      · have hd' := hd.1 g' hg'; have hs' := hok g' (by simp [hg'])
        simp only [Disj, Hole.stop] at hd'; omega
    rcases hx with rfl | rfl | hx
    · exact ⟨hfe, .inl rfl⟩
    · exact ⟨hae, .inr ⟨g, by simp, Nat.le_refl _, by simp only [Hole.stop]; omega⟩⟩
    · have hf' : ∀ g' ∈ t, ¬ g'.Mem (g.addr + 8) := fun g' hg' hm => by
        have := hd.1 g' hg'; simp only [Hole.Mem, Hole.stop, Disj] at hm this; omega
      obtain ⟨h1, h2⟩ := ih (fun g' hg' => hok g' (by simp [hg'])) hd.2 hf' h3 hx
      refine ⟨h1, .inr ?_⟩
      rcases h2 with rfl | ⟨g', hg', hm⟩
      · exact ⟨g, by simp, by omega, by simp only [Hole.stop]; omega⟩
      · exact ⟨g', by simp [hg'], hm⟩

/-- **A store outside the holes keeps `HolesAt`**, its first `next` word moved from `f` to `f'`. -/
theorem holesAt_frame' {f f' : Nat} {hs : List Hole} (hok : ∀ g ∈ hs, 16 ≤ g.size) (h : HolesAt mem 0 8 f hs)
    (hf : mem' f' = mem f) (hk : ∀ x, (∃ g ∈ hs, g.Mem x) → mem' x = mem x) : HolesAt mem' 0 8 f' hs := by
  induction hs generalizing f f' with
  | nil => show mem' f' = 0; rw [hf]; exact h
  | cons g t ih =>
    have hg := hok g (by simp)
    refine ⟨by rw [hf]; exact h.1,
      by rw [hk _ ⟨g, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩]; exact h.2.1,
      ih (fun g' hg' => hok g' (by simp [hg'])) h.2.2
        (hk _ ⟨g, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩)
        fun x ⟨g', hg', hm⟩ => hk x ⟨g', by simp [hg'], hm⟩⟩

/-- **A store outside the holes and `f` keeps `HolesAt`.** -/
theorem holesAt_frame {f : Nat} {hs : List Hole} (hok : ∀ g ∈ hs, 16 ≤ g.size) (h : HolesAt mem 0 8 f hs)
    (hk : ∀ x, (x = f ∨ ∃ g ∈ hs, g.Mem x) → mem' x = mem x) : HolesAt mem' 0 8 f hs :=
  holesAt_frame' hok h (hk f (.inl rfl)) fun x hx => hk x (.inr hx)

/-! ## `firstFit` past a prefix -/

theorem firstFit_append {S al : Nat} {pre hs : List Hole} (h : firstFit pre S al = none) :
    firstFit (pre ++ hs) S al = (firstFit hs S al).map fun r => (r.1, pre ++ r.2) := by
  induction pre with
  | nil => simp
  | cons g t ih =>
    simp only [List.cons_append, firstFit] at h ⊢
    split at h
    · exact absurd h (by simp)
    · simp only [Option.map_eq_none_iff] at h
      rw [ih h, Option.map_map]
      rfl

theorem firstFit_snoc {S al : Nat} {pre : List Hole} {g : Hole} (h : firstFit pre S al = none)
    (hg : splitHole g S al = none) : firstFit (pre ++ [g]) S al = none := by
  rw [firstFit_append h]
  simp [firstFit, hg]

theorem firstFit_none_of_lt {S al : Nat} {hs : List Hole} (h : ∀ g ∈ hs, g.size < S) : firstFit hs S al = none := by
  induction hs with
  | nil => rfl
  | cons g t ih =>
    have hg : splitHole g S al = none := by simp [splitHole, h g (by simp)]
    simp only [firstFit, hg, ih fun g' hg' => h g' (by simp [hg']), Option.map_none]

/-- **`splitHole` of an aligned hole** for an 8-aligned size: the hole's front, the whole of it or with a back
hole behind the block. -/
theorem splitHole_aligned {S al : Nat} {g : Hole} (ha : g.addr % al = 0) (h8 : g.addr % 8 = 0) (hS : S % 8 = 0) :
    splitHole g S al =
      if g.size < S then none
      else if g.size = S then some (g.addr, [])
      else if g.addr + S + 16 ≤ g.stop then some (g.addr, [⟨g.addr + S, g.stop - (g.addr + S)⟩])
      else none := by
  have hal : alignUp (g.addr + S) 8 = g.addr + S := alignUp_eight (by omega)
  simp only [splitHole, ha, ite_true, List.nil_append, hal, minSize, Hole.stop]
  by_cases h1 : g.size < S
  · simp [h1]
  · simp only [h1, ite_false]
    have : ¬ g.addr + g.size < g.addr + S := by omega
    simp only [this, ite_false]
    by_cases h2 : g.size = S
    · simp [h2]
    · have : ¬ g.addr + g.size - (g.addr + S) = 0 := by omega
      simp only [h2, this, ite_false]
      rfl

end Rv64mc.ProofF.Alloc.AllocateFirstFit
