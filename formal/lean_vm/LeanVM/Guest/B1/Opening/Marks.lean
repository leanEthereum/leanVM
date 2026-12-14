/-
  LeanVM.Guest.B1.Opening.Marks

  A level's marks cover its queries: the opened positions' queries and the repeats are all of
  them, so every query's fold is the fold of the opening at its position.
-/

module

public import LeanVM.Guest.B1.Common.Basic
public import LeanVM.Guest.QueryRecord
public import LeanVM.Protocol.OpenWithHash
import LeanVM.Guest.Value.Bits
import Mathlib.Data.List.GetD

/-!
# The marks of a level's queries

A level of `n` queries keeps query `s`'s cells at `Q·g^s`: its position at offset `0`, its mark at
`qMark`, its row's fold at `qFold`. `opening_queries` opens `D` positions, strictly increasing, and
marks the query of each `1` (`open_query`). `level_repeats` then runs `R` repeats, `g^D·g^R = g^n`:
repeat `d` names a query `r` and a query `o` marked `1`, marks `r` with `g^(d+1)`, and equates
their positions and their folds (`RepeatHolds`). A cell holds one word, so:

* `marks_cover`: `D` distinct slots holding one mark and `R` slots holding pairwise distinct other
  marks are `D + R` slots among `n`; when `n ≤ D + R` every slot is one of them. `slots_le`:
  `D ≤ n`.
* `level_cover`: every query has the position and the fold of an opened one. The query a repeat
  names is marked `1`, so it is no repeat: it is an opened one.
* `level_marks`: every query's mark is `1` or a repeat's, and a repeat's mark is one query's only
  (`LevelMarks`); `opened_of_mark`: a query marked `1` is an opened one.
* `level_folds`: the opened positions are the level's distinct positions, ascending
  (`distinctPositions`), and every query's fold cell holds the fold of the opening at its position.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-! ## Counting -/

/-- `D` distinct slots below `n` are at most `n`. -/
theorem slots_le {n D : ℕ} {o : ℕ → ℕ} (ho : ∀ j < D, o j < n)
    (hinj : ∀ j < D, ∀ j' < D, o j = o j' → j = j') : D ≤ n := by
  have hcard : ((Finset.range D).image o).card = D := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro j hj j' hj' h
    exact hinj j (Finset.mem_range.mp hj) j' (Finset.mem_range.mp hj') h
  have hsub : (Finset.range D).image o ⊆ Finset.range n := fun s hs ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
    exact Finset.mem_range.mpr (ho j (Finset.mem_range.mp hj))
  simpa [hcard] using Finset.card_le_card hsub

/-- **The marks cover the slots.** Each slot holds at most one mark (`huniq`). The `D` distinct
slots `o j` hold `one`, and the `R` slots `r d` hold the marks `c d`, pairwise distinct and none
`one`, all below `n ≤ D + R`. Then every slot below `n` is an `o j` or an `r d`. -/
theorem marks_cover {M : Type} {Holds : ℕ → M → Prop}
    (huniq : ∀ {s a b}, Holds s a → Holds s b → a = b) {n D R : ℕ} {o r : ℕ → ℕ} {one : M}
    {c : ℕ → M} (ho : ∀ j < D, o j < n ∧ Holds (o j) one)
    (hoinj : ∀ j < D, ∀ j' < D, o j = o j' → j = j')
    (hr : ∀ d < R, r d < n ∧ Holds (r d) (c d)) (hc : ∀ d < R, c d ≠ one)
    (hcinj : ∀ d < R, ∀ d' < R, c d = c d' → d = d') (hn : n ≤ D + R) :
    ∀ s < n, (∃ j < D, o j = s) ∨ ∃ d < R, r d = s := by
  have hA : ((Finset.range D).image o).card = D := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro j hj j' hj' h
    exact hoinj j (Finset.mem_range.mp hj) j' (Finset.mem_range.mp hj') h
  have hB : ((Finset.range R).image r).card = R := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro d hd d' hd' h
    have hd := Finset.mem_range.mp hd
    have hd' := Finset.mem_range.mp hd'
    have h2 : Holds (r d) (c d') := by rw [h]; exact (hr d' hd').2
    exact hcinj d hd d' hd' (huniq (hr d hd).2 h2)
  have hAB : Disjoint ((Finset.range D).image o) ((Finset.range R).image r) := by
    rw [Finset.disjoint_left]
    intro s hsA hsB
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hsA
    obtain ⟨d, hd, hds⟩ := Finset.mem_image.mp hsB
    have hd := Finset.mem_range.mp hd
    have h2 : Holds (r d) one := by rw [hds]; exact (ho j (Finset.mem_range.mp hj)).2
    exact hc d hd (huniq (hr d hd).2 h2)
  have hsub : (Finset.range D).image o ∪ (Finset.range R).image r ⊆ Finset.range n := fun s hs ↦ by
    rcases Finset.mem_union.mp hs with h | h
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_range.mpr (ho j (Finset.mem_range.mp hj)).1
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_range.mpr (hr d (Finset.mem_range.mp hd)).1
  have heq := Finset.eq_of_subset_of_card_le hsub
    (by rw [Finset.card_range, Finset.card_union_of_disjoint hAB, hA, hB]; exact hn)
  intro s hs
  have hmem : s ∈ (Finset.range D).image o ∪ (Finset.range R).image r := by
    rw [heq]; exact Finset.mem_range.mpr hs
  rcases Finset.mem_union.mp hmem with h | h
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
    exact Or.inl ⟨j, Finset.mem_range.mp hj, rfl⟩
  · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h
    exact Or.inr ⟨d, Finset.mem_range.mp hd, rfl⟩

/-! ## A level's queries -/

/-- **Repeat `d`** of a level's `n` queries at `Q` (an iteration of `level_repeats`): a query `r`
marked `g^(d+1)` and a query `o` marked `1`, with one position and one fold. -/
def RepeatHolds (rd : Reader) (Q : E) (n d : ℕ) : Prop :=
  ∃ r < n, ∃ o < n, LoadHolds rd Q (qMark + o) 1 ∧ LoadHolds rd Q (qMark + r) (gen ^ (d + 1)) ∧
    (∃ x, LoadHolds rd Q o x ∧ LoadHolds rd Q r x) ∧
    ∃ f, LoadHolds rd Q (qFold + o) f ∧ LoadHolds rd Q (qFold + r) f

/-- A repeat's mark is not an opened query's. -/
theorem repeat_mark_ne_one {R d : ℕ} (hR : R < ordG) (hd : d < R) : gen ^ (d + 1) ≠ 1 := fun h ↦ by
  have hR' : R < 2 ^ 64 - 1 := hR
  have := (gen_pow_eq_one_iff (a := d + 1) (by omega)).mp h
  omega

/-- **The queries are the opened ones and the repeats'.** With `D` distinct queries `slot j`
marked `1` and `R` queries `r d` marked `g^(d+1)`, `n ≤ D + R`: each query below `n` is a `slot j`
or an `r d`. -/
theorem level_split {rd : Reader} {Q : E} {n D R : ℕ} (hR : R < ordG) {slot r : ℕ → ℕ}
    (hslot : ∀ j < D, slot j < n ∧ LoadHolds rd Q (qMark + slot j) 1)
    (hinj : ∀ j < D, ∀ j' < D, slot j = slot j' → j = j')
    (hr : ∀ d < R, r d < n ∧ LoadHolds rd Q (qMark + r d) (gen ^ (d + 1))) (hn : n ≤ D + R) :
    ∀ s < n, (∃ j < D, slot j = s) ∨ ∃ d < R, r d = s :=
  have hR' : R < 2 ^ 64 - 1 := hR
  marks_cover (Holds := fun s m ↦ LoadHolds rd Q (qMark + s) m)
    (fun h h' ↦ loadHolds_unique h h') hslot hinj (c := fun d ↦ gen ^ (d + 1)) hr
    (fun _ hd ↦ repeat_mark_ne_one hR hd)
    (fun d hd d' hd' h ↦ by have := gen_pow_inj (by omega) (by omega) h; omega) hn

/-- **Every query is an opened one's.** With `D` distinct queries `slot j` marked `1` and `R`
repeats, `n ≤ D + R`: each query below `n` holds the position and the fold of some `slot j`. -/
theorem level_cover {rd : Reader} {Q : E} {n D R : ℕ} (hR : R < ordG) {slot : ℕ → ℕ}
    (hslot : ∀ j < D, slot j < n ∧ LoadHolds rd Q (qMark + slot j) 1)
    (hinj : ∀ j < D, ∀ j' < D, slot j = slot j' → j = j')
    (hrep : ∀ d < R, RepeatHolds rd Q n d) (hn : n ≤ D + R) :
    ∀ s < n, ∃ j < D, (∀ x, LoadHolds rd Q (slot j) x → LoadHolds rd Q s x) ∧
      ∀ f, LoadHolds rd Q (qFold + slot j) f → LoadHolds rd Q (qFold + s) f := by
  choose! r hrn o hon hone hmark hpos hfold using hrep
  have hne : ∀ d < R, gen ^ (d + 1) ≠ 1 := fun d hd ↦ repeat_mark_ne_one hR hd
  have cov := level_split hR hslot hinj (fun d hd ↦ ⟨hrn d hd, hmark d hd⟩) hn
  -- the query a repeat names is marked `1`: it is an opened one
  have hopen : ∀ d < R, ∃ j < D, slot j = o d := fun d hd ↦ by
    rcases cov (o d) (hon d hd) with h | ⟨d', hd', h⟩
    · exact h
    · have h1 : LoadHolds rd Q (qMark + r d') 1 := by rw [h]; exact hone d hd
      exact absurd (loadHolds_unique (hmark d' hd') h1) (hne d' hd')
  intro s hs
  rcases cov s hs with ⟨j, hj, rfl⟩ | ⟨d, hd, rfl⟩
  · exact ⟨j, hj, fun _ h ↦ h, fun _ h ↦ h⟩
  · obtain ⟨j, hj, hjo⟩ := hopen d hd
    obtain ⟨x, hxo, hxr⟩ := hpos d hd
    obtain ⟨f, hfo, hfr⟩ := hfold d hd
    refine ⟨j, hj, fun x' h ↦ ?_, fun f' h ↦ ?_⟩
    · rw [hjo] at h; rw [loadHolds_unique h hxo]; exact hxr
    · rw [hjo] at h; rw [loadHolds_unique h hfo]; exact hfr

/-- **The marks of a level** of `n` queries at `Q` with `R` repeats: every query's mark is `1` or
some repeat's `g^(d+1)`, and a repeat's mark `g^(d+1)` is held by one query only. -/
def LevelMarks (rd : Reader) (Q : E) (n R : ℕ) : Prop :=
  (∀ j < n, LoadHolds rd Q (qMark + j) 1 ∨ ∃ d < R, LoadHolds rd Q (qMark + j) (gen ^ (d + 1))) ∧
    ∀ d < R, ∀ j < n, ∀ j' < n, LoadHolds rd Q (qMark + j) (gen ^ (d + 1)) →
      LoadHolds rd Q (qMark + j') (gen ^ (d + 1)) → j = j'

/-- **A query marked `1` is an opened one**, under `level_cover`'s hypotheses. -/
theorem opened_of_mark {rd : Reader} {Q : E} {n D R : ℕ} (hR : R < ordG) {slot : ℕ → ℕ}
    (hslot : ∀ j < D, slot j < n ∧ LoadHolds rd Q (qMark + slot j) 1)
    (hinj : ∀ j < D, ∀ j' < D, slot j = slot j' → j = j')
    (hrep : ∀ d < R, RepeatHolds rd Q n d) (hn : n ≤ D + R) :
    ∀ s < n, LoadHolds rd Q (qMark + s) 1 → ∃ j < D, slot j = s := by
  choose! r hrn o _ _ hmark _ _ using hrep
  intro s hs h1
  rcases level_split hR hslot hinj (fun d hd ↦ ⟨hrn d hd, hmark d hd⟩) hn s hs with h | ⟨d, hd, rfl⟩
  · exact h
  · exact absurd (loadHolds_unique (hmark d hd) h1) (repeat_mark_ne_one hR hd)

/-- **A level's marks**, under `level_cover`'s hypotheses. -/
theorem level_marks {rd : Reader} {Q : E} {n D R : ℕ} (hR : R < ordG) {slot : ℕ → ℕ}
    (hslot : ∀ j < D, slot j < n ∧ LoadHolds rd Q (qMark + slot j) 1)
    (hinj : ∀ j < D, ∀ j' < D, slot j = slot j' → j = j')
    (hrep : ∀ d < R, RepeatHolds rd Q n d) (hn : n ≤ D + R) : LevelMarks rd Q n R := by
  have hR' : R < 2 ^ 64 - 1 := hR
  choose! r hrn o _ _ hmark _ _ using hrep
  have hne : ∀ d < R, gen ^ (d + 1) ≠ 1 := fun d hd ↦ repeat_mark_ne_one hR hd
  have cov := level_split hR hslot hinj (fun d hd ↦ ⟨hrn d hd, hmark d hd⟩) hn
  unfold LevelMarks
  refine ⟨fun j hj ↦ ?_, fun d hd j hj j' hj' h h' ↦ ?_⟩
  · rcases cov j hj with ⟨k, hk, rfl⟩ | ⟨d, hd, rfl⟩
    · exact Or.inl (hslot k hk).2
    · exact Or.inr ⟨d, hd, hmark d hd⟩
  · -- a query marked `g^(d+1)` is repeat `d`'s
    have key : ∀ i < n, LoadHolds rd Q (qMark + i) (gen ^ (d + 1)) → i = r d := fun i hi hm ↦ by
      rcases cov i hi with ⟨k, hk, rfl⟩ | ⟨d1, hd1, rfl⟩
      · exact absurd (loadHolds_unique hm (hslot k hk).2) (hne d hd)
      · have e := gen_pow_inj (by omega) (by omega) (loadHolds_unique hm (hmark d1 hd1))
        rw [show d1 = d by omega]
    rw [key j hj h, key j' hj' h']

/-- **A level's folds.** The level samples the positions `qs`, query `s`'s at `Q[s]`. It opens the
positions `ps`, strictly increasing, the `j`-th as query `slot j`'s, which it marks `1` and whose
fold cell holds `F j`; and it runs `R` repeats, `n ≤ D + R`. Then `ps` are the distinct positions
of `qs`, ascending, and every query's fold cell holds the fold of the opening at its position. -/
theorem level_folds {rd : Reader} {Q : E} {n D R : ℕ} (hR : R < ordG) {slot : ℕ → ℕ}
    {qs ps : List ℕ} {F : ℕ → E} (hqs : qs.length = n) (hq64 : ∀ q ∈ qs, q < 2 ^ 64)
    (hq : ∀ s < n, LoadHolds rd Q s (eOfNat (qs.getD s 0)))
    (hps : ps.length = D) (hinc : ps.Pairwise (· < ·)) (hp64 : ∀ p ∈ ps, p < 2 ^ 64)
    (hslot : ∀ j < D, slot j < n ∧ LoadHolds rd Q (qMark + slot j) 1 ∧
      LoadHolds rd Q (slot j) (eOfNat (ps.getD j 0)) ∧ LoadHolds rd Q (qFold + slot j) (F j))
    (hrep : ∀ d < R, RepeatHolds rd Q n d) (hn : n ≤ D + R) :
    ps = distinctPositions qs ∧
      ∀ s < n, ∃ j < D, ps.getD j 0 = qs.getD s 0 ∧ LoadHolds rd Q (qFold + s) (F j) := by
  have hqmem : ∀ s < n, qs.getD s 0 ∈ qs := fun s hs ↦ by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have hpmem : ∀ j < D, ps.getD j 0 ∈ ps := fun j hj ↦ by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  -- an opened position is its query's
  have hpq : ∀ j < D, ps.getD j 0 = qs.getD (slot j) 0 := fun j hj ↦
    eOfNat_inj (hp64 _ (hpmem j hj)) (hq64 _ (hqmem _ (hslot j hj).1))
      (loadHolds_unique (hslot j hj).2.2.1 (hq _ (hslot j hj).1))
  have hinj : ∀ j < D, ∀ j' < D, slot j = slot j' → j = j' := fun j hj j' hj' h ↦ by
    have e : ps.getD j 0 = ps.getD j' 0 := by rw [hpq j hj, hpq j' hj', h]
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at e
    have hnd : ps.Nodup := hinc.imp fun h ↦ Nat.ne_of_lt h
    exact hnd.getElem_inj_iff.mp e
  have cov := level_cover hR (fun j hj ↦ ⟨(hslot j hj).1, (hslot j hj).2.1⟩) hinj hrep hn
  have hfold : ∀ s < n, ∃ j < D, ps.getD j 0 = qs.getD s 0 ∧ LoadHolds rd Q (qFold + s) (F j) :=
    fun s hs ↦ by
      obtain ⟨j, hj, hx, hf⟩ := cov s hs
      exact ⟨j, hj, eOfNat_inj (hp64 _ (hpmem j hj)) (hq64 _ (hqmem s hs))
        (loadHolds_unique (hx _ (hslot j hj).2.2.1) (hq s hs)), hf _ (hslot j hj).2.2.2⟩
  refine ⟨hinc.eq_of_mem_iff (distinctPositions_pairwise qs) fun p ↦ ?_, hfold⟩
  rw [mem_distinctPositions]
  constructor
  · intro hp
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    have hj' : j < D := by omega
    rw [← List.getD_eq_getElem _ 0 hj, hpq j hj']
    exact hqmem _ (hslot j hj').1
  · intro hp
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hp
    obtain ⟨j, hj, hjs, -⟩ := hfold s (by omega)
    rw [← List.getD_eq_getElem _ 0 hs, ← hjs]
    exact hpmem j hj

end
end LeanVM.Guest.B1
