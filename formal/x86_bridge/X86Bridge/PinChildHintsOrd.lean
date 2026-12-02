module

public import X86Bridge.PinChildHintsGv
public import X86Bridge.PinStackOffsets

/-!
# `group_order`'s model against a sorted order (C11, C12)

`grpOrd d ms` (`child::group_order`) numbers the members' groups (`gN`: the starts so far, less one), insertion-sorts
the entries by place (`srt`), then counts one group per run (`runs`). `formal/`'s group orders sort the indices by
offset (`mergeSort`), map them to their groups and keep each run once (`runHeads`). Both meet at an order `ord` of the
member indices along which the places increase strictly:

* `srt_sorted`, `srtL_perm`: the insertion sort's entries are sorted by place (`keyE`) and a permutation of the
  members' entries, so where the places are distinct they are `ord`'s (`srtL_eq`);
* `runs_toNat`: `runs` is `runHeads` of the groups;
* `grpOrd_eq`: `grpOrd d ms` is `cnt d` over `runHeads (ord.map (gN ms))`;
* `mergeSort_off`: `formal/`'s sort by an offset increasing strictly along `ord` is `ord`.
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Guest.Prover (runHeads)
open X86.Pilot.GrpOrd (El gtE stopAt insAt srt runs stopAt_le)
open X86.Pilot.NewCall0CModel (grpOrd)
open X86.Pilot.NewCall0XModel (cnt)

/-! ## Places as numbers -/

/-- A place `(a, b)` as one number, ordered as `(usize, usize)` pairs. -/
def keyE (x : El) : Nat := x.1.toNat * 2 ^ 64 + x.2.1.toNat

theorem gtE_iff (x e : El) : gtE x e = true ↔ keyE e < keyE x := by
  have h1 := x.1.isLt
  have h2 := e.1.isLt
  have h3 := x.2.1.isLt
  have h4 := e.2.1.isLt
  unfold gtE keyE
  simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, BitVec.ult_iff_lt, BitVec.lt_def, beq_iff_eq,
    ← BitVec.toNat_inj]
  constructor
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · have : (e.1.toNat + 1) * 2 ^ 64 ≤ x.1.toNat * 2 ^ 64 := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at this
      omega
    · rw [h]; omega
  · intro h
    by_cases e1 : x.1.toNat = e.1.toNat
    · rw [e1] at h; exact .inr ⟨e1, by omega⟩
    · refine .inl ⟨e1, ?_⟩
      by_contra hc
      have : (x.1.toNat + 1) * 2 ^ 64 ≤ e.1.toNat * 2 ^ 64 := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at this
      omega

/-! ## The insertion sort -/

theorem stopAt_gt (f : Nat → El) (e : El) : ∀ j q, stopAt f e j ≤ q → q < j → gtE (f q) e = true
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | j + 1, q, h1, h2 => by
    by_cases g : gtE (f j) e = true
    · rw [X86.Pilot.GrpOrd.stopAt_gt g] at h1
      rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h | rfl
      · exact stopAt_gt f e j q h1 h
      · exact g
    · rw [X86.Pilot.GrpOrd.stopAt_ngt (by simpa using g)] at h1
      omega

theorem stopAt_ngt (f : Nat → El) (e : El) : ∀ j, 0 < stopAt f e j → gtE (f (stopAt f e j - 1)) e = false
  | 0, h => absurd h (by simp [stopAt])
  | j + 1, h => by
    by_cases g : gtE (f j) e = true
    · rw [X86.Pilot.GrpOrd.stopAt_gt g] at h ⊢
      exact stopAt_ngt f e j h
    · rw [X86.Pilot.GrpOrd.stopAt_ngt (by simpa using g)]
      simpa using g

/-- The first `i` entries sorted by place. -/
def SortedF (f : Nat → El) (i : Nat) : Prop := ∀ a b, a < b → b < i → keyE (f a) ≤ keyE (f b)

theorem srt_sorted (el : Nat → El) : ∀ i, SortedF (srt el i) i
  | 0 => fun _ _ _ h => absurd h (Nat.not_lt_zero _)
  | i + 1 => by
    have ih := srt_sorted el i
    have hp := stopAt_le (srt el i) (el i) i
    have hg := stopAt_gt (srt el i) (el i) i
    have hn := stopAt_ngt (srt el i) (el i) i
    intro a b hab hb
    show keyE (insAt (srt el i) (stopAt (srt el i) (el i) i) (el i) a) ≤
      keyE (insAt (srt el i) (stopAt (srt el i) (el i) i) (el i) b)
    generalize stopAt (srt el i) (el i) i = p at hp hg hn
    have hgt : ∀ {q}, p < q → insAt (srt el i) p (el i) q = srt el i (q - 1) := fun {q} h => by
      unfold insAt
      rw [ite_eq_right_iff.mpr (fun h' => absurd h' (by omega)), ite_eq_right_iff.mpr (fun h' => absurd h' (by omega))]
    by_cases ha : a < p
    · have hle : keyE (srt el i a) ≤ keyE (el i) := by
        have h0 : 0 < p := by omega
        have := hn h0
        have h' : ¬ keyE (el i) < keyE (srt el i (p - 1)) := by rw [← gtE_iff]; simp [this]
        rcases Nat.lt_or_ge a (p - 1) with h | h
        · have := ih a (p - 1) h (by omega); omega
        · rw [show a = p - 1 by omega]; omega
      rw [X86.Pilot.GrpOrd.insAt_lt _ ha]
      rcases Nat.lt_trichotomy b p with hb1 | hb1 | hb1
      · rw [X86.Pilot.GrpOrd.insAt_lt _ hb1]; exact ih a b hab (by omega)
      · rw [hb1, X86.Pilot.GrpOrd.insAt_eq]; exact hle
      · rw [hgt hb1]; exact ih a (b - 1) (by omega) (by omega)
    · rcases Nat.lt_or_ge p a with ha2 | ha2
      · rw [hgt ha2, hgt (show p < b by omega)]
        exact ih (a - 1) (b - 1) (by omega) (by omega)
      · rw [show a = p by omega, X86.Pilot.GrpOrd.insAt_eq, hgt (show p < b by omega)]
        have := (gtE_iff _ _).mp (hg (b - 1) (by omega) (by omega))
        omega

/-- The first `i` entries as a list. -/
def srtL (el : Nat → El) (i : Nat) : List El := (List.range i).map (srt el i)

theorem srtL_succ (el : Nat → El) (i : Nat) :
    srtL el (i + 1) = (srtL el i).take (stopAt (srt el i) (el i) i) ++
      el i :: (srtL el i).drop (stopAt (srt el i) (el i) i) := by
  have hp := stopAt_le (srt el i) (el i) i
  unfold srtL
  show (List.range (i + 1)).map (insAt (srt el i) (stopAt (srt el i) (el i) i) (el i)) = _
  generalize stopAt (srt el i) (el i) i = p at hp
  apply List.ext_getElem
  · simp; omega
  · intro q h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range]
    unfold insAt
    by_cases hq : q < p
    · rw [List.getElem_append_left (by simp; omega)]
      simp [hq]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_take, List.length_map, List.length_range, Nat.min_eq_left hp]
      by_cases hq2 : q = p
      · simp [hq2]
      · rw [List.getElem_cons]
        simp only [show ¬q - p = 0 by omega, dite_false, hq, hq2, ite_false, List.getElem_drop, List.getElem_map,
          List.getElem_range]
        congr 1
        omega

theorem srtL_perm (el : Nat → El) : ∀ i, (srtL el i).Perm ((List.range i).map el)
  | 0 => by simp [srtL]
  | i + 1 => by
    rw [srtL_succ, List.range_succ, List.map_append, List.map_singleton]
    refine List.perm_middle.trans ?_
    refine (List.Perm.cons _ ?_).trans (List.perm_append_singleton _ _).symm
    rw [List.take_append_drop]
    exact srtL_perm el i

theorem srtL_pairwise (el : Nat → El) (i : Nat) : (srtL el i).Pairwise fun a b => keyE a ≤ keyE b := by
  rw [List.pairwise_iff_getElem]
  intro a b ha hb hab
  simp only [srtL, List.length_map, List.length_range] at ha hb
  simp only [srtL, List.getElem_map, List.getElem_range]
  exact srt_sorted el i a b hab hb

/-- Along a list where `f` increases strictly, distinct members have distinct values. -/
theorem pw_ne {f : Nat → Nat} : ∀ {l : List Nat}, l.Pairwise (fun i j => f i < f j) → ∀ {i j}, i ∈ l → j ∈ l →
    i ≠ j → f i ≠ f j
  | [], _, _, _, hi, _, _ => absurd hi (List.not_mem_nil)
  | a :: l, h, i, j, hi, hj, e => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp hi with hi1 | hi1 <;> rcases List.mem_cons.mp hj with hj1 | hj1
    · exact absurd (hi1.trans hj1.symm) e
    · rw [hi1]; exact Nat.ne_of_lt (h.1 j hj1)
    · rw [hj1]; exact Nat.ne_of_gt (h.1 i hi1)
    · exact pw_ne h.2 hi1 hj1 e

/-- **The insertion sort's entries** are `ord`'s, where the places increase strictly along `ord`, a permutation of
the indices. -/
theorem srtL_eq (el : Nat → El) (n : Nat) (ord : List Nat) (hperm : ord.Perm (List.range n))
    (hsort : ord.Pairwise fun i j => keyE (el i) < keyE (el j)) : srtL el n = ord.map el := by
  have hd : ∀ i ∈ ord, ∀ j ∈ ord, keyE (el i) = keyE (el j) → el i = el j := by
    intro i hi j hj h
    by_cases e : i = j
    · rw [e]
    · exact absurd h (pw_ne (f := fun i => keyE (el i)) hsort hi hj e)
  apply List.Perm.eq_of_pairwise (le := fun a b => keyE a ≤ keyE b)
  · intro a b ha hb h1 h2
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ((srtL_perm el n).trans (hperm.map el).symm |>.subset ha)
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
    exact hd i hi j hj (by omega)
  · exact srtL_pairwise el n
  · exact List.pairwise_map.mpr (hsort.imp Nat.le_of_lt)
  · exact (srtL_perm el n).trans (hperm.map el).symm

/-! ## The runs -/

theorem runHeads_snoc (x : Nat) : ∀ l : List Nat,
    runHeads (l ++ [x]) = if l.getLast? = some x then runHeads l else runHeads l ++ [x]
  | [] => by simp [runHeads]
  | [a] => by
    by_cases h : a = x
    · subst h; simp [runHeads]
    · simp [runHeads, h]
  | a :: b :: l => by
    have ih := runHeads_snoc x (b :: l)
    rw [List.cons_append, List.cons_append, runHeads, ← List.cons_append, ih]
    simp only [List.getLast?_cons_cons]
    by_cases h : a = b
    · simp only [h, ite_true, runHeads]
    · simp only [h, ite_false, runHeads]
      split <;> simp

/-- **`runs` is `runHeads`** of the entries' groups. -/
theorem runs_toNat (f : Nat → El) : ∀ i,
    (runs f i).map BitVec.toNat = runHeads ((List.range i).map fun q => (f q).2.2.toNat)
  | 0 => by simp [runs, runHeads]
  | i + 1 => by
    rw [X86.Pilot.GrpOrd.runs_eq, List.range_succ, List.map_append, List.map_singleton, runHeads_snoc,
      ← runs_toNat f i]
    have hl : ((List.range i).map fun q => (f q).2.2.toNat).getLast? =
        if i = 0 then none else some (f (i - 1)).2.2.toNat := by
      rcases i with _ | i
      · simp
      · simp [List.getLast?_eq_getElem?]
    rw [hl]
    by_cases h0 : i = 0
    · simp [h0]
    · simp only [h0, ite_false, ne_eq, not_false_eq_true, true_and, Option.some.injEq, BitVec.toNat_inj]
      split <;> simp

/-! ## `group_order` -/

/-- A member's group: the starts among the members up to it, less one. -/
def gN (ms : List ((BitVec 64 × BitVec 64) × Bool)) (j : Nat) : Nat := ((ms.take (j + 1)).filter (·.2)).length - 1

/-- `group_order`'s entries. -/
def elOf (ms : List ((BitVec 64 × BitVec 64) × Bool)) (j : Nat) : El :=
  ((ms.getD j ((0, 0), false)).1.1, (ms.getD j ((0, 0), false)).1.2,
    BitVec.ofNat 64 (((List.range ms.length).map (gN ms)).getD j 0))

theorem gN_lt (ms : List ((BitVec 64 × BitVec 64) × Bool)) (j : Nat) : gN ms j ≤ ms.length := by
  unfold gN
  have := List.length_filter_le (·.2) (ms.take (j + 1))
  simp only [List.length_take] at this
  omega

/-- **`group_order`'s model** over an order `ord` of the members along which their places increase strictly. -/
theorem grpOrd_eq (hV : X86.XHostV) (d : DataMem) (ms : List ((BitVec 64 × BitVec 64) × Bool)) (hn : ms.length < 2 ^ 64)
    (ord : List Nat) (hperm : ord.Perm (List.range ms.length))
    (hsort : ord.Pairwise fun i j => keyE (elOf ms i) < keyE (elOf ms j)) :
    grpOrd d ms = (runHeads (ord.map (gN ms))).map (cnt d) := by
  have e1 : grpOrd d ms = ((runs (srt (elOf ms) ms.length) ms.length).map BitVec.toNat).map (cnt d) := by
    rw [List.map_map]; rfl
  rw [e1, runs_toNat]
  congr 2
  have e2 : (List.range ms.length).map (fun q => (srt (elOf ms) ms.length q).2.2.toNat) =
      (srtL (elOf ms) ms.length).map fun x => x.2.2.toNat := by
    simp [srtL]
  rw [e2, srtL_eq (elOf ms) ms.length ord hperm hsort, List.map_map]
  refine List.map_congr_left fun j hj => ?_
  have hj' := List.mem_range.mp (hperm.subset hj)
  have := gN_lt ms j
  simp [elOf, List.getD_eq_getElem?_getD, hj']
  omega

/-! ## `formal/`'s sort by offset -/

/-- **`formal/`'s sort by an offset** increasing strictly along `ord`, a permutation of the indices, is `ord`. -/
theorem mergeSort_off (n : Nat) (off : Nat → Nat) (ord : List Nat) (hperm : ord.Perm (List.range n))
    (hsort : ord.Pairwise fun i j => off i < off j) :
    (List.range n).mergeSort (fun i j => decide (off i ≤ off j)) = ord := by
  apply List.Perm.eq_of_pairwise (le := fun i j => decide (off i ≤ off j) = true)
  · intro a b ha hb h1 h2
    simp only [decide_eq_true_eq] at h1 h2
    have ha' := hperm.symm.subset ((List.mergeSort_perm _ _).subset ha)
    by_contra e
    exact pw_ne hsort ha' hb e (by omega)
  · exact List.pairwise_mergeSort (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _
  · exact hsort.imp fun h => by simp only [decide_eq_true_eq]; omega
  · exact (List.mergeSort_perm _ _).trans hperm.symm

end X86Bridge.Pin

end
