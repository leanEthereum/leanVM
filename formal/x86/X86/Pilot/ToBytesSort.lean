module

public import X86.Pilot.ToBytesDefs

/-!
# `write_phase`'s distinct paths: insertion by binary search is a stable sort then `dedup_by_key`

The binary builds `distinct` (`crates/verifier/src/wire.rs`, `write_phase`) by inserting each path, in order, at the
position `binary_search_by_key` returns, unless a path with its position is there; the contract states it as
`dedupByKey Path.idx (paths.mergeSort ...)`. Over indices with a key: `insOne` (the insertion), `distinctOf` (all of
them), `distinct_eq` (the two agree), `distinct_paths` (over paths). `bsLoop`: `binary_search_by`'s loop as the binary
runs it; `bs_found`, `bs_pos`: on a strictly increasing array it finds a key present and otherwise returns the number
of keys below.
-/

namespace X86.Pilot.ToBytesSort

open X86.Pilot.ToBytes (dedupByKey Path)
open scoped List

@[expose] public section

/-! ## The insertion -/

/-- Insert `j` unless a member has its key: after the members with a smaller key. -/
def insOne (key : Nat → Nat) (l : List Nat) (j : Nat) : List Nat :=
  if l.any (fun x => key x == key j) then l
  else l.takeWhile (fun x => decide (key x < key j)) ++ j :: l.dropWhile (fun x => decide (key x < key j))

/-- The first index of each key below `n`, by insertion. -/
def distinctOf (key : Nat → Nat) (n : Nat) : List Nat := (List.range n).foldl (insOne key) []

/-- `x` is the first index below `n` with its key. -/
def First (key : Nat → Nat) (n x : Nat) : Prop := x < n ∧ ∀ y < x, key y ≠ key x

/-- Strictly increasing by key. -/
abbrev Inc (key : Nat → Nat) (l : List Nat) : Prop := l.Pairwise fun a b => key a < key b

variable {key : Nat → Nat}

theorem distinctOf_succ (n : Nat) : distinctOf key (n + 1) = insOne key (distinctOf key n) n := by
  simp only [distinctOf, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Two lists increasing by key with the same members are equal. -/
theorem eq_of_inc :
    ∀ {l₁ l₂ : List Nat}, Inc key l₁ → Inc key l₂ → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => absurd ((h b).mpr (by simp)) (by simp)
  | a :: _, [], _, _, h => absurd ((h a).mp (by simp)) (by simp)
  | a :: t₁, b :: t₂, h₁, h₂, h => by
    unfold Inc at h₁ h₂
    rw [List.pairwise_cons] at h₁ h₂
    have hab : a = b := by
      rcases List.mem_cons.mp ((h a).mp (by simp)) with e | ha
      · exact e
      · rcases List.mem_cons.mp ((h b).mpr (by simp)) with e | hb
        · exact e.symm
        · have := h₁.1 b hb
          have := h₂.1 a ha
          omega
    subst hab
    rw [eq_of_inc h₁.2 h₂.2 fun x => ⟨fun hx => ?_, fun hx => ?_⟩]
    · rcases List.mem_cons.mp ((h x).mp (List.mem_cons_of_mem _ hx)) with e | e
      · subst e
        have := h₁.1 _ hx
        omega
      · exact e
    · rcases List.mem_cons.mp ((h x).mpr (List.mem_cons_of_mem _ hx)) with e | e
      · subst e
        have := h₂.1 _ hx
        omega
      · exact e

/-- A key below `n` has its first index among the members. -/
theorem first_rep {D : List Nat} {n : Nat} (hM : ∀ x, x ∈ D ↔ First key n x) :
    ∀ y, y < n → ∀ v, key y = v → ∃ z ∈ D, key z = v := by
  intro y
  induction y using Nat.strongRecOn with
  | ind y ih =>
    intro hy v hv
    refine Classical.byContradiction fun hno => ?_
    have hF : First key n y := ⟨hy, fun y' hy' he => hno (ih y' hy' (by omega) v (he.trans hv))⟩
    exact hno ⟨y, (hM y).mpr hF, hv⟩

theorem mem_takeWhile {p : Nat → Bool} {l : List Nat} {x : Nat} (h : x ∈ l.takeWhile p) : p x = true :=
  List.all_eq_true.mp List.all_takeWhile x h

/-- After `dropWhile` of the keys below `v` and none equal to it: every key above `v`. -/
theorem dropWhile_gt {l : List Nat} {v : Nat} (hl : Inc key l) (hne : ∀ x ∈ l, key x ≠ v) :
    ∀ b ∈ l.dropWhile (fun x => decide (key x < v)), v < key b := by
  induction l with
  | nil => simp
  | cons c r ih =>
    unfold Inc at hl
    rw [List.pairwise_cons] at hl
    by_cases hc : key c < v
    · rw [List.dropWhile_cons_of_pos (by simpa using hc)]
      exact ih hl.2 fun x hx => hne x (List.mem_cons_of_mem _ hx)
    · rw [List.dropWhile_cons_of_neg (by simpa using hc)]
      have hcv : v < key c := by have := hne c (by simp); omega
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hcv
      · have := hl.1 b hb
        omega

/-- **The insertion's invariant**: increasing by key, the members the first index of each key. -/
theorem ins_spec (n : Nat) : Inc key (distinctOf key n) ∧ ∀ x, x ∈ distinctOf key n ↔ First key n x := by
  induction n with
  | zero =>
    exact ⟨List.Pairwise.nil, fun x => ⟨fun h => by simp [distinctOf] at h, fun h => absurd h.1 (by omega)⟩⟩
  | succ n ih =>
    obtain ⟨hP, hM⟩ := ih
    rw [distinctOf_succ]
    unfold insOne
    by_cases ha : (distinctOf key n).any (fun x => key x == key n) = true
    · simp only [ha, ↓reduceIte]
      obtain ⟨z, hz, hzk⟩ := List.any_eq_true.mp ha
      have hzk' : key z = key n := by simpa using hzk
      have hzF := (hM z).mp hz
      refine ⟨hP, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
      · have hF := (hM x).mp hx
        exact ⟨by have := hF.1; omega, hF.2⟩
      · have hxn : x < n := by
          refine Nat.lt_of_le_of_ne (by have := hx.1; omega) fun e => ?_
          subst e
          exact hx.2 z hzF.1 hzk'
        exact (hM x).mpr ⟨hxn, hx.2⟩
    · simp only [ha, ↓reduceIte, Bool.false_eq_true]
      have hne : ∀ x ∈ distinctOf key n, key x ≠ key n := fun x hx e =>
        ha (List.any_eq_true.mpr ⟨x, hx, by simpa using e⟩)
      have hfirst : ∀ y < n, key y ≠ key n := fun y hy e => by
        obtain ⟨z, hz, hzk⟩ := first_rep hM y hy (key n) e
        exact hne z hz hzk
      have hsplit := List.takeWhile_append_dropWhile (p := fun x => decide (key x < key n))
        (l := distinctOf key n)
      have hgt := dropWhile_gt hP hne
      refine ⟨?_, fun x => ?_⟩
      · unfold Inc at hP ⊢
        rw [← hsplit, List.pairwise_append] at hP
        refine List.pairwise_append.mpr ⟨hP.1, List.pairwise_cons.mpr ⟨hgt, hP.2.1⟩, fun a ha' b hb => ?_⟩
        rcases List.mem_cons.mp hb with rfl | hb
        · simpa using mem_takeWhile ha'
        · exact hP.2.2 a ha' b hb
      · have hmem : x ∈ distinctOf key n ↔ x ∈ (distinctOf key n).takeWhile (fun x => decide (key x < key n)) ∨
            x ∈ (distinctOf key n).dropWhile (fun x => decide (key x < key n)) := by
          rw [← List.mem_append, hsplit]
        rw [List.mem_append, List.mem_cons]
        constructor
        · rintro (h | rfl | h)
          · have := (hM x).mp (hmem.mpr (.inl h))
            exact ⟨by have := this.1; omega, this.2⟩
          · exact ⟨by omega, hfirst⟩
          · have := (hM x).mp (hmem.mpr (.inr h))
            exact ⟨by have := this.1; omega, this.2⟩
        · intro hx
          by_cases hxn : x = n
          · exact .inr (.inl hxn)
          · rcases hmem.mp ((hM x).mpr ⟨by have := hx.1; omega, hx.2⟩) with h | h
            · exact .inl h
            · exact .inr (.inr h)

/-! ## `dedup_by_key` -/

/-- `dedupByKey` keeps the head and drops its run. -/
theorem dedup_cons {α β : Type} [DecidableEq β] (f : α → β) :
    ∀ (a : α) (rest : List α),
      dedupByKey f (a :: rest) = a :: dedupByKey f (rest.dropWhile fun x => decide (f x = f a))
  | a, [] => rfl
  | a, b :: r => by
    show (match dedupByKey f (b :: r) with
      | [] => [a]
      | c :: kept => if f a = f c then a :: kept else a :: c :: kept) = _
    rw [dedup_cons f b r]
    simp only
    by_cases h : f a = f b
    · rw [List.dropWhile_cons_of_pos (by simpa using h.symm)]
      simp only [eq_true h, ↓reduceIte]
      have e : (fun x => decide (f x = f a)) = (fun x => decide (f x = f b)) := by funext x; rw [h]
      rw [e]
    · rw [List.dropWhile_cons_of_neg (by simpa using Ne.symm h), dedup_cons f b r]
      simp only [eq_false h, ↓reduceIte]

/-- After `dropWhile` of the run of `a`'s key in a list sorted by key: every key above. -/
theorem dropWhile_run {l : List Nat} {a : Nat} (hl : l.Pairwise fun a b => key a ≤ key b)
    (ha : ∀ b ∈ l, key a ≤ key b) : ∀ b ∈ l.dropWhile (fun x => decide (key x = key a)), key a < key b := by
  induction l with
  | nil => simp
  | cons c r ih =>
    rw [List.pairwise_cons] at hl
    by_cases hc : key c = key a
    · rw [List.dropWhile_cons_of_pos (by simpa using hc)]
      exact ih hl.2 fun x hx => ha x (List.mem_cons_of_mem _ hx)
    · rw [List.dropWhile_cons_of_neg (by simpa using hc)]
      have hac : key a < key c := by have := ha c (by simp); omega
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hac
      · have := hl.1 b hb
        omega

/-- **`dedupByKey` of a list sorted by key**: increasing by key; a member is an element no earlier element shares
its key with. -/
theorem dedup_sorted : ∀ (n : Nat) (L : List Nat), L.length ≤ n → L.Pairwise (fun a b => key a ≤ key b) →
    Inc key (dedupByKey key L) ∧
      ∀ x, x ∈ dedupByKey key L ↔ ∃ L₁ L₂, L = L₁ ++ x :: L₂ ∧ ∀ y ∈ L₁, key y ≠ key x
  | _, [], _, _ => ⟨List.Pairwise.nil, fun x =>
    ⟨fun h => by simp [dedupByKey] at h, fun ⟨L₁, L₂, h, _⟩ => by
      cases L₁ <;> simp at h⟩⟩
  | 0, _ :: _, hn, _ => absurd hn (by simp)
  | n + 1, a :: rest, hn, hL => by
    rw [List.pairwise_cons] at hL
    have hdw := dropWhile_run hL.2 hL.1
    have hlen : (rest.dropWhile fun x => decide (key x = key a)).length ≤ n := by
      have := (List.dropWhile_sublist (fun x => decide (key x = key a)) (l := rest)).length_le
      simp at hn
      omega
    obtain ⟨ihP, ihM⟩ := dedup_sorted n _ hlen (hL.2.sublist (List.dropWhile_sublist _))
    rw [dedup_cons]
    refine ⟨List.pairwise_cons.mpr ⟨fun b hb => ?_, ihP⟩, fun x => ?_⟩
    · obtain ⟨L₁, L₂, h, -⟩ := (ihM b).mp hb
      exact hdw b (by rw [h]; simp)
    · rw [List.mem_cons]
      constructor
      · rintro (rfl | hx)
        · exact ⟨[], rest, rfl, by simp⟩
        · obtain ⟨M₁, M₂, h, hk⟩ := (ihM x).mp hx
          have hxa : key a < key x := hdw x (by rw [h]; simp)
          have hsplit := List.takeWhile_append_dropWhile (p := fun x => decide (key x = key a)) (l := rest)
          refine ⟨a :: (rest.takeWhile fun x => decide (key x = key a)) ++ M₁, M₂, ?_, fun y hy => ?_⟩
          · have e : rest = (rest.takeWhile fun x => decide (key x = key a)) ++ (M₁ ++ x :: M₂) := by
              rw [← h]
              exact hsplit.symm
            simp only [List.cons_append, List.append_assoc, List.cons.injEq, true_and]
            exact e
          · rw [List.cons_append, List.mem_cons, List.mem_append] at hy
            rcases hy with rfl | hy | hy
            · omega
            · have := mem_takeWhile hy
              simp only [decide_eq_true_eq] at this
              omega
            · exact hk y hy
      · rintro ⟨L₁, L₂, h, hk⟩
        cases L₁ with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at h
          exact .inl h.1.symm
        | cons c L₁ =>
          simp only [List.cons_append, List.cons.injEq] at h
          obtain ⟨h1, h2⟩ := h
          subst h2
          subst h1
          refine .inr ((ihM x).mpr ?_)
          have hxa : ¬ (decide (key x = key a) = true) := by
            simpa using fun e => hk a (by simp) e.symm
          have hd : (x :: L₂).dropWhile (fun x => decide (key x = key a)) = x :: L₂ :=
            List.dropWhile_cons_of_neg hxa
          rw [List.dropWhile_append, hd]
          split
          · exact ⟨[], L₂, rfl, by simp⟩
          · refine ⟨L₁.dropWhile fun x => decide (key x = key a), L₂, rfl, fun y hy => ?_⟩
            exact hk y (List.mem_cons_of_mem _ (List.dropWhile_subset _ hy))

/-! ## The stable sort's first index of each key -/

/-- A pair in order in `L₁ ++ x :: L₂`, `x` once: `[y, x]` puts `y` in `L₁`. -/
theorem pair_left {L₁ L₂ : List Nat} {x y : Nat} (hnd : (L₁ ++ x :: L₂).Nodup)
    (h : [y, x] <+ L₁ ++ x :: L₂) :
    y ∈ L₁ := by
  rw [List.nodup_append] at hnd
  have hx2 : x ∉ L₂ := fun hx => (List.nodup_cons.mp hnd.2.1).1 hx
  have hx1 : x ∉ L₁ := fun hx => hnd.2.2 x hx x (by simp) rfl
  obtain ⟨l₁, l₂, e, h1, h2⟩ := List.sublist_append_iff.mp h
  match l₁, e with
  | [], e =>
    simp only [List.nil_append] at e
    subst e
    rcases List.sublist_cons_iff.mp h2 with h2 | ⟨r, hr, h2⟩
    · exact absurd (h2.subset (by simp : x ∈ [y, x])) hx2
    · simp only [List.cons.injEq] at hr
      rw [← hr.2] at h2
      exact absurd (h2.subset (by simp : x ∈ [x])) hx2
  | [a], e =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
    rw [e.1]
    exact h1.subset (by simp)
  | [a, b], e =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
    rw [e.2.1] at hx1
    exact absurd (h1.subset (by simp : b ∈ [a, b])) hx1
  | _ :: _ :: _ :: _, e => simp at e

/-- A pair in order in `L₁ ++ x :: L₂`, `x` once: `[x, y]` puts `y` in `L₂`. -/
theorem pair_right {L₁ L₂ : List Nat} {x y : Nat} (hnd : (L₁ ++ x :: L₂).Nodup)
    (h : [x, y] <+ L₁ ++ x :: L₂) :
    y ∈ L₂ := by
  rw [List.nodup_append] at hnd
  have hx2 : x ∉ L₂ := fun hx => (List.nodup_cons.mp hnd.2.1).1 hx
  have hx1 : x ∉ L₁ := fun hx => hnd.2.2 x hx x (by simp) rfl
  obtain ⟨l₁, l₂, e, h1, h2⟩ := List.sublist_append_iff.mp h
  match l₁, e with
  | [], e =>
    simp only [List.nil_append] at e
    subst e
    rcases List.sublist_cons_iff.mp h2 with h2 | ⟨r, hr, h2⟩
    · exact absurd (h2.subset (by simp : x ∈ [x, y])) hx2
    · simp only [List.cons.injEq] at hr
      rw [← hr.2] at h2
      exact h2.subset (by simp)
  | [a], e =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
    rw [e.1] at hx1
    exact absurd (h1.subset (by simp : a ∈ [a])) hx1
  | [a, b], e =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at e
    rw [e.1] at hx1
    exact absurd (h1.subset (by simp : a ∈ [a, b])) hx1
  | _ :: _ :: _ :: _, e => simp at e

theorem pair_range : ∀ (n : Nat) {y x : Nat}, y < x → x < n → [y, x] <+ List.range n
  | 0, _, _, _, hx => absurd hx (by omega)
  | n + 1, y, x, hyx, hx => by
    rw [List.range_succ]
    by_cases h : x < n
    · exact (pair_range n hyx h).trans (List.sublist_append_left _ _)
    · obtain rfl : x = n := by omega
      exact List.Sublist.append (List.singleton_sublist.mpr (List.mem_range.mpr hyx)) (List.Sublist.refl _)

/-- The sort by key of the indices below `n`. -/
abbrev sortIdx (key : Nat → Nat) (n : Nat) : List Nat := (List.range n).mergeSort fun a b => decide (key a ≤ key b)

theorem sort_trans : ∀ (a b c : Nat), decide (key a ≤ key b) = true → decide (key b ≤ key c) = true →
    decide (key a ≤ key c) = true := by
  intro a b c h1 h2
  simp only [decide_eq_true_eq] at *
  omega

theorem sort_total : ∀ (a b : Nat), (decide (key a ≤ key b) || decide (key b ≤ key a)) = true := by
  intro a b
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  omega

theorem sortIdx_nodup (n : Nat) : (sortIdx key n).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr List.nodup_range

theorem sortIdx_sorted (n : Nat) : (sortIdx key n).Pairwise fun a b => key a ≤ key b := by
  have := List.pairwise_mergeSort (le := fun a b => decide (key a ≤ key b)) sort_trans sort_total (List.range n)
  exact this.imp fun h => by simpa using h

/-- Two indices with one key, in order: in order in the sort. -/
theorem sortIdx_pair {n y x : Nat} (hyx : y < x) (hx : x < n) (hk : key y = key x) : [y, x] <+ sortIdx key n :=
  List.pair_sublist_mergeSort sort_trans sort_total (by simp [hk]) (pair_range n hyx hx)

/-- **The sort's first of each key**: a member of `dedupByKey` of the sort is the first index of its key. -/
theorem dedup_sort_mem (n x : Nat) : x ∈ dedupByKey key (sortIdx key n) ↔ First key n x := by
  rw [(dedup_sorted _ _ (Nat.le_refl _) (sortIdx_sorted n)).2 x]
  have hnd := sortIdx_nodup (key := key) n
  constructor
  · rintro ⟨L₁, L₂, h, hk⟩
    have hx : x < n := by
      have : x ∈ sortIdx key n := by rw [h]; simp
      simpa using this
    refine ⟨hx, fun y hy e => hk y ?_ e⟩
    have hp : [y, x] <+ L₁ ++ x :: L₂ := by rw [← h]; exact sortIdx_pair hy hx e
    rw [h] at hnd
    exact pair_left hnd hp
  · intro ⟨hx, hF⟩
    obtain ⟨L₁, L₂, h⟩ := List.append_of_mem (show x ∈ sortIdx key n by simpa using hx)
    refine ⟨L₁, L₂, h, fun y hy e => ?_⟩
    have hyn : y < n := by
      have : y ∈ sortIdx key n := by rw [h]; simp [hy]
      simpa using this
    have hyx : y ≠ x := fun hyx => by
      rw [h, List.nodup_append] at hnd
      exact hnd.2.2 y hy x (by simp) hyx
    rcases Nat.lt_or_gt_of_ne hyx with hlt | hlt
    · exact hF y hlt e
    · have hp := sortIdx_pair hlt hyn e.symm
      rw [h] at hp hnd
      have hy2 := pair_right hnd hp
      rw [List.nodup_append] at hnd
      exact hnd.2.2 y hy y (List.mem_cons_of_mem _ hy2) rfl

/-! ## The two agree -/

/-- **Insertion by binary search is the stable sort then `dedup_by_key`.** -/
theorem distinct_eq (n : Nat) : distinctOf key n = dedupByKey key (sortIdx key n) :=
  eq_of_inc (ins_spec n).1 (dedup_sorted _ _ (Nat.le_refl _) (sortIdx_sorted n)).1 fun x =>
    ((ins_spec n).2 x).trans (dedup_sort_mem n x).symm

theorem dedup_map {α β γ : Type} [DecidableEq γ] (g : β → γ) (f : α → β) :
    ∀ l : List α, dedupByKey g (l.map f) = (dedupByKey (fun a => g (f a)) l).map f
  | [] => rfl
  | a :: l => by
    show (match dedupByKey g (l.map f) with
      | [] => [f a]
      | b :: kept => if g (f a) = g b then f a :: kept else f a :: b :: kept) =
      (match dedupByKey (fun a => g (f a)) l with
      | [] => [a]
      | b :: kept => if g (f a) = g (f b) then a :: kept else a :: b :: kept).map f
    rw [dedup_map g f l]
    cases dedupByKey (fun a => g (f a)) l with
    | nil => rfl
    | cons b kept =>
      simp only [List.map_cons]
      by_cases h : g (f a) = g (f b)
      · simp only [h, ↓reduceIte, List.map_cons]
      · simp only [h, ↓reduceIte, List.map_cons]

/-- **Over paths**: the contract's distinct paths are the insertion's, read at their indices. -/
theorem distinct_paths (P : Nat → Path) (n : Nat) :
    dedupByKey Path.idx (((List.range n).map P).mergeSort fun a b => decide (a.idx ≤ b.idx)) =
      (distinctOf (fun i => (P i).idx) n).map P := by
  rw [← List.map_mergeSort (r := fun a b => decide ((P a).idx ≤ (P b).idx))
    (s := fun a b => decide (a.idx ≤ b.idx)) (f := P) (l := List.range n) (fun _ _ _ _ => rfl), dedup_map,
    distinct_eq]

end

end X86.Pilot.ToBytesSort
