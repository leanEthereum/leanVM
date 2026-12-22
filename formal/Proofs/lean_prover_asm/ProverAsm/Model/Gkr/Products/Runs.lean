module

public import ProverAsm.Model.Gkr.Products.Algebra

/-!
# Runs, windows and split sums

`runs(range, ones)` lists the rows of `range` in order, a row flagged only when a run of `ones`
holds it (`runs_rows`), so a sum over the runs `ones` does not cover is the sum over the range when
the covered rows add nothing (`sumOpenRuns_eq`); the windows of `sum_tasks` cover their range in
order (`sumTasks_windows`); and `SplitEq::sum` is the sum weighted by the equality table
(`SplitEq.sum_new`).
-/

@[expose] public section

namespace ProverAsm.Model.Gkr

open LeanVM.Parameters LeanVM.Prover

/-- Row `p` lies in a run of `ones`. -/
def Covered (ones : List (Nat × Nat)) (p : Nat) : Prop := ∃ r ∈ ones, r.1 ≤ p ∧ p < r.2

instance (ones : List (Nat × Nat)) (p : Nat) : Decidable (Covered ones p) :=
  inferInstanceAs (Decidable (∃ r ∈ ones, r.1 ≤ p ∧ p < r.2))

/-- The rows of a list of runs, each with its run's flag. -/
def runRows (l : List ((Nat × Nat) × Bool)) : List (Nat × Bool) :=
  l.flatMap fun run ↦ (List.range' run.1.1 (run.1.2 - run.1.1)).map (·, run.2)

theorem runRows_cons (run : (Nat × Nat) × Bool) (l : List ((Nat × Nat) × Bool)) :
    runRows (run :: l) = (List.range' run.1.1 (run.1.2 - run.1.1)).map (·, run.2) ++ runRows l := by
  simp [runRows]

private theorem map_fst_pair (l : List Nat) (b : Bool) : (l.map (·, b)).map Prod.fst = l := by
  simp [Function.comp_def]

/-- Consecutive ranges join. -/
theorem range'_split {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) :
    List.range' a (b - a) ++ List.range' b (c - b) = List.range' a (c - a) := by
  rw [show c - a = (b - a) + (c - b) by omega, ← List.range'_append_1,
    show a + (b - a) = b by omega]

theorem runsFrom_rows (stop : Nat) : ∀ (fuel pos : Nat) (ones : List (Nat × Nat)),
    ones.Pairwise (fun r r' ↦ r.2 ≤ r'.1) → (∀ r ∈ ones, r.1 < r.2) → (∀ r ∈ ones, pos < r.2) →
    ones.length + (stop - pos) < fuel →
    (runRows (runsFrom stop fuel pos ones)).map Prod.fst = List.range' pos (stop - pos) ∧
      ∀ x ∈ runRows (runsFrom stop fuel pos ones), x.2 = true → Covered ones x.1
  | 0, _, _, _, _, _, hf => absurd hf (Nat.not_lt_zero _)
  | fuel + 1, pos, ones, hs, hne, hpos, hf => by
    by_cases hstop : stop ≤ pos
    · simp [runsFrom, hstop, runRows, Nat.sub_eq_zero_of_le hstop]
    cases ones with
    | nil => simp [runsFrom, hstop, runRows, Function.comp_def]
    | cons r rs =>
      have hr := hpos r List.mem_cons_self
      have hrs := (List.pairwise_cons.mp hs)
      have hne' : ∀ r' ∈ rs, r'.1 < r'.2 := fun r' h' ↦ hne r' (List.mem_cons_of_mem _ h')
      simp only [List.length_cons] at hf
      by_cases h1 : r.1 ≤ pos
      · have e : runsFrom stop (fuel + 1) pos (r :: rs) =
            ((pos, min r.2 stop), true) :: runsFrom stop fuel (min r.2 stop) rs := by
          simp [runsFrom, hstop, h1]
        obtain ⟨ih1, ih2⟩ := runsFrom_rows stop fuel (min r.2 stop) rs hrs.2 hne'
          (fun r' h' ↦ by have := hrs.1 r' h'; have := hne' r' h'; omega) (by omega)
        rw [e, runRows_cons]
        dsimp only
        refine ⟨?_, ?_⟩
        · rw [List.map_append, map_fst_pair, ih1]
          exact range'_split (by omega) (by omega)
        · intro x hx hx2
          rcases List.mem_append.mp hx with hx | hx
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
            rw [List.mem_range'_1] at hp
            dsimp only at hp ⊢
            exact ⟨r, List.mem_cons_self, by omega, by omega⟩
          · obtain ⟨r', h', hr'⟩ := ih2 x hx hx2
            exact ⟨r', List.mem_cons_of_mem _ h', hr'⟩
      · have e : runsFrom stop (fuel + 1) pos (r :: rs) =
            ((pos, min r.1 stop), false) :: runsFrom stop fuel (min r.1 stop) (r :: rs) := by
          simp [runsFrom, hstop, h1]
        obtain ⟨ih1, ih2⟩ := runsFrom_rows stop fuel (min r.1 stop) (r :: rs) hs hne
          (fun r' h' ↦ by
            rcases List.mem_cons.mp h' with rfl | h'
            · have := hne r' List.mem_cons_self; omega
            · have := hrs.1 r' h'; have := hne' r' h'; have := hne r List.mem_cons_self; omega)
          (by simp only [List.length_cons]; omega)
        rw [e, runRows_cons]
        dsimp only
        refine ⟨?_, ?_⟩
        · rw [List.map_append, map_fst_pair, ih1]
          exact range'_split (by omega) (by omega)
        · intro x hx hx2
          rcases List.mem_append.mp hx with hx | hx
          · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
            exact absurd hx2 (by simp)
          · exact ih2 x hx hx2

private theorem dropWhile_pos (lo : Nat) : ∀ ones : List (Nat × Nat), Sorted ones →
    ∀ r ∈ ones.dropWhile (fun r ↦ r.2 ≤ lo), lo < r.2
  | [], _ => by simp
  | r :: rs, hs => by
    have hrs : Sorted rs := ⟨(List.pairwise_cons.mp hs.1).2, fun r' h' ↦ hs.2 r' (List.mem_cons_of_mem _ h')⟩
    by_cases h : r.2 ≤ lo
    · rw [List.dropWhile_cons_of_pos (by simpa using h)]
      exact dropWhile_pos lo rs hrs
    · rw [List.dropWhile_cons_of_neg (by simpa using h)]
      intro r' h'
      rcases List.mem_cons.mp h' with rfl | h'
      · omega
      · have := (List.pairwise_cons.mp hs.1).1 r' h'; have := hs.2 r' (List.mem_cons_of_mem _ h')
        omega

/-- **`runs` lists the range's rows in order**, a row flagged only inside a run of `ones`. -/
theorem runs_rows {ones : List (Nat × Nat)} (hs : Sorted ones) (lo hi : Nat) :
    (runRows (runs (lo, hi) ones)).map Prod.fst = List.range' lo (hi - lo) ∧
      ∀ x ∈ runRows (runs (lo, hi) ones), x.2 = true → Covered ones x.1 := by
  have hsub := List.dropWhile_sublist (l := ones) fun r ↦ decide (r.2 ≤ lo)
  obtain ⟨h1, h2⟩ := runsFrom_rows hi
    ((ones.dropWhile fun r ↦ decide (r.2 ≤ lo)).length + (hi - lo) + 1) lo _ (hs.1.sublist hsub)
    (fun r h ↦ hs.2 r (hsub.subset h)) (dropWhile_pos lo ones hs) (by omega)
  refine ⟨h1, fun x hx hx2 ↦ ?_⟩
  obtain ⟨r, hr, h⟩ := h2 x hx hx2
  exact ⟨r, hsub.subset hr, h⟩

/-- `runsFrom` flags a row false only when no run of `ones` holds it. -/
theorem runsFrom_open (stop : Nat) : ∀ (fuel pos : Nat) (ones : List (Nat × Nat)),
    ones.Pairwise (fun r r' ↦ r.2 ≤ r'.1) → (∀ r ∈ ones, r.1 < r.2) → (∀ r ∈ ones, pos < r.2) →
    ones.length + (stop - pos) < fuel →
    ∀ x ∈ runRows (runsFrom stop fuel pos ones), x.2 = false → ¬ Covered ones x.1
  | 0, _, _, _, _, _, hf => absurd hf (Nat.not_lt_zero _)
  | fuel + 1, pos, ones, hs, hne, hpos, hf => by
    by_cases hstop : stop ≤ pos
    · simp [runsFrom, hstop, runRows]
    cases ones with
    | nil =>
      intro x _ _ hc
      obtain ⟨r, hr, -⟩ := hc
      cases hr
    | cons r rs =>
      have hrs := List.pairwise_cons.mp hs
      have hne' : ∀ r' ∈ rs, r'.1 < r'.2 := fun r' h' ↦ hne r' (List.mem_cons_of_mem _ h')
      have hr := hpos r List.mem_cons_self
      have hr0 := hne r List.mem_cons_self
      simp only [List.length_cons] at hf
      by_cases h1 : r.1 ≤ pos
      · have e : runsFrom stop (fuel + 1) pos (r :: rs) =
            ((pos, min r.2 stop), true) :: runsFrom stop fuel (min r.2 stop) rs := by
          simp [runsFrom, hstop, h1]
        have hpos' : ∀ r' ∈ rs, min r.2 stop < r'.2 := fun r' h' ↦ by
          have := hrs.1 r' h'; have := hne' r' h'; omega
        have ih := runsFrom_open stop fuel (min r.2 stop) rs hrs.2 hne' hpos' (by omega)
        have hrange := (runsFrom_rows stop fuel (min r.2 stop) rs hrs.2 hne' hpos' (by omega)).1
        rw [e, runRows_cons]
        intro x hx hx2
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
          simp at hx2
        · have hxr := List.mem_map_of_mem (f := Prod.fst) hx
          rw [hrange, List.mem_range'_1] at hxr
          rintro ⟨r', hr', h1', h2'⟩
          rcases List.mem_cons.mp hr' with rfl | hr'
          · omega
          · exact ih x hx hx2 ⟨r', hr', h1', h2'⟩
      · have e : runsFrom stop (fuel + 1) pos (r :: rs) =
            ((pos, min r.1 stop), false) :: runsFrom stop fuel (min r.1 stop) (r :: rs) := by
          simp [runsFrom, hstop, h1]
        have ih := runsFrom_open stop fuel (min r.1 stop) (r :: rs) hs hne
          (fun r' h' ↦ by
            rcases List.mem_cons.mp h' with rfl | h'
            · omega
            · have := hrs.1 r' h'; have := hne' r' h'; omega)
          (by simp only [List.length_cons]; omega)
        rw [e, runRows_cons]
        intro x hx hx2
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
          rw [List.mem_range'_1] at hp
          rintro ⟨r', hr', h1', h2'⟩
          rcases List.mem_cons.mp hr' with rfl | hr'
          · dsimp only at h1' hp; omega
          · have := hrs.1 r' hr'; have := hne' r' hr'; dsimp only at h1' hp; omega
        · exact ih x hx hx2

/-- **`runs` flags exactly the covered rows**: its rows are the range's, in order, each flagged
whether a run of `ones` holds it. -/
theorem runs_flags {ones : List (Nat × Nat)} (hs : Sorted ones) (lo hi : Nat) :
    runRows (runs (lo, hi) ones) =
      (List.range' lo (hi - lo)).map fun x ↦ (x, decide (Covered ones x)) := by
  obtain ⟨h1, h2⟩ := runs_rows hs lo hi
  have hsub := List.dropWhile_sublist (l := ones) fun r ↦ decide (r.2 ≤ lo)
  have hopen := runsFrom_open hi
    ((ones.dropWhile fun r ↦ decide (r.2 ≤ lo)).length + (hi - lo) + 1) lo _ (hs.1.sublist hsub)
    (fun r h ↦ hs.2 r (hsub.subset h)) (dropWhile_pos lo ones hs) (by omega)
  have key : ∀ x ∈ runRows (runs (lo, hi) ones), x.2 = decide (Covered ones x.1) := by
    intro x hx
    cases hx2 : x.2
    · have hxr := List.mem_map_of_mem (f := Prod.fst) hx
      rw [h1, List.mem_range'_1] at hxr
      refine (decide_eq_false fun ⟨r, hr, hr1, hr2⟩ ↦ hopen x hx hx2 ⟨r, ?_, hr1, hr2⟩).symm
      rw [← List.takeWhile_append_dropWhile (p := fun r ↦ decide (r.2 ≤ lo)) (l := ones),
        List.mem_append] at hr
      rcases hr with hr | hr
      · have := List.all_eq_true.mp (List.all_takeWhile (p := fun r ↦ decide (r.2 ≤ lo)) (l := ones)) r hr
        simp only [decide_eq_true_eq] at this
        omega
      · exact hr
    · exact (decide_eq_true (h2 x hx hx2)).symm
  rw [← h1, List.map_map]
  conv_lhs => rw [← List.map_id (runRows (runs (lo, hi) ones))]
  exact List.map_congr_left fun x hx ↦ Prod.ext rfl (key x hx)

/-- The runs of a sorted list that end at most at `base` are its first ones: run `i` ends at most at
`base` exactly when `i` is below their count (`partition_point`). -/
theorem takeWhile_end_iff {ones : List (Nat × Nat)} (hs : Sorted ones) (base : Nat) {i : Nat}
    (hi : i < ones.length) :
    ones[i].2 ≤ base ↔ i < (ones.takeWhile fun r ↦ decide (r.2 ≤ base)).length := by
  induction ones generalizing i with
  | nil => cases hi
  | cons r rs ih =>
    have hrs : Sorted rs :=
      ⟨(List.pairwise_cons.mp hs.1).2, fun r' h' ↦ hs.2 r' (List.mem_cons_of_mem _ h')⟩
    by_cases hr : r.2 ≤ base
    · rw [List.takeWhile_cons_of_pos (by simpa using hr), List.length_cons]
      cases i with
      | zero => simp [hr]
      | succ i =>
        simp only [List.getElem_cons_succ]
        rw [ih hrs (by simpa using hi)]
        omega
    · rw [List.takeWhile_cons_of_neg (by simpa using hr), List.length_nil]
      cases i with
      | zero => simpa using hr
      | succ i =>
        have hi' : i < rs.length := by simpa using hi
        simp only [List.getElem_cons_succ, Nat.not_lt_zero, iff_false, Nat.not_le]
        have hm : rs[i]'hi' ∈ rs := List.getElem_mem _
        have := (List.pairwise_cons.mp hs.1).1 _ hm
        have := hs.2 _ (List.mem_cons_of_mem _ hm)
        omega

/-! ## Sums -/

theorem foldl_add4 {α : Type} (f : α → Msg) : ∀ (l : List α) (a : Msg),
    l.foldl (fun acc x ↦ add4 acc (f x)) a = a + (l.map f).sum
  | [], a => by simp
  | x :: l, a => by
    rw [List.foldl_cons, foldl_add4 f l, add4_eq, List.map_cons, List.sum_cons, add_assoc]

/-- A sum over `range'` as a `Finset` sum. -/
theorem sum_range'_map (G : Nat → Msg) (s : Nat) : ∀ n,
    ((List.range' s n).map G).sum = ∑ i ∈ Finset.range n, G (s + i)
  | 0 => by simp
  | n + 1 => by
    rw [List.range'_concat, List.map_append, List.sum_append, sum_range'_map G s n,
      Finset.sum_range_succ]
    simp

private theorem foldl_open {f : Nat × Nat → Msg} {G : Nat → Msg} :
    ∀ (L : List ((Nat × Nat) × Bool)) (a : Msg),
      (∀ run ∈ L, f run.1 = ((List.range' run.1.1 (run.1.2 - run.1.1)).map G).sum) →
      (L.filter fun r ↦ !r.2).foldl (fun acc r ↦ add4 acc (f r.1)) a =
        a + ((runRows L).map fun x ↦ if x.2 then 0 else G x.1).sum
  | [], a, _ => by simp [runRows]
  | run :: L, a, hf => by
    have hfL : ∀ run ∈ L, f run.1 = ((List.range' run.1.1 (run.1.2 - run.1.1)).map G).sum :=
      fun run' h' ↦ hf run' (List.mem_cons_of_mem _ h')
    rw [runRows_cons, List.map_append, List.sum_append, List.map_map]
    cases h : run.2
    · rw [List.filter_cons_of_pos (by simp [h]), List.foldl_cons, foldl_open L _ hfL, add4_eq,
        hf run List.mem_cons_self]
      simp only [Function.comp_def, Bool.false_eq_true, ite_false]
      rw [add_assoc]
    · rw [List.filter_cons_of_neg (by simp [h]), foldl_open L _ hfL]
      simp [Function.comp_def]

/-- **A sum over the runs `ones` does not cover** is the sum over the range, when the covered
rows add nothing. -/
theorem sumOpenRuns_eq {ones : List (Nat × Nat)} (hs : Sorted ones) (lo hi : Nat)
    (G : Nat → Msg) (hG : ∀ p, Covered ones p → G p = 0) (f : Nat × Nat → Msg)
    (hf : ∀ run : Nat × Nat, (∀ p, run.1 ≤ p → p < run.2 → lo ≤ p ∧ p < hi) →
      f run = ((List.range' run.1 (run.2 - run.1)).map G).sum) :
    sumOpenRuns (lo, hi) ones f = ((List.range' lo (hi - lo)).map G).sum := by
  obtain ⟨h1, h2⟩ := runs_rows hs lo hi
  have hin : ∀ run ∈ runs (lo, hi) ones, ∀ p, run.1.1 ≤ p → p < run.1.2 → lo ≤ p ∧ p < hi := by
    intro run hrun p hp1 hp2
    have hx : (p, run.2) ∈ runRows (runs (lo, hi) ones) :=
      List.mem_flatMap.mpr ⟨run, hrun, List.mem_map.mpr ⟨p, List.mem_range'_1.mpr ⟨hp1, by omega⟩, rfl⟩⟩
    have := h1 ▸ List.mem_map_of_mem (f := Prod.fst) hx
    rw [List.mem_range'_1] at this
    omega
  rw [sumOpenRuns, foldl_open _ _ fun run hrun ↦ hf run.1 (hin run hrun), zero_add, ← h1,
    List.map_map]
  congr 1
  apply List.map_congr_left
  intro x hx
  cases hx2 : x.2
  · simp
  · simp [hG x.1 (h2 x hx hx2)]

/-- **The windows of `sum_tasks` cover their range in order.** -/
theorem sumTasks_windows (N R : Nat) (hR : 0 < R) (G : Nat → Msg) :
    sumTasks ((N + R - 1) / R)
      (fun index ↦ ((List.range' (index * R) (min (index * R + R) N - index * R)).map G).sum) =
      ((List.range' 0 N).map G).sum := by
  have key : ∀ k, sumTasks k
      (fun index ↦ ((List.range' (index * R) (min (index * R + R) N - index * R)).map G).sum) =
      ((List.range' 0 (min (k * R) N)).map G).sum := by
    intro k
    induction k with
    | zero => simp [sumTasks]
    | succ k ih =>
      rw [sumTasks_eq, Finset.sum_range_succ, ← sumTasks_eq, ih, ← List.sum_append,
        ← List.map_append]
      congr 2
      by_cases hk : N ≤ k * R
      · rw [show min (k * R + R) N - k * R = 0 by omega, List.range'_zero, List.append_nil]
        congr 1; rw [Nat.succ_mul]; omega
      · have hsplit := range'_split (a := 0) (b := k * R) (c := min (k * R + R) N) (by omega)
          (by omega)
        simp only [Nat.sub_zero] at hsplit
        rw [show min (k * R) N = k * R by omega, hsplit]
        congr 1; rw [Nat.succ_mul]
  rw [key]
  congr 3
  have h1 := Nat.div_add_mod (N + R - 1) R
  have h2 := Nat.mod_lt (N + R - 1) hR
  rw [Nat.mul_comm] at h1
  have : N ≤ (N + R - 1) / R * R := by omega
  omega

/-- `SplitEq::sum`'s blocks from `start` within enough fuel: the terms weighted by the equality
table. -/
theorem SplitEq.sumFrom_new (vars : List E) (hi : Nat) (F : Nat → Msg) (term : Nat → E → Msg) :
    ∀ fuel start, hi - start ≤ fuel →
      (∀ p, start ≤ p → p < hi → p < 2 ^ vars.length ∧ ∀ w, term p w = scale w (F p)) →
      (SplitEq.new vars).sumFrom hi term fuel start =
        ((List.range' start (hi - start)).map fun p ↦ scale ((eqTable vars).getD p 0) (F p)).sum
  | 0, start, h, _ => by
    rw [SplitEq.sumFrom, show hi - start = 0 by omega]; rfl
  | fuel + 1, start, h, hterm => by
    rw [SplitEq.sumFrom]
    split
    · rename_i hlt
      dsimp only
      generalize hk : (SplitEq.new vars).loBits = k
      have hpk : 0 < 2 ^ k := Nat.two_pow_pos k
      have hb1 : start / 2 ^ k * 2 ^ k ≤ start := Nat.div_mul_le_self _ _
      have hb2 : start < (start / 2 ^ k + 1) * 2 ^ k := by
        rw [Nat.succ_mul]; have := Nat.lt_div_mul_add (a := start) hpk; omega
      generalize hs' : min hi ((start / 2 ^ k + 1) * 2 ^ k) = s'
      have hs1 : start < s' := by omega
      have hs2 : s' ≤ hi := by omega
      rw [SplitEq.sumFrom_new vars hi F term fuel s' (by omega)
          (fun p h1 h2 ↦ hterm p (by omega) h2), foldl_add4, zero_add, add4_eq]
      rw [show hi - start = (s' - start) + (hi - s') by omega, ← List.range'_append_1,
        show start + (s' - start) = s' by omega, List.map_append, List.sum_append]
      congr 1
      rw [show (fun i ↦ (SplitEq.new vars).hi.getD (start / 2 ^ k) 0 *
          ((List.range' start (s' - start)).map fun p ↦
            term p ((SplitEq.new vars).lo.getD (p % 2 ^ k) 0)).sum i) =
          scale ((SplitEq.new vars).hi.getD (start / 2 ^ k) 0)
          ((List.range' start (s' - start)).map fun p ↦
            term p ((SplitEq.new vars).lo.getD (p % 2 ^ k) 0)).sum from rfl, scale_list_sum]
      rw [List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro p hp
      rw [List.mem_range'_1] at hp
      obtain ⟨hpv, hpt⟩ := hterm p (by omega) (by omega)
      have hdiv : p / 2 ^ k = start / 2 ^ k :=
        Nat.div_eq_of_lt_le (by have := hb1; omega)
          (by have := Nat.succ_mul (start / 2 ^ k) (2 ^ k); omega)
      have hw := SplitEq.weight vars hpv
      rw [hk, hdiv] at hw
      simp only [Function.comp_apply, hpt, scale_scale]
      rw [mul_comm, hw]
    · rename_i hge
      rw [show hi - start = 0 by omega]; rfl

/-- **`SplitEq::sum` is the sum weighted by the equality table**, the terms being their low factor
times `F`. -/
theorem SplitEq.sum_new (vars : List E) (run : Nat × Nat) (F : Nat → Msg) (term : Nat → E → Msg)
    (hterm : ∀ p, run.1 ≤ p → p < run.2 → p < 2 ^ vars.length ∧ ∀ w, term p w = scale w (F p)) :
    (SplitEq.new vars).sum run term =
      ((List.range' run.1 (run.2 - run.1)).map fun p ↦ scale ((eqTable vars).getD p 0) (F p)).sum :=
  SplitEq.sumFrom_new vars run.2 F term _ run.1 le_rfl hterm

end ProverAsm.Model.Gkr

end
