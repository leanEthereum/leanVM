/-
  LeanVM.Protocol.Whir.Fast.Subsets

  Near-tuple decoding by interpolation on a few subsets of the agreement set.
-/

module

public import LeanVM.Protocol.Whir.Sound.DescentC
import Mathlib.LinearAlgebra.Lagrange

/-!
# Decoding on subsets

A round's near tuple disagrees with the word on at most one column of the agreement set `S`, of
`s ≥ d + 3` columns. Dropping from `S` a block of `c = s − d − 1` consecutive columns leaves
`d + 1`, on which a tuple of degree at most `d` is interpolated (`Interp`: any interpolator). The
blocks at the positions `i·c`, `i < 2 + d/c = ⌈s/c⌉` (`numSubsets`), the last moved back to end
with `S` (`subsetAt`), cover `S` (`exists_block`), so one subset misses the bad column and
interpolates the near tuple (`checkStage_of_near`), and every tuple kept is near
(`near_of_checkStage`), hence the near tuple (`nearT_unique`). So the decoder trying the subsets in
turn (`subsetDec`) is one-error decoding (`subsetDec_eq_newtonDecC`), whatever the interpolator.
Over the deployed table at most four subsets are tried (`SubsetsCheck`).
-/

namespace LeanVM.Protocol.Whir.Fast

open LeanVM.Parameters LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound Polynomial

@[expose] public section

/-! ## The subsets -/

/-- The subsets tried on `s` columns at degree `d`: `⌈s/c⌉ = 2 + d/c` for `c = s − d − 1`. -/
def numSubsets (s d : ℕ) : ℕ := 2 + d / (s - (d + 1))

/-- Subset `i` of `cols`: all but the `c` positions from `min(i·c, |cols| − c)`. -/
def subsetAt {α : Type} (cols : List α) (c i : ℕ) : List α :=
  let st := min (i * c) (cols.length - c)
  cols.take st ++ cols.drop (st + c)

theorem subsetAt_sublist {α : Type} (cols : List α) (c i : ℕ) :
    (subsetAt cols c i).Sublist cols := by
  unfold subsetAt
  conv_rhs => rw [← List.take_append_drop (min (i * c) (cols.length - c)) cols]
  exact (List.drop_sublist_drop_left cols (by omega)).append_left _

theorem length_subsetAt {α : Type} {cols : List α} {c : ℕ} (hc : c ≤ cols.length) (i : ℕ) :
    (subsetAt cols c i).length = cols.length - c := by
  unfold subsetAt
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

/-- A subset misses the positions of its dropped block. -/
theorem getElem_not_mem_subsetAt {α : Type} {cols : List α} (hnd : cols.Nodup) {c i p : ℕ}
    (hp : p < cols.length) (h1 : min (i * c) (cols.length - c) ≤ p)
    (h2 : p < min (i * c) (cols.length - c) + c) : cols[p] ∉ subsetAt cols c i := by
  unfold subsetAt
  intro hm
  rcases List.mem_append.mp hm with h | h
  · obtain ⟨q, hq, hqe⟩ := List.mem_take_iff_getElem.mp h
    have := (hnd.getElem_inj_iff).mp hqe
    omega
  · obtain ⟨q, hq, hqe⟩ := List.mem_drop_iff_getElem.mp h
    have := (hnd.getElem_inj_iff).mp hqe
    omega

/-- **The dropped blocks cover the positions**: on `s ≥ d + 2` columns, each position is in the
block of a subset `i < numSubsets s d`. -/
theorem exists_block {s d p : ℕ} (hs : d + 2 ≤ s) (hp : p < s) : ∃ i < numSubsets s d,
    min (i * (s - (d + 1))) (s - (s - (d + 1))) ≤ p ∧
      p < min (i * (s - (d + 1))) (s - (s - (d + 1))) + (s - (d + 1)) := by
  have hc : 0 < s - (d + 1) := by omega
  refine ⟨p / (s - (d + 1)), ?_, ?_⟩
  · have h := Nat.div_le_div_right (c := s - (d + 1)) (show p ≤ s - (d + 1) + d by omega)
    rw [Nat.add_div_left _ hc] at h
    unfold numSubsets
    omega
  · have h1 := Nat.div_mul_le_self p (s - (d + 1))
    have h2 := Nat.lt_div_mul_add (a := p) hc
    generalize p / (s - (d + 1)) * (s - (d + 1)) = q at h1 h2 ⊢
    omega

/-- Fewer subsets on more columns. -/
theorem numSubsets_anti {s t d : ℕ} (ht : d + 2 ≤ t) (hts : t ≤ s) :
    numSubsets s d ≤ numSubsets t d :=
  Nat.add_le_add_left (Nat.div_le_div_left (by omega) (by omega)) 2

/-! ## The decoder -/

/-- The first near candidate of the subsets `i, …, i + r − 1` of `cols`. -/
def firstNear {n : ℕ} (interp : List (Fin n) → AV) (m : ℕ) (QA : AV) (cols : List (Fin n))
    (c : ℕ) : ℕ → ℕ → Option AV
  | _, 0 => none
  | i, r + 1 =>
    match checkStage m QA cols (interp (subsetAt cols c i)) with
    | some V => some V
    | none => firstNear interp m QA cols c (i + 1) r

/-- **Near-tuple decoding on subsets**: `interp` interpolates the word's `2^(m+1)` lanes on
`d + 1` columns; the first candidate near on `cols`. -/
def subsetDec {n : ℕ} (interp : List (Fin n) → AV) (d m : ℕ) (QA : AV) (cols : List (Fin n)) :
    Option AV :=
  if d + 3 ≤ cols.length then
    firstNear interp m QA cols (cols.length - (d + 1)) 0 (numSubsets cols.length d)
  else none

section

variable {n : ℕ} {interp : List (Fin n) → AV} {m : ℕ} {QA : AV} {cols : List (Fin n)} {c : ℕ}

theorem firstNear_some : ∀ {i r : ℕ} {V : AV}, firstNear interp m QA cols c i r = some V →
    ∃ j, checkStage m QA cols (interp (subsetAt cols c j)) = some V
  | _, 0, _, h => by simp [firstNear] at h
  | i, r + 1, V, h => by
    unfold firstNear at h
    cases hc : checkStage m QA cols (interp (subsetAt cols c i)) with
    | some W => exact ⟨i, by simpa [hc] using h⟩
    | none => exact firstNear_some (by simpa [hc] using h)

theorem firstNear_isSome : ∀ {i r j : ℕ}, i ≤ j → j < i + r →
    (checkStage m QA cols (interp (subsetAt cols c j))).isSome →
    (firstNear interp m QA cols c i r).isSome
  | _, 0, _, h1, h2, _ => by omega
  | i, r + 1, j, h1, h2, h => by
    unfold firstNear
    cases hc : checkStage m QA cols (interp (subsetAt cols c i)) with
    | some W => rfl
    | none =>
      rcases Nat.lt_or_ge i j with hij | hij
      · exact firstNear_isSome (by omega) (by omega) h
      · obtain rfl : i = j := by omega
        rw [hc] at h
        exact absurd h (by simp)

end

/-! ## Interpolators -/

/-- The word's `2^(m+1)` lanes as a tuple. -/
def qOf (n m : ℕ) (QA : AV) : (Fin (m + 1) → Bool) → Fin n → E :=
  rowsOf (m + 1) fun j (x : Fin n) ↦ (QA.getD x #[]).getD j 0

/-- `V` holds the values of a tuple of degree at most `d` agreeing with the word on `T`. -/
def Interp {n : ℕ} (dom : Fin n ↪ E) (d m : ℕ) (QA : AV) (T : List (Fin n)) (V : AV) : Prop :=
  ∃ P : (Fin (m + 1) → Bool) → E[X], DegLE d P ∧
    (∀ v, ∀ x ∈ T, (P v).eval (dom x) = qOf n m QA v x) ∧ V = toAV n (m + 1) (valsT dom P)

variable {n m d : ℕ} {dom : Fin n ↪ E} {QA : AV} {S : Finset (Fin n)}

theorem checkStage_toAV (dom : Fin n ↪ E) (QA : AV) (S : Finset (Fin n))
    (P : (Fin (m + 1) → Bool) → E[X]) :
    checkStage m QA (colsOf S) (toAV n (m + 1) (valsT dom P)) =
      if (S.filter fun x ↦ ∃ v, (P v).eval (dom x) ≠ qOf n m QA v x).card ≤ 1 then
        some (toAV n (m + 1) (valsT dom P)) else none := by
  classical
  have hrep := rep_toAV (valsT dom P)
  have hcnt : (badCols m QA (colsOf S) (toAV n (m + 1) (valsT dom P))).length =
      (S.filter fun x ↦ ∃ v, (P v).eval (dom x) ≠ qOf n m QA v x).card := by
    unfold badCols
    refine (congrArg List.length (List.filter_congr fun x _ ↦ ?_)).trans
      (length_filter_colsOf S _)
    rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
    constructor
    · rintro ⟨k, -, hk⟩
      refine ⟨(bitsEquiv (m + 1)).symm k, fun he ↦ ?_⟩
      have h1 := hrep ((bitsEquiv (m + 1)).symm k) x
      rw [bitsToNat_symm] at h1
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at hk
      refine hk (h1.symm.trans (he.trans ?_))
      rw [qOf, rowsOf, bitsToNat_symm]
    · rintro ⟨v, hv⟩
      refine ⟨⟨bitsToNat v, bitsToNat_lt v⟩, List.mem_finRange _, ?_⟩
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
      exact fun he ↦ hv ((hrep v x).trans he)
  unfold checkStage
  rw [hcnt]

/-- A candidate kept is near. -/
theorem near_of_checkStage {T : List (Fin n)} {V W : AV} (hI : Interp dom d m QA T V)
    (h : checkStage m QA (colsOf S) V = some W) :
    ∃ P, NearT dom (qOf n m QA) d S P ∧ W = toAV n (m + 1) (valsT dom P) := by
  obtain ⟨P, hd, -, rfl⟩ := hI
  rw [checkStage_toAV] at h
  split_ifs at h with hc
  exact ⟨P, ⟨hd, hc⟩, (Option.some.inj h).symm⟩

/-- On `d + 1` columns where the near tuple agrees with the word, the candidate is the near
tuple's values, kept. -/
theorem checkStage_of_near {T : List (Fin n)} {V : AV} {P₀ : (Fin (m + 1) → Bool) → E[X]}
    (hP₀ : NearT dom (qOf n m QA) d S P₀) (hT : T.Nodup) (hlen : T.length = d + 1)
    (hgood : ∀ v, ∀ x ∈ T, (P₀ v).eval (dom x) = qOf n m QA v x) (hI : Interp dom d m QA T V) :
    checkStage m QA (colsOf S) V = some (toAV n (m + 1) (valsT dom P₀)) := by
  obtain ⟨P, hd, hag, rfl⟩ := hI
  have hP : P = P₀ := funext fun v ↦ by
    refine eq_of_degree_sub_lt_of_eval_index_eq T.toFinset dom.injective.injOn ?_ fun x hx ↦ ?_
    · rw [List.toFinset_card_of_nodup hT, hlen]
      calc (P v - P₀ v).degree ≤ d := (degree_sub_le _ _).trans
            (max_le (degree_le_of_natDegree_le (hd v)) (degree_le_of_natDegree_le (hP₀.1 v)))
        _ < (d + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self d
    · rw [List.mem_toFinset] at hx
      rw [hag v x hx, hgood v x hx]
  subst hP
  rw [checkStage_toAV, ite_eq_left hP₀.2]

/-- A near tuple agrees with the word on some subset tried. -/
theorem exists_good_subset (hS : d + 3 ≤ S.card) {P : (Fin (m + 1) → Bool) → E[X]}
    (hP : NearT dom (qOf n m QA) d S P) : ∃ i < numSubsets S.card d, ∀ v,
      ∀ y ∈ subsetAt (colsOf S) (S.card - (d + 1)) i, (P v).eval (dom y) = qOf n m QA v y := by
  classical
  have hbad : ∀ y ∈ S, ¬ (∀ v, (P v).eval (dom y) = qOf n m QA v y) →
      y ∈ S.filter fun x ↦ ∃ v, (P v).eval (dom x) ≠ qOf n m QA v x := fun y hy hn ↦ by
    simp only [Finset.mem_filter, not_forall] at hn ⊢
    exact ⟨hy, hn⟩
  have hsub : ∀ i, ∀ y ∈ subsetAt (colsOf S) (S.card - (d + 1)) i, y ∈ S := fun i y hy ↦
    mem_colsOf.mp ((subsetAt_sublist _ _ _).subset hy)
  by_cases hx : ∃ x ∈ S, ¬ ∀ v, (P v).eval (dom x) = qOf n m QA v x
  · obtain ⟨x, hxS, hxb⟩ := hx
    obtain ⟨p, hp, hpx⟩ := List.getElem_of_mem (mem_colsOf.mpr hxS)
    have hp' : p < S.card := by rwa [length_colsOf] at hp
    obtain ⟨i, hi, h1, h2⟩ := exists_block (d := d) (by omega) hp'
    refine ⟨i, hi, fun v y hy ↦ ?_⟩
    by_contra hne
    have hyx : y = x := Finset.card_le_one.mp hP.2 _ (hbad y (hsub i y hy) fun h ↦ hne (h v)) _
      (hbad x hxS hxb)
    rw [hyx, ← hpx] at hy
    exact getElem_not_mem_subsetAt (nodup_colsOf S) hp (by rwa [length_colsOf])
      (by rwa [length_colsOf]) hy
  · refine ⟨0, Nat.lt_add_right _ (by decide), fun v y hy ↦ ?_⟩
    by_contra hne
    exact hx ⟨y, hsub 0 y hy, fun h ↦ hne (h v)⟩

/-! ## Decoding on subsets is one-error decoding -/

/-- A decoder returning only near tuples' values, and one whenever a near tuple exists, returns
what one-error decoding does. -/
theorem eq_newtonDec {Q : (Fin (m + 1) → Bool) → Fin n → E} (hS : d + 3 ≤ S.card)
    {o : Option AV} (hsound : ∀ W, o = some W → ∃ P, NearT dom Q d S P ∧
      W = toAV n (m + 1) (valsT dom P))
    (hcomp : ∀ P, NearT dom Q d S P → o.isSome) :
    o = (newtonDec dom d Q S).map fun P ↦ toAV n (m + 1) (valsT dom P) := by
  rcases h : newtonDec dom d Q S with _ | P₀
  · rcases o with _ | W
    · rfl
    · obtain ⟨P, hP, -⟩ := hsound W rfl
      have := newtonNearDecoder.complete dom d Q S P hS hP
      simp only [newtonNearDecoder, h, Option.isSome_none, Bool.false_eq_true] at this
  · have hP₀ := newtonNearDecoder.sound dom d Q S P₀ h
    obtain ⟨W, hW⟩ := Option.isSome_iff_exists.mp (hcomp P₀ hP₀)
    obtain ⟨P, hP, rfl⟩ := hsound W hW
    rw [hW, nearT_unique hS hP hP₀]
    rfl

/-- **Decoding on subsets is one-error decoding**, with an interpolator on the columns of `S`. -/
theorem subsetDec_eq_newtonDec (dom : Fin n ↪ E) (interp : List (Fin n) → AV) (QA : AV)
    (S : Finset (Fin n))
    (hI : ∀ T, T.Sublist (colsOf S) → T.length = d + 1 → d + 3 ≤ S.card →
      Interp dom d m QA T (interp T)) :
    subsetDec interp d m QA (colsOf S) =
      (newtonDec dom d (qOf n m QA) S).map fun P ↦ toAV n (m + 1) (valsT dom P) := by
  unfold subsetDec
  rw [length_colsOf]
  by_cases hS : d + 3 ≤ S.card
  · rw [ite_eq_left hS]
    have hc : S.card - (d + 1) ≤ (colsOf S).length := by rw [length_colsOf]; omega
    have hsub : ∀ i, Interp dom d m QA (subsetAt (colsOf S) (S.card - (d + 1)) i)
        (interp (subsetAt (colsOf S) (S.card - (d + 1)) i)) := fun i ↦
      hI _ (subsetAt_sublist _ _ _) (by rw [length_subsetAt hc, length_colsOf]; omega) hS
    refine eq_newtonDec hS (fun W hW ↦ ?_) (fun P hP ↦ ?_)
    · obtain ⟨j, hj⟩ := firstNear_some hW
      exact near_of_checkStage (hsub j) hj
    · obtain ⟨i, hi, hgood⟩ := exists_good_subset hS hP
      refine firstNear_isSome (j := i) (Nat.zero_le _) (by omega) ?_
      rw [checkStage_of_near hP ((nodup_colsOf S).sublist (subsetAt_sublist _ _ _))
        (by rw [length_subsetAt hc, length_colsOf]; omega) hgood (hsub i)]
      rfl
  · rw [ite_eq_right hS, newtonDec, ite_eq_right hS]
    rfl

/-- Increasing columns are a set's. -/
theorem eq_colsOf {cols : List (Fin n)} (h : cols.Pairwise (· < ·)) :
    cols = colsOf cols.toFinset := by
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ (lt_asymm h1 h2).elim) h
    ((List.pairwise_lt_finRange n).filter _) ?_
  refine (List.perm_ext_iff_of_nodup (h.imp ne_of_lt) (nodup_colsOf _)).mpr fun x ↦ ?_
  rw [mem_colsOf, List.mem_toFinset]

/-- **Decoding on subsets is one-error decoding**, compiled form: on the domain `D_{κ,R}`, on
increasing columns (as the agreement set's, `agreeC`), with an interpolator on `d + 1 ≤ 2^(κ+R) − 2`
columns. -/
theorem subsetDec_eq_newtonDecC {κ R : ℕ} (h : κ + R ≤ 64) (interp : List (Fin (2 ^ (κ + R))) → AV)
    (d m : ℕ) (QA : AV) {cols : List (Fin (2 ^ (κ + R)))} (hcols : cols.Pairwise (· < ·))
    (hI : ∀ T, T.Nodup → T.length = d + 1 → d + 3 ≤ 2 ^ (κ + R) →
      Interp (domain κ R h) d m QA T (interp T)) :
    subsetDec interp d m QA cols = newtonDecC (2 ^ (κ + R)) d m QA cols := by
  rw [eq_colsOf hcols, newtonDecC_eq h,
    newtonDecA_eq (domain κ R h) d (Q := qOf _ m QA) (fun _ _ ↦ rfl), newtonDecV_eq,
    Option.map_map, subsetDec_eq_newtonDec (domain κ R h) interp QA _
      fun T hT hl hS ↦ hI T ((nodup_colsOf _).sublist hT) hl
        (hS.trans ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _)))]
  rfl

end
end LeanVM.Protocol.Whir.Fast
