/-
  Rv64mcFaithful.ProofF.Transcript.NextScalars.Caps

  **The Model and capacity facts `next_scalars`' parts use.** The growth's capacities `collectCaps n` are
  `4 * 2 ^ i` for `i ≤ k`, `k` the least with `n ≤ 4 * 2 ^ k` (`collectCaps_eq`; below `2 ^ 64` the indices
  never run out); hence the capacity at `1`, its bounds, its step at a push that fits or doubles, and the
  peak's monotonicity.
  On the Model's side: one read is `nextScalars 1`, the length read, and where a prefix ends at the panic or an
  exhausted stream, the whole read fails or ends without the panic.

  ## Main results

  * `collectCap_one`, `collectP_one`, `le_collectCap`, `collectCap_succ_lt`, `collectCap_succ_eq`, `collectP_mono`
  * `nextScalars_one`, `nextScalars_len`, `fail_of_prefix`, `none_of_exhausted`, `notFail_of_exhausted`,
    `notFail_of_some`
-/

import Rv64mcFaithful.ProofF.Transcript.NextScalars.Defs

namespace Rv64mc.ProofF.Transcript.NextScalars

open LeanVM.Parameters Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared

/-! ## Capacities -/

theorem collectCaps_zero : collectCaps 0 = [] := rfl

theorem collectCap_zero : collectCap 0 = 0 := rfl

theorem collectP_zero : collectP 0 = 0 := rfl

/-- **The capacities as a range**, from the least `k` with `n ≤ 4 * 2 ^ k`. -/
theorem collectCaps_eq {n k : Nat} (hn : n ≠ 0) (hk : k < 64) (h1 : k = 0 ∨ 4 * 2 ^ (k - 1) < n)
    (h2 : n ≤ 4 * 2 ^ k) : collectCaps n = (List.range (k + 1)).map fun j => 4 * 2 ^ j := by
  unfold collectCaps
  rw [ite_eq_right_of_eq_false _ _ (eq_false hn), show 64 = (k + 1) + (63 - k) by omega, List.range_add,
    List.filter_append, List.filter_eq_self.2, List.filter_eq_nil_iff.2, List.append_nil]
  · intro j hj
    simp only [List.mem_map, List.mem_range] at hj
    obtain ⟨i, -, rfl⟩ := hj
    have : 4 * 2 ^ k ≤ 4 * 2 ^ (k + 1 + i - 1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    simp only [decide_eq_true_eq, not_or]
    omega
  · intro j hj
    rw [List.mem_range] at hj
    simp only [decide_eq_true_eq]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact Or.inl rfl
    · refine Or.inr ?_
      rcases h1 with rfl | h1
      · omega
      · exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))) h1

/-- The least `k` exists below `63` for `n ≤ 2 ^ 64`. -/
theorem exists_k {n : Nat} (h : n ≤ 2 ^ 64) :
    ∃ k, k ≤ 62 ∧ (k = 0 ∨ 4 * 2 ^ (k - 1) < n) ∧ n ≤ 4 * 2 ^ k := by
  have hex : ∃ k, n ≤ 4 * 2 ^ k := ⟨62, by norm_num; omega⟩
  refine ⟨Nat.find hex, Nat.find_min' hex (by norm_num; omega), ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
  · exact Or.inl h0
  · exact Or.inr (Nat.lt_of_not_le (Nat.find_min hex (by omega)))

theorem collectCap_eq {n k : Nat} (hn : n ≠ 0) (hk : k < 64) (h1 : k = 0 ∨ 4 * 2 ^ (k - 1) < n)
    (h2 : n ≤ 4 * 2 ^ k) : collectCap n = 4 * 2 ^ k := by
  rw [collectCap, collectCaps_eq hn hk h1 h2, List.range_succ, List.map_append, List.getLast?_append]
  simp

/-- The peak over the first `k + 1` capacities. -/
abbrev peakK (k : Nat) : Nat := ((List.range (k + 1)).map fun j => alignSize (16 * (4 * 2 ^ j))).sum

theorem collectP_eq {n k : Nat} (hn : n ≠ 0) (hk : k < 64) (h1 : k = 0 ∨ 4 * 2 ^ (k - 1) < n)
    (h2 : n ≤ 4 * 2 ^ k) : collectP n = peakK k := by
  rw [collectP, collectCaps_eq hn hk h1 h2, List.map_map]
  rfl

theorem peakK_succ (k : Nat) : peakK (k + 1) = peakK k + alignSize (16 * (4 * 2 ^ (k + 1))) := by
  simp only [peakK, List.range_succ (n := k + 1), List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero]

theorem peakK_mono {k l : Nat} (h : k ≤ l) : peakK k ≤ peakK l :=
  monotone_nat_of_le_succ (fun k => by rw [peakK_succ]; omega) h

theorem collectCap_one : collectCap 1 = 4 := collectCap_eq (k := 0) (by omega) (by omega) (Or.inl rfl) (by omega)

theorem collectP_one : collectP 1 = alignSize 64 := by
  rw [collectP_eq (k := 0) (by omega) (by omega) (Or.inl rfl) (by omega)]
  rfl

theorem le_collectCap {j : Nat} (h1 : 1 ≤ j) (h : j < 2 ^ 64) : 4 ≤ collectCap j ∧ j ≤ collectCap j := by
  obtain ⟨k, hk, hk1, hk2⟩ := exists_k h.le
  rw [collectCap_eq (by omega) (by omega) hk1 hk2]
  exact ⟨Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _), hk2⟩

theorem collectCap_succ_lt {j : Nat} (h1 : 1 ≤ j) (hj : j + 1 < 2 ^ 64) (h : j < collectCap j) :
    collectCap (j + 1) = collectCap j ∧ collectP (j + 1) = collectP j := by
  obtain ⟨k, hk, hk1, hk2⟩ := exists_k (n := j) (by omega)
  rw [collectCap_eq (by omega) (by omega) hk1 hk2] at h ⊢
  rw [collectCap_eq (n := j + 1) (k := k) (by omega) (by omega) (by omega) (by omega),
    collectP_eq (n := j + 1) (k := k) (by omega) (by omega) (by omega) (by omega),
    collectP_eq (by omega) (by omega) hk1 hk2]
  exact ⟨rfl, rfl⟩

theorem collectCap_succ_eq {j : Nat} (h1 : 1 ≤ j) (hj : j + 1 < 2 ^ 64) (h : j = collectCap j) :
    collectCap (j + 1) = 2 * collectCap j ∧
      collectP (j + 1) = collectP j + alignSize (16 * (2 * collectCap j)) := by
  obtain ⟨k, hk, hk1, hk2⟩ := exists_k (n := j) (by omega)
  rw [collectCap_eq (by omega) (by omega) hk1 hk2] at h ⊢
  have hp : 4 * 2 ^ (k + 1) = 2 * (4 * 2 ^ k) := by rw [Nat.pow_succ]; ring
  have hk' : k + 1 < 64 := by
    by_contra hc
    have : 2 ^ 63 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  rw [collectCap_eq (n := j + 1) (k := k + 1) (by omega) hk' (Or.inr (by simp; omega)) (by omega),
    collectP_eq (n := j + 1) (k := k + 1) (by omega) hk' (Or.inr (by simp; omega)) (by omega),
    collectP_eq (by omega) (by omega) hk1 hk2, peakK_succ, hp]
  exact ⟨rfl, rfl⟩

theorem collectP_mono {j n : Nat} (h : j ≤ n) (hn : n < 2 ^ 64) : collectP j ≤ collectP n := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact Nat.zero_le _
  obtain ⟨k, hk, hk1, hk2⟩ := exists_k (n := j) (by omega)
  obtain ⟨l, hl, hl1, hl2⟩ := exists_k (n := n) hn.le
  rw [collectP_eq (by omega) (by omega) hk1 hk2, collectP_eq (by omega) (by omega) hl1 hl2]
  refine peakK_mono (Nat.le_of_not_lt fun hlt => ?_)
  rcases hk1 with rfl | hk1
  · omega
  · have : 4 * 2 ^ l ≤ 4 * 2 ^ (k - 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    omega

/-! ## The Model -/

theorem nextScalars_one {t t1 : Model.TState} {v : E} (h : Model.TM.nextScalar.run t = some (v, t1)) :
    (Model.TM.nextScalars 1).run t = some ([v], t1) := by
  rw [Model.nextScalars_run_succ, h]
  rfl

theorem nextScalars_len {j : Nat} {t tj : Model.TState} {xs : List E}
    (h : (Model.TM.nextScalars j).run t = some (xs, tj)) : xs.length = j :=
  Model.Returns.nextScalars j t xs tj h

/-- A read that succeeds does not panic. -/
theorem notFail_step {t t1 : Model.TState} {v : E} (h : Model.TM.nextScalar.run t = some (v, t1)) :
    ¬ nextScalarFail t := by
  rintro ⟨hs, hg⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hg
  rw [TranscriptStep.run_grounded hx he] at h
  cases h

/-- Nothing panics past a prefix that ends where nothing panics. -/
theorem notFail_append : ∀ (j k : Nat) {t tj : Model.TState} {xs : List E},
    (Model.TM.nextScalars j).run t = some (xs, tj) → ¬ nextScalarsFail k tj → ¬ nextScalarsFail (j + k) t
  | 0, k, t, tj, xs, h, hk => by
    simp only [Model.TM.nextScalars, StateT.run_pure, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    simpa using hk
  | j + 1, k, t, tj, xs, h, hk => by
    rw [Model.nextScalars_run_succ] at h
    cases h1 : Model.TM.nextScalar.run t with
    | none => rw [h1] at h; cases h
    | some p =>
      obtain ⟨x, t1⟩ := p
      rw [h1] at h
      simp only at h
      cases h2 : (Model.TM.nextScalars j).run t1 with
      | none => rw [h2] at h; cases h
      | some q =>
        rw [h2] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        rw [show j + 1 + k = (j + k) + 1 by omega, nextScalarsFail]
        rintro (hf | ⟨v, t', hv, hf⟩)
        · exact notFail_step h1 hf
        · rw [h1] at hv
          cases hv
          exact notFail_append j k h2 hk hf

theorem notFail_of_some {n : Nat} {t t' : Model.TState} {vs : List E}
    (h : (Model.TM.nextScalars n).run t = some (vs, t')) : ¬ nextScalarsFail n t :=
  notFail_append n 0 h (fun h => h.elim)

/-- A prefix ending at the panic panics every longer read. -/
theorem fail_of_prefix : ∀ {j n : Nat} {t tj : Model.TState} {xs : List E},
    (Model.TM.nextScalars j).run t = some (xs, tj) → nextScalarFail tj → j < n → nextScalarsFail n t
  | 0, n + 1, t, tj, xs, hj, hf, _ => by
    simp only [Model.TM.nextScalars, StateT.run_pure, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hj
    obtain ⟨-, rfl⟩ := hj
    exact Or.inl hf
  | j + 1, n + 1, t, tj, xs, hj, hf, hn => by
    rw [Model.nextScalars_run_succ] at hj
    cases h1 : Model.TM.nextScalar.run t with
    | none => rw [h1] at hj; cases hj
    | some p =>
      obtain ⟨x, t1⟩ := p
      rw [h1] at hj
      simp only at hj
      cases h2 : (Model.TM.nextScalars j).run t1 with
      | none => rw [h2] at hj; cases hj
      | some q =>
        rw [h2] at hj
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hj
        obtain ⟨-, rfl⟩ := hj
        exact Or.inr ⟨x, t1, h1, fail_of_prefix h2 hf (by omega)⟩

/-- **The exhausted stream's Model value** (the complete side): past a prefix ending at an exhausted stream, every
longer read is `none`. -/
theorem none_of_exhausted {j n : Nat} {t tj : Model.TState} {xs : List E}
    (hj : (Model.TM.nextScalars j).run t = some (xs, tj)) (he : tj.proof.stream[tj.streamOffset]? = none)
    (hn : j < n) : (Model.TM.nextScalars n).run t = none := by
  obtain ⟨k, rfl⟩ : ∃ k, n = j + 1 + k := ⟨n - j - 1, by omega⟩
  exact Model.nextScalars_fail j k hj (TranscriptStep.run_none he)

/-- **The exhausted stream does not panic** (the no-abort side): past a prefix ending at an exhausted stream, no
longer read panics. -/
theorem notFail_of_exhausted {j n : Nat} {t tj : Model.TState} {xs : List E}
    (hj : (Model.TM.nextScalars j).run t = some (xs, tj)) (he : tj.proof.stream[tj.streamOffset]? = none)
    (hn : j < n) : ¬ nextScalarsFail n t := by
  obtain ⟨k, rfl⟩ : ∃ k, n = j + 1 + k := ⟨n - j - 1, by omega⟩
  refine notFail_append j (1 + k) hj ?_ |> fun h => by rwa [← Nat.add_assoc] at h
  rw [Nat.add_comm, nextScalarsFail]
  rintro (⟨hs, -⟩ | ⟨v, t', hv, -⟩)
  · rw [he] at hs; cases hs
  · rw [TranscriptStep.run_none he] at hv; cases hv

end Rv64mc.ProofF.Transcript.NextScalars
