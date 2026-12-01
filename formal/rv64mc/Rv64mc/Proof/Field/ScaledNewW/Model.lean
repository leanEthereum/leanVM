/-
  Rv64mc.Proof.Field.ScaledNewW.Model

  `Model.scaledNew r` entry by entry, on limbs, as `Scaled::new`'s machine code fills it: entry `i` of the flat run
  (`T r i`) is the sum, over the set bits `b` of `i % 64`, of the power `r y^t x^(6 j + b)` (`pw`), where
  `t = i / 704` is the limb and `j = i % 704 / 64` the window. The sum is `ent`, which adds the highest bit's power
  last, as the code does (`ent_add`: entry `2^k + m` is entry `m` plus power `k`). `scaledNew_getD` reads the model's
  run as `T` by the model's own loops (`Filled`, as `Model.Field`'s private proof over `E`, here on limbs).

  ## Main definitions

  * `pw`, `ent`, `T`, `Filled`

  ## Main results

  * `ent_add`, `T_add`, `T_blk`, `pw_succ`, `pw_six`, `pw_limb`, `scaledNew_getD`
-/

import Rv64mc.Model.Field

namespace Rv64mc.Proof.Field.ScaledNewW

open Rv64mc.Model

/-- The power `r y^t x^k` as the code computes it, on limbs. -/
def pw (r : Limbs) (t k : ℕ) : Limbs := ltimesX^[k] (ltimesY^[t] r)

/-- The table entry `n` of the powers `P`: the sum of `P b` over the set bits `b` of `n`, the highest added last. -/
def ent (P : ℕ → Limbs) (n : ℕ) : Limbs :=
  if h : n = 0 then eZero else eAdd (ent P (n - 2 ^ Nat.log2 n)) (P (Nat.log2 n))
termination_by n
decreasing_by exact Nat.sub_lt (Nat.pos_of_ne_zero h) (Nat.two_pow_pos _)

theorem ent_zero (P : ℕ → Limbs) : ent P 0 = eZero := by
  rw [ent]; simp

/-- **Entry `2^k + m` is entry `m` plus power `k`**, `m < 2^k`. -/
theorem ent_add (P : ℕ → Limbs) {k m : ℕ} (hm : m < 2 ^ k) : ent P (2 ^ k + m) = eAdd (ent P m) (P k) := by
  have hp := Nat.two_pow_pos k
  have hl : Nat.log2 (2 ^ k + m) = k :=
    (Nat.log2_eq_iff (by omega)).2 ⟨by omega, by rw [Nat.pow_succ]; omega⟩
  rw [ent, dite_eq_right (by omega), hl, show 2 ^ k + m - 2 ^ k = m by omega]

/-- Entry `i` of the flat run of `Scaled::new(r)`. -/
def T (r : Limbs) (i : ℕ) : Limbs := ent (fun b => pw r (i / 704) (6 * (i % 704 / 64) + b)) (i % 64)

/-- An entry of window `j` of limb `t`, by the window's powers. -/
theorem T_blk (r : Limbs) {t j n : ℕ} (hj : j < 11) (hn : n < 64) :
    T r ((t * 11 + j) * 64 + n) = ent (fun b => pw r t (6 * j + b)) n := by
  unfold T
  rw [show ((t * 11 + j) * 64 + n) / 704 = t by omega, show ((t * 11 + j) * 64 + n) % 704 / 64 = j by omega,
    show ((t * 11 + j) * 64 + n) % 64 = n by omega]

/-- The window's first entry is zero. -/
theorem T_base (r : Limbs) (t j : ℕ) (hj : j < 11) : T r ((t * 11 + j) * 64) = eZero := by
  rw [show (t * 11 + j) * 64 = (t * 11 + j) * 64 + 0 by rfl, T_blk r hj (by omega), ent_zero]

/-- **Entry `2^k + m` of a window** is entry `m` plus the window's power `k`. -/
theorem T_add (r : Limbs) {t j k m : ℕ} (hj : j < 11) (hk : k < 6) (hm : m < 2 ^ k) :
    T r ((t * 11 + j) * 64 + 2 ^ k + m) = eAdd (T r ((t * 11 + j) * 64 + m)) (pw r t (6 * j + k)) := by
  have hP : 2 ^ k ≤ 32 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show k ≤ 5 by omega); simpa using this
  rw [Nat.add_assoc, T_blk r hj (by omega), T_blk r hj (by omega), ent_add _ hm]

theorem pw_succ (r : Limbs) (t k : ℕ) : pw r t (k + 1) = ltimesX (pw r t k) := by
  unfold pw; rw [Function.iterate_succ_apply']

theorem pw_six (r : Limbs) (t j : ℕ) : pw r t (6 * (j + 1)) = pw r t (6 * j + 6) := by
  rw [show 6 * (j + 1) = 6 * j + 6 by ring]

theorem pw_limb (r : Limbs) (t : ℕ) : pw r (t + 1) 0 = ltimesY (pw r t 0) := by
  unfold pw; simp only [Function.iterate_zero, id_eq]; rw [Function.iterate_succ_apply']

/-- The run holds `T` below `p` and zero from `p` on. -/
def Filled (r : Limbs) (p : ℕ) (tables : List Limbs) : Prop :=
  tables.length = 1408 ∧ ∀ i, tables.getD i eZero = if i < p then T r i else eZero

theorem fillBit_prefix (base bit : ℕ) (power : Limbs) (l : List Limbs)
    (hlen : base + 2 ^ (bit + 1) ≤ l.length) (m : ℕ) (hm : m ≤ 2 ^ bit) :
    ((List.range m).foldl (fillStep base bit power) l).length = l.length ∧
      ∀ i, ((List.range m).foldl (fillStep base bit power) l).getD i eZero =
        if base + 2 ^ bit ≤ i ∧ i < base + 2 ^ bit + m then eAdd (l.getD (i - 2 ^ bit) eZero) power
        else l.getD i eZero := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨ihl, ihg⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, fillStep]
    have hor : 1 <<< bit ||| m = 2 ^ bit + m := by
      rw [← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.one_shiftLeft]
    rw [hor]
    rw [pow_succ] at hlen
    refine ⟨by rw [List.length_set, ihl], fun i ↦ ?_⟩
    rw [getD_set, ihl, ihg (base + m)]
    have hbm : ¬ (base + 2 ^ bit ≤ base + m ∧ base + m < base + 2 ^ bit + m) := by omega
    rw [ite_eq_right hbm, ihg i]
    by_cases hi : base + (2 ^ bit + m) = i
    · subst hi
      rw [ite_eq_left ⟨rfl, by omega⟩, ite_eq_left ⟨by omega, by omega⟩,
        show base + (2 ^ bit + m) - 2 ^ bit = base + m by omega]
    · rw [ite_eq_right (fun h ↦ hi h.1)]
      by_cases hr : base + 2 ^ bit ≤ i ∧ i < base + 2 ^ bit + m
      · rw [ite_eq_left hr, ite_eq_left ⟨hr.1, by omega⟩]
      · rw [ite_eq_right hr, ite_eq_right (by omega)]

theorem fillBit_filled (r : Limbs) (t j k : ℕ) (ht : t < 2) (hj : j < 11) (hk : k < 6)
    (l : List Limbs) (hl : Filled r ((t * 11 + j) * 64 + 2 ^ k) l) :
    Filled r ((t * 11 + j) * 64 + 2 ^ (k + 1)) (fillBit ((t * 11 + j) * 64) k (pw r t (6 * j + k)) l) := by
  have hP : 2 ^ k ≤ 32 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show k ≤ 5 by omega); simpa using this
  have hP1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  obtain ⟨hlen, hget⟩ := hl
  obtain ⟨hl', hg'⟩ := fillBit_prefix ((t * 11 + j) * 64) k (pw r t (6 * j + k)) l (by omega) (2 ^ k) le_rfl
  rw [fillBit, Nat.one_shiftLeft]
  refine ⟨by rw [hl', hlen], fun i ↦ ?_⟩
  rw [hg' i]
  by_cases hr : (t * 11 + j) * 64 + 2 ^ k ≤ i ∧ i < (t * 11 + j) * 64 + 2 ^ k + 2 ^ k
  · rw [ite_eq_left hr, ite_eq_left (by omega), hget, ite_eq_left (by omega)]
    obtain ⟨m, rfl⟩ : ∃ m, i = (t * 11 + j) * 64 + 2 ^ k + m :=
      ⟨i - ((t * 11 + j) * 64 + 2 ^ k), by omega⟩
    rw [T_add r hj hk (by omega), show (t * 11 + j) * 64 + 2 ^ k + m - 2 ^ k = (t * 11 + j) * 64 + m by omega]
  · rw [ite_eq_right hr, hget]
    by_cases h1 : i < (t * 11 + j) * 64 + 2 ^ k
    · rw [ite_eq_left h1, ite_eq_left (by omega)]
    · rw [ite_eq_right h1, ite_eq_right (by omega)]

theorem fillTable_filled (r : Limbs) (t j : ℕ) (ht : t < 2) (hj : j < 11) (l : List Limbs)
    (hl : Filled r ((t * 11 + j) * 64) l) :
    Filled r ((t * 11 + j) * 64 + 64) (fillTable ((t * 11 + j) * 64) (l, pw r t (6 * j))).1 ∧
      (fillTable ((t * 11 + j) * 64) (l, pw r t (6 * j))).2 = pw r t (6 * (j + 1)) := by
  have key : ∀ k ≤ 6,
      Filled r ((t * 11 + j) * 64 + 2 ^ k)
          ((List.range k).foldl (fun state bit ↦ (fillBit ((t * 11 + j) * 64) bit state.2 state.1,
            ltimesX state.2)) (l, pw r t (6 * j))).1 ∧
        ((List.range k).foldl (fun state bit ↦ (fillBit ((t * 11 + j) * 64) bit state.2 state.1,
            ltimesX state.2)) (l, pw r t (6 * j))).2 = pw r t (6 * j + k) := by
    intro k hk
    induction k with
    | zero =>
      simp only [List.range_zero, List.foldl_nil]
      refine ⟨⟨hl.1, fun i ↦ ?_⟩, by rw [Nat.add_zero]⟩
      rw [hl.2 i]
      by_cases h1 : i < (t * 11 + j) * 64
      · rw [ite_eq_left h1, ite_eq_left (by simp; omega)]
      · rw [ite_eq_right h1]
        by_cases h2 : i = (t * 11 + j) * 64
        · subst h2; rw [ite_eq_left (by simp), T_base r t j hj]
        · rw [ite_eq_right (by simp; omega)]
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only
      rw [h2]
      refine ⟨fillBit_filled r t j k ht hj (by omega) _ h1, ?_⟩
      rw [← pw_succ, Nat.add_assoc]
  obtain ⟨h1, h2⟩ := key 6 le_rfl
  exact ⟨h1, by rw [fillTable, h2, pw_six]⟩

theorem fillLimb_filled (r : Limbs) (t : ℕ) (ht : t < 2) (l : List Limbs) (hl : Filled r (t * 11 * 64) l) :
    Filled r ((t + 1) * 704) (fillLimb t (l, pw r t 0)).1 := by
  have key : ∀ w ≤ 11,
      Filled r ((t * 11 + w) * 64)
          ((List.range w).foldl (fun state j ↦ fillTable ((t * 11 + j) * 64) state) (l, pw r t 0)).1 ∧
        ((List.range w).foldl (fun state j ↦ fillTable ((t * 11 + j) * 64) state) (l, pw r t 0)).2 =
          pw r t (6 * w) := by
    intro w hw
    induction w with
    | zero => exact ⟨by simpa using hl, by simp⟩
    | succ w ih =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize hs : (List.range w).foldl (fun state j ↦ fillTable ((t * 11 + j) * 64) state)
        (l, pw r t 0) = s at h1 h2
      obtain ⟨s1, s2⟩ := s
      simp only at h1 h2
      subst h2
      obtain ⟨h3, h4⟩ := fillTable_filled r t w ht (by omega) s1 h1
      exact ⟨by rw [show (t * 11 + (w + 1)) * 64 = (t * 11 + w) * 64 + 64 by ring]; exact h3, h4⟩
  have := (key 11 le_rfl).1
  rw [show (t * 11 + 11) * 64 = (t + 1) * 704 by ring] at this
  exact this

theorem scaledNew_filled (r : Limbs) : Filled r 1408 (scaledNew r) := by
  have key : ∀ u ≤ 2,
      Filled r (u * 704)
          ((List.range u).foldl
            (fun state t ↦ ((fillLimb t (state.1, state.2)).1, ltimesY state.2))
            (List.replicate ((2 * 11) <<< 6) eZero, r)).1 ∧
        ((List.range u).foldl
            (fun state t ↦ ((fillLimb t (state.1, state.2)).1, ltimesY state.2))
            (List.replicate ((2 * 11) <<< 6) eZero, r)).2 = pw r u 0 := by
    intro u hu
    induction u with
    | zero =>
      simp only [List.range_zero, List.foldl_nil]
      refine ⟨⟨List.length_replicate, fun i ↦ ?_⟩, rfl⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split <;> simp
    | succ u ih =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only
      rw [h2, ← pw_limb]
      refine ⟨?_, rfl⟩
      exact fillLimb_filled r u (by omega) _ (by rw [show u * 11 * 64 = u * 704 by ring]; exact h1)
  exact (key 2 le_rfl).1

/-- **`Model.scaledNew r` is `T r`**, entry by entry, `1408` entries. -/
theorem scaledNew_getD (r : Limbs) :
    (scaledNew r).length = 1408 ∧ ∀ i, i < 1408 → (scaledNew r).getD i eZero = T r i := by
  obtain ⟨h1, h2⟩ := scaledNew_filled r
  exact ⟨h1, fun i hi => by rw [h2 i, ite_eq_left hi]⟩

end Rv64mc.Proof.Field.ScaledNewW
