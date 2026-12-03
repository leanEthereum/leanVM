/-
  Rv64mcFaithful.ProofF.Multilinear.ScalerNew.Table

  **`Model.scaledNew` in closed form**, for `Scaler::new`'s loops. Entry `i` of the `1408` tables is `tabVal r i`:
  table `q = i / 64` is window `j = q % 11` of limb `t = q / 11`, and its entry `n = i % 64` is the sum (`bsum`) of
  `pw r t (6 j + b)` over the set bits `b` of `n`, where `pw r t k` is `r` times `y^t` then `x^k`, on limbs
  (`ltimesY`, `ltimesX`). The tables filled up to entry `K` are `part r K`: `tabVal` below `K`, zero above.
  Every step of the Model's fill (`fillStep`) writes entry `K` of `part r K` and gives `part r (K + 1)`, so
  `scaledNew r = part r 1408` (`scaledNew_eq`).

  ## Main definitions

  * `pw`, `bsum`, `tabVal`, `cellV`, `part`
  * `scaledNewList`: the tables as a `List E`, the form `ScaledMulC` quantifies over

  ## Main results

  * `bsum_hi`, `tabVal_lo`, `tabVal_hi`, `tabVal_base`
  * `fillBit_part`, `fillTable_part`, `fillLimb_part`, `scaledNew_eq`
  * `scaledNew_length`, `scaledNewE_length`, `scaledNewList_limbs`, `scaledNewList_length`: what a caller of
    `Scaled::mul` needs of `ScalerNewC`'s table (`1408` entries, `ScaledMulC`'s `1408 ≤ len`)
-/

import Rv64mc.Model.Field
import Rv64mc.Model.Extra.Transcript

namespace Rv64mc.ProofF.Multilinear.ScalerNew

open Rv64mc.Model

/-- `r` times `y^t`, then `x^k`, on limbs. -/
def pw (r : Limbs) (t k : ℕ) : Limbs := ltimesX^[k] (ltimesY^[t] r)

/-- The sum of `f b` over the set bits `b < m` of `n`, the lowest first. -/
def bsum (n : ℕ) (f : ℕ → Limbs) : ℕ → Limbs
  | 0 => eZero
  | m + 1 => if n.testBit m then eAdd (bsum n f m) (f m) else bsum n f m

/-- **Entry `i` of `Scaled::new(r)`'s tables.** -/
def tabVal (r : Limbs) (i : ℕ) : Limbs :=
  bsum (i % 64) (fun b => pw r (i / 704) (6 * (i % 704 / 64) + b)) 6

/-- Entry `i` once the entries below `K` are filled. -/
def cellV (r : Limbs) (K i : ℕ) : Limbs := if i < K then tabVal r i else eZero

/-- **The tables filled below `K`.** Irreducible: unfolding it would build its 1408 entries. -/
@[irreducible] def part (r : Limbs) (K : ℕ) : List Limbs := (List.range 1408).map (cellV r K)

theorem eAdd_zero (a : Limbs) : eAdd a eZero = a := by simp [eAdd, eZero]

theorem zero_eAdd (a : Limbs) : eAdd eZero a = a := by simp [eAdd, eZero]

theorem pw_succ (r : Limbs) (t k : ℕ) : pw r t (k + 1) = ltimesX (pw r t k) :=
  Function.iterate_succ_apply' ..

theorem pw_add (r : Limbs) (t k b : ℕ) : pw r t (k + b) = ltimesX^[b] (pw r t k) := by
  rw [pw, pw, Nat.add_comm, Function.iterate_add_apply]

theorem bsum_congr {n n' : ℕ} (f : ℕ → Limbs) :
    ∀ m, (∀ b < m, n.testBit b = n'.testBit b) → bsum n f m = bsum n' f m
  | 0, _ => rfl
  | m + 1, h => by
    simp only [bsum, h m (by omega), bsum_congr f m fun b hb => h b (by omega)]

theorem bsum_zero (f : ℕ → Limbs) : ∀ m, bsum 0 f m = eZero
  | 0 => rfl
  | m + 1 => by simp [bsum, bsum_zero f m]

/-- **A new top bit adds its term**: for `low < 2^k`, the sum over `2^k + low` is the sum over `low` and `f k`. -/
theorem bsum_hi (f : ℕ → Limbs) {k low : ℕ} (hl : low < 2 ^ k) :
    ∀ m, k < m → bsum (2 ^ k + low) f m = eAdd (bsum low f m) (f k)
  | 0, h => absurd h (Nat.not_lt_zero _)
  | m + 1, h => by
    have hlm : low.testBit m = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hl (Nat.pow_le_pow_right
      (by omega) (by omega)))
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hk | rfl
    · have h2 : (2 ^ k + low).testBit m = false := Nat.testBit_lt_two_pow (by
        have : 2 ^ (k + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hk
        rw [Nat.pow_succ] at this; omega)
      simp only [bsum, h2, hlm, Bool.false_eq_true, ↓reduceIte, bsum_hi f hl m hk]
    · have h2 : (2 ^ k + low).testBit k = true := by
        rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hl]; rfl
      simp only [bsum, h2, hlm, Bool.false_eq_true, ↓reduceIte]
      congr 1
      exact bsum_congr f k fun b hb => Nat.testBit_two_pow_add_gt hb low

/-- **Entry `n` of table `q`** as a sum over the powers `x^b` of the table's first power. -/
theorem tabVal_lo (r : Limbs) {q n : ℕ} (hn : n < 64) :
    tabVal r (64 * q + n) = bsum n (fun b => ltimesX^[b] (pw r (q / 11) (6 * (q % 11)))) 6 := by
  unfold tabVal
  rw [show (64 * q + n) % 64 = n by omega, show (64 * q + n) / 704 = q / 11 by omega,
    show (64 * q + n) % 704 / 64 = q % 11 by omega]
  simp only [pw_add]

/-- **Entry `2^k + low` of a table** is entry `low` plus the table's `k`-th power. -/
theorem tabVal_hi (r : Limbs) {q k low : ℕ} (hk : k < 6) (hl : low < 2 ^ k) :
    tabVal r (64 * q + (2 ^ k + low)) = eAdd (tabVal r (64 * q + low)) (pw r (q / 11) (6 * (q % 11) + k)) := by
  have h64 : 2 ^ k + low < 64 := by
    have : 2 ^ (k + 1) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.pow_succ] at this; omega
  rw [tabVal_lo r h64, tabVal_lo r (by omega), bsum_hi _ hl 6 hk, ← pw_add]

/-- **A table's first entry is zero.** -/
theorem tabVal_base (r : Limbs) (q : ℕ) : tabVal r (64 * q) = eZero := by
  have := tabVal_lo r (q := q) (n := 0) (by omega)
  rw [Nat.add_zero] at this
  rw [this, bsum_zero]

theorem part_length (r : Limbs) (K : ℕ) : (part r K).length = 1408 := by unfold part; simp

theorem part_getElem (r : Limbs) (K i : ℕ) (h : i < (part r K).length) : (part r K)[i] = cellV r K i := by
  have e : part r K = (List.range 1408).map (cellV r K) := by unfold part; rfl
  rw [List.getElem_of_eq e h]
  simp

theorem part_getD (r : Limbs) {K i : ℕ} (hi : i < K) (hK : K ≤ 1408) : (part r K).getD i eZero = tabVal r i := by
  rw [List.getD_eq_getElem _ _ (by rw [part_length]; omega), part_getElem, cellV]; simp [hi]

theorem part_set (r : Limbs) {K : ℕ} (hK : K < 1408) : (part r K).set K (tabVal r K) = part r (K + 1) := by
  apply List.ext_getElem (by simp [part_length])
  intro i h1 h2
  rw [List.getElem_set, part_getElem, part_getElem, cellV, cellV]
  split
  · subst_vars; simp
  · split <;> split <;> first | rfl | omega

theorem part_base (r : Limbs) (q : ℕ) : part r (64 * q) = part r (64 * q + 1) := by
  apply List.ext_getElem (by simp [part_length])
  intro i h1 h2
  rw [part_getElem, part_getElem, cellV, cellV]
  by_cases h : i = 64 * q
  · subst h; simp [tabVal_base]
  · split <;> split <;> first | rfl | omega

/-- **One step of the Model's fill writes the next entry.** -/
theorem fillStep_part (r : Limbs) {q k low : ℕ} (hq : q < 22) (hk : k < 6) (hl : low < 2 ^ k) :
    fillStep (64 * q) k (pw r (q / 11) (6 * (q % 11) + k)) (part r (64 * q + 2 ^ k + low)) low =
      part r (64 * q + 2 ^ k + low + 1) := by
  have h64 : 2 ^ k + low < 64 := by
    have : 2 ^ (k + 1) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.pow_succ] at this; omega
  have hor : 1 <<< k ||| low = 2 ^ k + low := by
    have := Nat.two_pow_add_eq_or_of_lt hl 1
    rw [Nat.mul_one] at this
    rw [Nat.shiftLeft_eq, Nat.one_mul, ← this]
  unfold fillStep
  rw [hor, part_getD r (by omega) (by omega), ← tabVal_hi r hk hl, ← Nat.add_assoc]
  exact part_set r (by omega)

/-- **One bit of a table**: the entries `2^k` to `2^(k+1) - 1` filled. -/
theorem fillBit_part (r : Limbs) {q k : ℕ} (hq : q < 22) (hk : k < 6) :
    fillBit (64 * q) k (pw r (q / 11) (6 * (q % 11) + k)) (part r (64 * q + 2 ^ k)) =
      part r (64 * q + 2 ^ (k + 1)) := by
  have h : ∀ n, n ≤ 2 ^ k → (List.range n).foldl (fillStep (64 * q) k (pw r (q / 11) (6 * (q % 11) + k)))
      (part r (64 * q + 2 ^ k)) = part r (64 * q + 2 ^ k + n) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil,
        fillStep_part r hq hk (by omega), Nat.add_assoc]
  unfold fillBit
  rw [Nat.shiftLeft_eq, Nat.one_mul, h _ le_rfl, Nat.pow_succ]
  ring_nf

/-- **One table**: from its first power, entries `64 q` to `64 q + 63` filled, the power times `x^6`. -/
theorem fillTable_part (r : Limbs) {q : ℕ} (hq : q < 22) :
    fillTable (64 * q) (part r (64 * q), pw r (q / 11) (6 * (q % 11))) =
      (part r (64 * q + 64), pw r (q / 11) (6 * (q % 11) + 6)) := by
  have h : ∀ k, k ≤ 6 → (List.range k).foldl
      (fun state bit ↦ (fillBit (64 * q) bit state.2 state.1, ltimesX state.2))
      (part r (64 * q), pw r (q / 11) (6 * (q % 11))) =
      (part r (64 * q + 2 ^ k), pw r (q / 11) (6 * (q % 11) + k)) := by
    intro k
    induction k with
    | zero => intro _; simp [part_base]
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil]
      simp only
      rw [fillBit_part r hq (by omega), ← pw_succ, Nat.add_assoc]
  unfold fillTable
  exact h 6 le_rfl

/-- **One limb's tables**: from `y^t r`, entries `704 t` to `704 t + 703` filled. -/
theorem fillLimb_part (r : Limbs) {t : ℕ} (ht : t < 2) :
    (fillLimb t (part r (704 * t), pw r t 0)).1 = part r (704 * t + 704) := by
  have h : ∀ j, j ≤ 11 → (List.range j).foldl (fun state j ↦ fillTable ((t * 11 + j) * 64) state)
      (part r (704 * t), pw r t 0) = (part r (704 * t + 64 * j), pw r t (6 * j)) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil]
      have e1 : (t * 11 + j) * 64 = 64 * (t * 11 + j) := by ring
      have e2 : 704 * t + 64 * j = 64 * (t * 11 + j) := by ring
      have e3 : (t * 11 + j) / 11 = t := by omega
      have e4 : (t * 11 + j) % 11 = j := by omega
      have := fillTable_part r (q := t * 11 + j) (by omega)
      rw [e3, e4] at this
      rw [e1, e2, this]
      congr 2; ring
  unfold fillLimb
  rw [h 11 le_rfl]

/-- **`Scaled::new(r)`'s tables are `tabVal`'s.** -/
theorem scaledNew_eq (r : Limbs) : scaledNew r = part r 1408 := by
  have h : ∀ t, t ≤ 2 → (List.range t).foldl
      (fun state t ↦ ((fillLimb t (state.1, state.2)).1, ltimesY state.2))
      (List.replicate ((2 * 11) <<< 6) eZero, r) = (part r (704 * t), ltimesY^[t] r) := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [List.range_zero, List.foldl_nil, Function.iterate_zero, id, Nat.mul_zero]
      congr 1
      apply List.ext_getElem (by rw [part_length, List.length_replicate]; rfl)
      intro i _ _
      rw [part_getElem, cellV, List.getElem_replicate]; simp
    | succ t ih =>
      intro ht
      rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil]
      simp only
      rw [show ltimesY^[t] r = pw r t 0 from rfl, fillLimb_part r (by omega), Function.iterate_succ_apply']
      rfl
  unfold scaledNew
  rw [h 2 le_rfl]

/-- **`Scaled::new(r)` holds `1408` entries.** -/
theorem scaledNew_length (r : Limbs) : (scaledNew r).length = 1408 := by rw [scaledNew_eq, part_length]

theorem scaledNewE_length (r : LeanVM.Parameters.E) : (scaledNewE r).length = 1408 := scaledNew_length _

/-- **The tables as elements of `E`**, the form `ScaledMulC` takes them in (`ESliceH` of a `List E`). -/
def scaledNewList (r : LeanVM.Parameters.E) : List LeanVM.Parameters.E := (scaledNewE r).map ofLimbsW

/-- The tables are their elements' limbs. -/
theorem scaledNewList_limbs (r : LeanVM.Parameters.E) : (scaledNewList r).map limbs = scaledNewE r := by
  simp [scaledNewList, Function.comp_def, limbs_ofLimbsW]

theorem scaledNewList_length (r : LeanVM.Parameters.E) : (scaledNewList r).length = 1408 := by
  rw [scaledNewList, List.length_map, scaledNewE_length]

end Rv64mc.ProofF.Multilinear.ScalerNew
