module

public import ProverAsm.Model.Table.KernelEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# `expand`, `message_small` and `fold_and_message` against their rows

`expand_spec`: from `K` columns, `expand` holds their rows (`rowK`) and returns both endpoints and
the quadratic coefficient of the first message. `foldAndMessage_spec`: from a state holding `row`,
`foldAndMessage` holds the folded rows (`foldRow`) and returns the next message. Each message is
`msgSem` against weights summing to one, and `half` is a power of two.
-/

@[expose] public section

namespace ProverAsm.Model.Table

open LeanVM.Parameters LeanVM.Prover

/-! ## Sums -/

theorem list_sum_range (B : Nat) (g : Nat → E) :
    ((List.range B).map g).sum = ∑ b ∈ Finset.range B, g b := by
  induction B with
  | zero => simp
  | succ B ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem sum_ite_lt (n m : Nat) (hm : m ≤ n) (t : Nat → E) :
    ∑ l ∈ Finset.range n, (if l < m then t l else 0) = ∑ l ∈ Finset.range m, t l := by
  rw [← Finset.sum_filter]
  congr 1
  ext l; simp; omega

/-- A message's accumulator to its value: the constant enters once, the weights summing to one. -/
theorem finish_sum (c : E) (eq P : Nat → E) (n : Nat) (hsum : ∑ x ∈ Finset.range n, eq x = 1) :
    ∑ x ∈ Finset.range n, (P x - c) * eq x + c = ∑ x ∈ Finset.range n, eq x * P x := by
  have : ∑ x ∈ Finset.range n, (P x - c) * eq x = ∑ x ∈ Finset.range n, eq x * P x -
      c * ∑ x ∈ Finset.range n, eq x := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [this, hsum]; ring

/-- A sum over blocks, lane by lane, reduced: the sum over the rows. -/
theorem reduce_blocks (B : Nat) (v : Vec8) (f : Nat → E)
    (hv : ∀ l < 8, v l = ((List.range B).map fun b ↦ f (8 * b + l)).sum) :
    reduce v = ∑ x ∈ Finset.range (8 * B), f x := by
  rw [reduce_eq, ← sum_blocks, Finset.sum_comm]
  exact Finset.sum_congr rfl fun l hl ↦ by rw [hv l (Finset.mem_range.1 hl), list_sum_range]

theorem ofK_add (a b : K) : ofK (a + b) = ofK a + ofK b := map_add ofKHom a b

theorem sum_zipIdx {α : Type} [Inhabited α] (L : List α) (t : α × Nat → E) :
    ((L.zipIdx).map t).sum = ∑ i ∈ Finset.range L.length, t (L.getD i default, i) := by
  rw [← list_sum_range]
  congr 1
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_range, Nat.zero_add]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h1)]
  rfl

/-- A loop adding three terms per item to three accumulators. -/
theorem foldl_sum3 {β : Type} (L : List β) (f1 f2 f3 : β → Vec8) (init : Vec8 × Vec8 × Vec8)
    (l : Nat) :
    (L.foldl (fun (ps : Vec8 × Vec8 × Vec8) b ↦ (fun l ↦ ps.1 l + f1 b l, fun l ↦ ps.2.1 l + f2 b l,
        fun l ↦ ps.2.2 l + f3 b l)) init).1 l = init.1 l + (L.map (f1 · l)).sum ∧
      (L.foldl (fun (ps : Vec8 × Vec8 × Vec8) b ↦ (fun l ↦ ps.1 l + f1 b l, fun l ↦ ps.2.1 l + f2 b l,
        fun l ↦ ps.2.2 l + f3 b l)) init).2.1 l = init.2.1 l + (L.map (f2 · l)).sum ∧
      (L.foldl (fun (ps : Vec8 × Vec8 × Vec8) b ↦ (fun l ↦ ps.1 l + f1 b l, fun l ↦ ps.2.1 l + f2 b l,
        fun l ↦ ps.2.2 l + f3 b l)) init).2.2 l = init.2.2 l + (L.map (f3 · l)).sum := by
  induction L generalizing init with
  | nil => simp
  | cons b L ih =>
    obtain ⟨h1, h2, h3⟩ := ih (fun l ↦ init.1 l + f1 b l, fun l ↦ init.2.1 l + f2 b l,
      fun l ↦ init.2.2 l + f3 b l)
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    refine ⟨?_, ?_, ?_⟩
    · rw [h1]; ring
    · rw [h2]; ring
    · rw [h3]; ring

/-! ## `message_small` -/

theorem messageSmall_spec {s : Summand} {row : Nat → Nat → E} {half : Nat} {S : State}
    (hrep : StateRep s row half S) (h8 : 2 * half ≤ 8) (eqr : Array E)
    (hsum : ∑ x ∈ Finset.range half, eqr.getD x 0 = 1) (atOne : Bool) :
    messageSmall s S eqr half atOne = msgSem s row eqr half atOne := by
  let A : Nat → Nat → E := fun y ↦ if y < half then row y else fun _ ↦ 0
  let B : Nat → Nat → E := fun y ↦ if y < half then row (y + half) else fun _ ↦ 0
  let LO : Nat → Vec8 := fun c l ↦ if l < half then S c l else 0
  let HI : Nat → Vec8 := fun c l ↦ if l < half then S c (half + l) else 0
  let EQ : Vec8 := fun l ↦ if l < half then eqr.getD l 0 else 0
  have hrow : ∀ y < 2 * half, ∀ j < s.width, S j y = entryE s (row y) j := by
    intro y hy j hj
    have := hrep y hy j hj
    rwa [Nat.div_eq_of_lt (by omega), Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at this
  have k : ∀ l, (blockMessage s.width LO HI EQ atOne (zero8, zero8)).1 l =
        zero8 l + (s.eval (if atOne then B l else A l) - s.constant) * EQ l ∧
      (blockMessage s.width LO HI EQ atOne (zero8, zero8)).2 l =
        zero8 l + s.quad (fun i ↦ A l i + B l i) * EQ l := by
    intro l
    refine blockMessage_spec s LO HI A B EQ atOne (zero8, zero8) l (fun j hj ↦ ?_) (fun j hj ↦ ?_)
    · by_cases h : l < half
      · simp only [LO, A, h, ite_true]; exact hrow _ (by omega) j hj
      · simp only [LO, A, h, ite_false]; exact (entryE_zero s j).symm
    · by_cases h : l < half
      · simp only [HI, B, h, ite_true]; rw [Nat.add_comm]; exact hrow _ (by omega) j hj
      · simp only [HI, B, h, ite_false]; exact (entryE_zero s j).symm
  rw [show messageSmall s S eqr half atOne =
    finish (blockMessage s.width LO HI EQ atOne (zero8, zero8)) s.constant from rfl]
  unfold finish msgSem
  rw [reduce_eq, reduce_eq, Finset.sum_congr rfl fun l _ ↦ (k l).1,
    Finset.sum_congr rfl fun l _ ↦ (k l).2]
  simp only [zero8, zero_add, EQ, mul_ite, mul_zero]
  rw [sum_ite_lt 8 half (by omega), sum_ite_lt 8 half (by omega)]
  congr 1
  · rw [← finish_sum s.constant (fun x ↦ eqr.getD x 0) _ half hsum]
    refine congrArg (· + s.constant) ?_
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hy := Finset.mem_range.1 hy
    by_cases ha : atOne <;> simp [A, B, ha, hy]
  · refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hy := Finset.mem_range.1 hy
    simp [A, B, hy, mul_comm]

/-! ## `expand` -/

theorem expandSmall_spec (s : Summand) (cols : List (Array K)) (eqr : Array E) {half : Nat}
    (h8 : 2 * half ≤ 8) (hsum : ∑ x ∈ Finset.range half, eqr.getD x 0 = 1) :
    StateRep s (rowK cols) half (expandSmall s cols eqr half).1 ∧
      (expandSmall s cols eqr half).2 =
        ((msgSem s (rowK cols) eqr half false).1, (msgSem s (rowK cols) eqr half true).1,
          (msgSem s (rowK cols) eqr half false).2) := by
  have hrep : StateRep s (rowK cols) half (expandSmall s cols eqr half).1 := by
    intro y hy j hj
    rw [Nat.div_eq_of_lt (by omega), Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    exact entries_eq _ _ _ _
  refine ⟨hrep, ?_⟩
  have e : expandSmall s cols eqr half =
      ((expandSmall s cols eqr half).1, (messageSmall s (expandSmall s cols eqr half).1 eqr half false).1,
        (messageSmall s (expandSmall s cols eqr half).1 eqr half true).1,
        (messageSmall s (expandSmall s cols eqr half).1 eqr half false).2) := rfl
  rw [e]
  simp only [messageSmall_spec hrep h8 eqr hsum]

/-- One block's terms of `expand`'s message. -/
theorem expandBlock_spec (s : Summand) (hu : UsedCovers s) (cols : List (Array K)) (eqr : Array E)
    (half b : Nat) (acc : Vec8 × Vec8 × Vec8) (l : Nat) :
    (expandBlock s cols eqr half b acc).1 l =
        acc.1 l + (s.eval (rowK cols (8 * b + l)) - s.constant) * eqr.getD (8 * b + l) 0 ∧
      (expandBlock s cols eqr half b acc).2.1 l =
        acc.2.1 l + (s.eval (rowK cols (8 * b + l + half)) - s.constant) * eqr.getD (8 * b + l) 0 ∧
      (expandBlock s cols eqr half b acc).2.2 l =
        acc.2.2 l + s.quad (fun i ↦ rowK cols (8 * b + l) i + rowK cols (8 * b + l + half) i) *
          eqr.getD (8 * b + l) 0 := by
  have hscr : ∀ (row : Nat), ∀ c ∈ s.used, ofK (scratch s cols row c l) = rowK cols (row + l) c := by
    intro row c hc; simp [scratch, hc, loadK, rowK]
  have hent : ∀ (row : Nat) j, j < s.width →
      entries s (scratch s cols row) j l = entryE s (rowK cols (row + l)) j := by
    intro row j hj
    rw [entries_eq]; exact entryE_congr hu (hscr row) hj
  have hG : ∀ i < s.groups.length, (s.groups.getD i default).1 ∈ s.used := by
    intro i hi
    refine (hu.2 _ ?_).1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem _
  have hright : ∀ (row : Nat) i, i < s.groups.length →
      entries s (scratch s cols row) (2 + 2 * i) l =
        (s.groups.getD i default).2.eval (rowK cols (row + l)) := by
    intro row i hi
    rw [hent row _ (by unfold Summand.width; omega)]
    simp only [entryE, show 2 + 2 * i ≠ 0 by omega, ite_false, show (2 + 2 * i - 1) / 2 = i by omega,
      show (2 + 2 * i - 1) % 2 ≠ 0 by omega]
  have hleft : ∀ (row : Nat) i, i < s.groups.length →
      ofK (scratch s cols row (s.groups.getD i default).1 l) =
        rowK cols (row + l) (s.groups.getD i default).1 :=
    fun row i hi ↦ hscr row _ (hG i hi)
  have hlin : ∀ (row : Nat), entries s (scratch s cols row) 0 l = s.lin.eval (rowK cols (row + l)) := by
    intro row; rw [hent row 0 (by unfold Summand.width; omega)]; simp [entryE]
  obtain ⟨k1, k2, k3⟩ := foldl_sum3 s.groups.zipIdx
    (fun gi l ↦ entries s (scratch s cols (8 * b)) (2 + 2 * gi.2) l * ofK (scratch s cols (8 * b) gi.1.1 l))
    (fun gi l ↦ entries s (scratch s cols (8 * b + half)) (2 + 2 * gi.2) l *
      ofK (scratch s cols (8 * b + half) gi.1.1 l))
    (fun gi l ↦ (entries s (scratch s cols (8 * b)) (2 + 2 * gi.2) l +
      entries s (scratch s cols (8 * b + half)) (2 + 2 * gi.2) l) *
        ofK (scratch s cols (8 * b) gi.1.1 l + scratch s cols (8 * b + half) gi.1.1 l))
    (zero8, zero8, zero8) l
  unfold expandBlock
  simp only
  rw [k1, k2, k3, sum_zipIdx, sum_zipIdx, sum_zipIdx, hlin, hlin]
  simp only [zero8, zero_add, loadE]
  have e' : 8 * b + half + l = 8 * b + l + half := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.sum_congr rfl fun i hi ↦ by
      rw [hright _ _ (Finset.mem_range.1 hi), hleft _ _ (Finset.mem_range.1 hi)]]
    simp only [Summand.eval, quad_eq_sum]
    rw [Finset.sum_congr rfl fun i _ ↦ mul_comm _ _]
    ring
  · rw [Finset.sum_congr rfl fun i hi ↦ by
      rw [hright _ _ (Finset.mem_range.1 hi), hleft _ _ (Finset.mem_range.1 hi)]]
    simp only [Summand.eval, quad_eq_sum, e']
    rw [Finset.sum_congr rfl fun i _ ↦ mul_comm _ _]
    ring
  · rw [Finset.sum_congr rfl fun i hi ↦ by
      rw [hright _ _ (Finset.mem_range.1 hi), hright _ _ (Finset.mem_range.1 hi), ofK_add,
        hleft _ _ (Finset.mem_range.1 hi), hleft _ _ (Finset.mem_range.1 hi)]]
    simp only [quad_eq_sum, e']
    refine congrArg (acc.2.2 l + · * eqr.getD (8 * b + l) 0) (Finset.sum_congr rfl fun i _ ↦ ?_)
    have := Lin.eval_line (s.groups.getD i default).2 (rowK cols (8 * b + l))
      (rowK cols (8 * b + l + half)) 1
    simp only [one_mul] at this
    rw [this]; ring

theorem expandLarge_spec (s : Summand) (hu : UsedCovers s) (cols : List (Array K)) (eqr : Array E)
    {half : Nat} (h8 : 8 ∣ half) (hsum : ∑ x ∈ Finset.range half, eqr.getD x 0 = 1) :
    StateRep s (rowK cols) half (expandLarge s cols eqr half).1 ∧
      (expandLarge s cols eqr half).2 =
        ((msgSem s (rowK cols) eqr half false).1, (msgSem s (rowK cols) eqr half true).1,
          (msgSem s (rowK cols) eqr half false).2) := by
  obtain ⟨B, rfl⟩ := h8
  have hw : 0 < s.width := by unfold Summand.width; omega
  have hB : 8 * B / 8 = B := by omega
  constructor
  · intro y hy j hj
    simp only [expandLarge, hB]
    have hdiv : (y / 8 * s.width + j) / s.width = y / 8 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hj, Nat.zero_add]
    have hmod : (y / 8 * s.width + j) % s.width = j := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
    rw [hdiv, hmod]
    split <;> rw [entries_eq]
    · refine entryE_congr hu (fun c hc ↦ ?_) hj
      simp only [scratch, hc, ite_true, loadK, rowK]
      congr 2; omega
    · refine entryE_congr hu (fun c hc ↦ ?_) hj
      simp only [scratch, hc, ite_true, loadK, rowK]
      rename_i h
      have : B ≤ y / 8 := by
        by_contra h'
        exact h (by nlinarith [Nat.mul_le_mul_right s.width (show y / 8 + 1 ≤ B by omega)])
      congr 2; omega
  · have hacc : ∀ (L : List Nat) (init : Vec8 × Vec8 × Vec8) (l : Nat),
        (L.foldl (fun acc b ↦ expandBlock s cols eqr (8 * B) b acc) init).1 l = init.1 l +
          (L.map fun b ↦ (s.eval (rowK cols (8 * b + l)) - s.constant) * eqr.getD (8 * b + l) 0).sum ∧
        (L.foldl (fun acc b ↦ expandBlock s cols eqr (8 * B) b acc) init).2.1 l = init.2.1 l +
          (L.map fun b ↦ (s.eval (rowK cols (8 * b + l + 8 * B)) - s.constant) *
            eqr.getD (8 * b + l) 0).sum ∧
        (L.foldl (fun acc b ↦ expandBlock s cols eqr (8 * B) b acc) init).2.2 l = init.2.2 l +
          (L.map fun b ↦ s.quad (fun i ↦ rowK cols (8 * b + l) i + rowK cols (8 * b + l + 8 * B) i) *
            eqr.getD (8 * b + l) 0).sum := by
      intro L
      induction L with
      | nil => simp
      | cons b L ih =>
        intro init l
        obtain ⟨h1, h2, h3⟩ := ih (expandBlock s cols eqr (8 * B) b init) l
        obtain ⟨e1, e2, e3⟩ := expandBlock_spec s hu cols eqr (8 * B) b init l
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        refine ⟨?_, ?_, ?_⟩
        · rw [h1, e1]; ring
        · rw [h2, e2]; ring
        · rw [h3, e3]; ring
    simp only [expandLarge, hB, foldl_tasks B taskBlocks (by decide)]
    obtain hacc := fun l ↦ hacc (List.range B) (zero8, zero8, zero8) l
    simp only [zero8, zero_add] at hacc
    simp only [msgSem, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · rw [reduce_blocks B _ (fun x ↦ (s.eval (rowK cols x) - s.constant) * eqr.getD x 0)
        (fun l _ ↦ (hacc l).1)]
      exact finish_sum _ _ _ _ hsum
    · rw [reduce_blocks B _ (fun x ↦ (s.eval (rowK cols (x + 8 * B)) - s.constant) * eqr.getD x 0)
        (fun l _ ↦ (hacc l).2.1)]
      exact finish_sum _ _ _ _ hsum
    · rw [reduce_blocks B _ (fun x ↦ s.quad (fun i ↦ rowK cols x i + rowK cols (x + 8 * B) i) *
        eqr.getD x 0) (fun l _ ↦ (hacc l).2.2)]
      exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _

theorem expand_spec (s : Summand) (hu : UsedCovers s) (cols : List (Array K)) (eqr : Array E)
    (m : Nat) (hsum : ∑ x ∈ Finset.range (2 ^ m), eqr.getD x 0 = 1) :
    StateRep s (rowK cols) (2 ^ m) (expand s cols eqr (2 ^ m)).1 ∧
      (expand s cols eqr (2 ^ m)).2 =
        ((msgSem s (rowK cols) eqr (2 ^ m) false).1, (msgSem s (rowK cols) eqr (2 ^ m) true).1,
          (msgSem s (rowK cols) eqr (2 ^ m) false).2) := by
  unfold expand
  split
  · rename_i h
    have hm : m < 3 := by
      by_contra hm
      have := Nat.pow_le_pow_right (show 0 < 2 by omega) (show 3 ≤ m by omega)
      simp at this; omega
    exact expandSmall_spec s cols eqr (by interval_cases m <;> simp) hsum
  · rename_i h
    have hm : 3 ≤ m := by
      by_contra hm
      interval_cases m <;> simp at h
    exact expandLarge_spec s hu cols eqr ⟨2 ^ (m - 3), by
      rw [show m = 3 + (m - 3) by omega, pow_add]; simp⟩ hsum

end ProverAsm.Model.Table

end
