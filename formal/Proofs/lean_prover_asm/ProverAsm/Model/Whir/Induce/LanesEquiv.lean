module

public import ProverAsm.Model.Whir.Induce.Lanes
public import ProverAsm.Model.Whir.Induce.Dense
public import ProverAsm.Model.Whir.Induce.Writes
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Level 0's lane rounds are the specification's fold rounds

`rounds_eq`: the lane rounds (`LaneRounds.rounds`) are the specification's `foldRoundsA k0 w p`
on the weight table `w` and the stack table `p` they stand for: lane `l`, word `x` at
`x·2^k0 + l` (the low coordinates are the lane bits, as in `basisTableA` and `stackTableA`), the
weight `Σ_t A(l, t)·K_t(x)`, the projections `P(l, t) = Σ_x lane(l, x)·K_t(x)`, and `lift` the
weight of a row of terms.

The invariant (`Rel`) after `j` rounds, `R = 2^(k0-j)` lanes left: the weight table is `A`'s rows
against the terms, the rows of `P` (zero past the lanes that carry data) are the stack table's
lanes against the terms, the stack table is zero past those lanes, and it is the stack table's
lanes weighted by `eqTable rs`. A round's message is then the specification's round polynomial
(`message_eq`), and a fold keeps the invariant (`rel_fold`).
-/

@[expose] public section

namespace ProverAsm.Model.Whir.Induce

open LeanVM.Parameters LeanVM.Prover Finset

/-! ## Scripts, sums and tables -/

theorem Script.bind_assoc {α β γ : Type} (s : Script α) (f : α → Script β) (g : β → Script γ) :
    (s.bind f).bind g = s.bind fun a ↦ (f a).bind g := by
  induction s with
  | ret a => rfl
  | send x k ih => simp only [Script.bind, ih]
  | sample k ih => simp only [Script.bind, ih]
  | grind k ih => simp only [Script.bind, ih]
  | commit w k ih => simp only [Script.bind, ih]
  | query k ih => simp only [Script.bind, ih]

theorem sumRange_eq (n : Nat) (f : Nat → E) : sumRange n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => rw [sumRange, Nat.fold_succ, ← sumRange, ih, sum_range_succ]

theorem sum_range_mul (A B : Nat) (f : Nat → E) :
    ∑ u ∈ range (A * B), f u = ∑ x ∈ range A, ∑ m ∈ range B, f (x * B + m) := by
  induction A with
  | zero => simp
  | succ A ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

theorem foldl_pair_add (f g : Nat → E) (n : Nat) (a b : E) :
    (List.range n).foldl (fun (acc : E × E) m ↦ (acc.1 + f m, acc.2 + g m)) (a, b) =
      (a + ∑ m ∈ range n, f m, b + ∑ m ∈ range n, g m) := by
  induction n generalizing a b with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.foldl_append, ih]; simp [sum_range_succ, add_assoc]

/-- `sumCoeffs 3` of three coefficients each: the three sums. -/
theorem sumCoeffs_three (n : Nat) (x y z : Nat → E) :
    sumCoeffs 3 n (fun u ↦ [x u, y u, z u]) = [∑ u ∈ range n, x u, ∑ u ∈ range n, y u, ∑ u ∈ range n, z u] := by
  rw [sumCoeffs]
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, ih]; simp [addCoeffs, sum_range_succ]

theorem eqTable_append (rs : List E) (r : E) :
    eqTable (rs ++ [r]) = (eqTable rs).map (· * (1 + r)) ++ (eqTable rs).map (· * r) := by
  simp [eqTable, List.foldl_append]

theorem size_eqTable : ∀ rs : List E, (eqTable rs).size = 2 ^ rs.length := by
  intro rs
  induction rs using List.reverseRecOn with
  | nil => rfl
  | append_singleton rs r ih => rw [eqTable_append]; simp [ih, pow_succ, mul_two]

theorem eqTable_append_getD (rs : List E) (r : E) (l : Nat) (hl : l < 2 ^ (rs.length + 1)) :
    (eqTable (rs ++ [r])).getD l 0 =
      if l < 2 ^ rs.length then (eqTable rs).getD l 0 * (1 + r) else (eqTable rs).getD (l - 2 ^ rs.length) 0 * r := by
  have hs := size_eqTable rs
  rw [eqTable_append]
  split
  · rename_i h1
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_append_left (show l < ((eqTable rs).map _).size by simpa [hs]),
      h1, hs]
  · rename_i h1
    rw [pow_succ] at hl
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_append_right (show ((eqTable rs).map _).size ≤ l by simp [hs]; omega),
      hs, show l - 2 ^ rs.length < 2 ^ rs.length by omega]

theorem foldPairsA_getD (r : E) (t : Array E) (i : Nat) (hi : i < t.size / 2) :
    (foldPairsA r t).getD i 0 = t.getD (2 * i) 0 * (1 + r) + t.getD (2 * i + 1) 0 * r := by
  simp [foldPairsA, Array.getD_eq_getD_getElem?, hi, show 2 * i < t.size by omega,
    show 2 * i + 1 < t.size by omega]

theorem size_foldPairsA (r : E) (t : Array E) : (foldPairsA r t).size = t.size / 2 := by
  simp [foldPairsA]

theorem foldRows_getD (rows : Array E) (w : Nat) (hw : 0 < w) (r : E) (m t : Nat) (ht : t < w)
    (hm : m < (rows.size + 2 * w - 1) / (2 * w)) :
    (foldRows rows w r).getD (m * w + t) 0 =
      rows.getD (2 * m * w + t) 0 + r * (rows.getD (2 * m * w + t) 0 + rows.getD (2 * m * w + w + t) 0) := by
  have hi : m * w + t < (rows.size + 2 * w - 1) / (2 * w) * w := by
    have := Nat.mul_le_mul_right w (show m + 1 ≤ (rows.size + 2 * w - 1) / (2 * w) by omega)
    rw [Nat.succ_mul] at this; omega
  have hd : (m * w + t) / w = m := by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt ht, Nat.zero_add]
  have hmd : (m * w + t) % w = t := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
  simp [foldRows, Array.getD_eq_getD_getElem?, hi, hd, hmd]

theorem foldRows_getD_out (rows : Array E) (w : Nat) (r : E) (i : Nat)
    (hi : (rows.size + 2 * w - 1) / (2 * w) * w ≤ i) : (foldRows rows w r).getD i 0 = 0 := by
  simp [foldRows, Array.getD_eq_getD_getElem?, show ¬ i < (rows.size + 2 * w - 1) / (2 * w) * w by omega]

theorem size_foldRows (rows : Array E) (w : Nat) (r : E) :
    (foldRows rows w r).size = (rows.size + 2 * w - 1) / (2 * w) * w := by simp [foldRows]

/-! ## The invariant -/

/-- After `j` rounds, `2^(k0-j)` lanes left, `nP` rows of `P`. -/
structure Rel (k0 lv nT : Nat) (kern : Nat → Nat → E) (stack : Array K) (p0 : Array E) (j nP : Nat)
    (st : Array E × Array E) (lr : LaneRounds) : Prop where
  stack : lr.stack = stack
  lb : lr.laneBlock = 2 ^ lv
  nt : lr.nTerms = nT
  rsLen : lr.rs.length = j
  aSize : lr.a.size = 2 ^ (k0 - j) * nT
  pSize : lr.p.size = nP * nT
  nPle : nP ≤ 2 ^ (k0 - j)
  wSize : st.1.size = 2 ^ (k0 - j) * 2 ^ lv
  sSize : st.2.size = 2 ^ (k0 - j) * 2 ^ lv
  w : ∀ x < 2 ^ lv, ∀ l < 2 ^ (k0 - j),
    st.1.getD (x * 2 ^ (k0 - j) + l) 0 = ∑ t ∈ range nT, lr.a.getD (l * nT + t) 0 * kern t x
  P : ∀ l < 2 ^ (k0 - j), ∀ t < nT,
    lr.p.getD (l * nT + t) 0 = ∑ x ∈ range (2 ^ lv), st.2.getD (x * 2 ^ (k0 - j) + l) 0 * kern t x
  zero : ∀ x < 2 ^ lv, ∀ l < 2 ^ (k0 - j), nP ≤ l → st.2.getD (x * 2 ^ (k0 - j) + l) 0 = 0
  eq : ∀ x < 2 ^ lv, ∀ l < 2 ^ (k0 - j), st.2.getD (x * 2 ^ (k0 - j) + l) 0 =
    ∑ l0 ∈ range (2 ^ j), (eqTable lr.rs).getD l0 0 * p0.getD (x * 2 ^ k0 + l * 2 ^ j + l0) 0

/-! ## The round's message -/

theorem prodRound_eq (st : Array E × Array E) :
    prodRound st = [∑ u ∈ range (st.1.size / 2), st.1.getD (2 * u) 0 * st.2.getD (2 * u) 0,
      ∑ u ∈ range (st.1.size / 2), (st.1.getD (2 * u) 0 * (st.2.getD (2 * u) 0 + st.2.getD (2 * u + 1) 0) +
        (st.1.getD (2 * u) 0 + st.1.getD (2 * u + 1) 0) * st.2.getD (2 * u) 0),
      ∑ u ∈ range (st.1.size / 2), (st.1.getD (2 * u) 0 + st.1.getD (2 * u + 1) 0) *
        (st.2.getD (2 * u) 0 + st.2.getD (2 * u + 1) 0)] :=
  sumCoeffs_three _ _ _ _

/-- The terms against a word, summed over the words: the term's coefficient against the word's
projection. -/
theorem sum_kernel (nT L : Nat) (A : Nat → E) (S : Nat → E) (kern : Nat → Nat → E) :
    ∑ x ∈ range L, (∑ t ∈ range nT, A t * kern t x) * S x = ∑ t ∈ range nT, (∑ x ∈ range L, S x * kern t x) * A t := by
  simp only [sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun t _ ↦ sum_congr rfl fun x _ ↦ by ring

theorem foldl_add_range' (f : Nat → E) (n : Nat) :
    (List.range n).foldl (fun s t ↦ s + f t) 0 = ∑ t ∈ range n, f t := by
  rw [foldl_add_range, zero_add]

theorem two_pow_pred (k0 j : Nat) (hj : j < k0) : 2 ^ (k0 - j) = 2 * 2 ^ (k0 - (j + 1)) := by
  rw [← pow_succ']; congr 1; omega

/-- **A round's message is the specification's round polynomial.** -/
theorem message_eq (k0 lv nT : Nat) (hT : 0 < nT) (kern : Nat → Nat → E) (stack : Array K) (p0 : Array E)
    (j nP : Nat) (hj : j < k0) (st : Array E × Array E) (lr : LaneRounds)
    (h : Rel k0 lv nT kern stack p0 j nP st lr) :
    lr.message = (∑ u ∈ range (st.1.size / 2), st.1.getD (2 * u) 0 * st.2.getD (2 * u) 0,
      ∑ u ∈ range (st.1.size / 2), (st.1.getD (2 * u) 0 + st.1.getD (2 * u + 1) 0) *
        (st.2.getD (2 * u) 0 + st.2.getD (2 * u + 1) 0)) := by
  have hR := two_pow_pred k0 j hj
  have hsz : st.1.size / 2 = 2 ^ lv * 2 ^ (k0 - (j + 1)) := by
    rw [h.wSize, hR, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide), Nat.mul_comm]
  have hidx : ∀ x m, 2 * (x * 2 ^ (k0 - (j + 1)) + m) = x * 2 ^ (k0 - j) + 2 * m := fun x m ↦ by rw [hR]; ring
  have hidx1 : ∀ x m, 2 * (x * 2 ^ (k0 - (j + 1)) + m) + 1 = x * 2 ^ (k0 - j) + (2 * m + 1) :=
    fun x m ↦ by rw [hR]; ring
  have hodd : ∀ m t, 2 * m * nT + nT + t = (2 * m + 1) * nT + t := fun m t ↦ by ring
  -- The rows of `P` past the data are zero.
  have hPz : ∀ l, nP ≤ l → ∀ t, lr.p.getD (l * nT + t) 0 = 0 := fun l hl t ↦ by
    simp only [Array.getD_eq_getD_getElem?]
    rw [Array.getElem?_eq_none (by rw [h.pSize]; have := Nat.mul_le_mul_right nT hl; omega)]
    rfl
  -- The Rust's pairs: the rows of `A` paired, those past `P`'s rows adding nothing.
  have hpairs : ∀ (F : Nat → E), (∀ m, nP ≤ 2 * m → F m = 0) →
      ∑ m ∈ range (min (lr.a.size / (2 * nT)) ((lr.p.size + 2 * nT - 1) / (2 * nT))), F m =
        ∑ m ∈ range (2 ^ (k0 - (j + 1))), F m := by
    intro F hF
    have hA : lr.a.size / (2 * nT) = 2 ^ (k0 - (j + 1)) := by
      rw [h.aSize, hR, show 2 * 2 ^ (k0 - (j + 1)) * nT = 2 ^ (k0 - (j + 1)) * (2 * nT) by ring,
        Nat.mul_div_cancel _ (by omega)]
    rw [hA, ← sum_range_add_sum_Ico F (Nat.min_le_left (2 ^ (k0 - (j + 1))) ((lr.p.size + 2 * nT - 1) / (2 * nT))),
      sum_eq_zero (s := Ico _ _) (fun m hm ↦ ?_), add_zero]
    have hm := mem_Ico.mp hm
    apply hF
    by_contra hlt
    have : m < (lr.p.size + 2 * nT - 1) / (2 * nT) := by
      rw [h.pSize]
      apply Nat.lt_of_succ_le
      rw [Nat.le_div_iff_mul_le (by omega)]
      have h1 := Nat.mul_le_mul_right nT (show 2 * m + 1 ≤ nP by omega)
      have h2 : (m + 1) * (2 * nT) = (2 * m + 1) * nT + nT := by ring
      rw [Nat.succ_eq_add_one, h2]
      omega
    omega
  -- The specification's sums, lane pair by lane pair.
  have hw : ∀ x < 2 ^ lv, ∀ l < 2 ^ (k0 - j),
      st.1.getD (x * 2 ^ (k0 - j) + l) 0 = ∑ t ∈ range nT, lr.a.getD (l * nT + t) 0 * kern t x := h.w
  have hP : ∀ l < 2 ^ (k0 - j), ∀ t < nT,
      lr.p.getD (l * nT + t) 0 = ∑ x ∈ range (2 ^ lv), st.2.getD (x * 2 ^ (k0 - j) + l) 0 * kern t x := h.P
  rw [LaneRounds.message, foldl_pair_add, zero_add, zero_add]
  simp only [foldl_add_range', h.nt]
  rw [hpairs _ (fun m hm ↦ sum_eq_zero fun t _ ↦ by rw [hPz _ hm, zero_mul]),
    hpairs _ (fun m hm ↦ sum_eq_zero fun t _ ↦ by rw [hodd, hPz _ hm, hPz _ (by omega), add_zero, zero_mul]),
    hsz, sum_range_mul, sum_range_mul]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> conv_rhs => rw [sum_comm]
  all_goals symm; refine sum_congr rfl fun m hm ↦ ?_
  · have hm2 : 2 * m < 2 ^ (k0 - j) := by rw [hR]; have := mem_range.mp hm; omega
    rw [sum_congr rfl fun x hx ↦ by rw [hidx, hw x (mem_range.mp hx) _ hm2], sum_kernel]
    exact sum_congr rfl fun t ht ↦ by rw [hP _ hm2 t (mem_range.mp ht)]
  · have hm2 : 2 * m + 1 < 2 ^ (k0 - j) := by rw [hR]; have := mem_range.mp hm; omega
    rw [sum_congr rfl fun x hx ↦ by
      rw [hidx, Nat.add_assoc (x * 2 ^ (k0 - j)) (2 * m) 1, hw x (mem_range.mp hx) _ (by omega),
        hw x (mem_range.mp hx) _ hm2, ← sum_add_distrib]]
    simp only [← add_mul]
    rw [sum_kernel nT (2 ^ lv) (fun t ↦ lr.a.getD (2 * m * nT + t) 0 + lr.a.getD ((2 * m + 1) * nT + t) 0)
      (fun x ↦ st.2.getD (x * 2 ^ (k0 - j) + 2 * m) 0 + st.2.getD (x * 2 ^ (k0 - j) + (2 * m + 1)) 0) kern]
    refine sum_congr rfl fun t ht ↦ ?_
    rw [hodd, hP _ (by omega) t (mem_range.mp ht), hP _ hm2 t (mem_range.mp ht)]
    simp only [add_mul, sum_add_distrib]

/-! ## A round's fold -/

theorem ceil_half (q w : Nat) (hw : 0 < w) : (q * w + 2 * w - 1) / (2 * w) = (q + 1) / 2 := by
  rcases Nat.even_or_odd' q with ⟨s, rfl | rfl⟩
  · rw [show (2 * s + 1) / 2 = s by omega]
    apply Nat.div_eq_of_lt_le
    · have : s * (2 * w) = 2 * s * w := by ring
      omega
    · have : (s + 1) * (2 * w) = 2 * s * w + 2 * w := by ring
      omega
  · rw [show (2 * s + 1 + 1) / 2 = s + 1 by omega]
    apply Nat.div_eq_of_lt_le
    · have : (s + 1) * (2 * w) = (2 * s + 1) * w + w := by ring
      omega
    · have : (s + 1 + 1) * (2 * w) = (2 * s + 1) * w + 3 * w := by ring
      omega

/-- `fold_rows` at any row of a table of whole rows: past the rows, both rows read zero. -/
theorem foldRows_getD' (rows : Array E) (w : Nat) (hw : 0 < w) (q : Nat) (hs : rows.size = q * w) (r : E)
    (m t : Nat) (ht : t < w) :
    (foldRows rows w r).getD (m * w + t) 0 =
      rows.getD (2 * m * w + t) 0 + r * (rows.getD (2 * m * w + t) 0 + rows.getD (2 * m * w + w + t) 0) := by
  by_cases hm : m < (rows.size + 2 * w - 1) / (2 * w)
  · exact foldRows_getD rows w hw r m t ht hm
  · rw [hs, ceil_half q w hw] at hm
    rw [foldRows_getD_out _ _ _ _ (by
      rw [hs, ceil_half q w hw]; have := Nat.mul_le_mul_right w (show (q + 1) / 2 ≤ m by omega); omega)]
    have hz : ∀ i, q * w ≤ i → rows.getD i 0 = 0 := fun i hi ↦ by
      simp only [Array.getD_eq_getD_getElem?]; rw [Array.getElem?_eq_none (by omega)]; rfl
    have hq := Nat.mul_le_mul_right w (show q ≤ 2 * m by omega)
    rw [hz _ (by omega), hz _ (by omega)]
    simp

/-- **A fold keeps the invariant.** -/
theorem rel_fold (k0 lv nT : Nat) (hT : 0 < nT) (kern : Nat → Nat → E) (stack : Array K) (p0 : Array E)
    (j nP : Nat) (hj : j < k0) (st : Array E × Array E) (lr : LaneRounds)
    (h : Rel k0 lv nT kern stack p0 j nP st lr) (r : E) :
    Rel k0 lv nT kern stack p0 (j + 1) ((nP + 1) / 2) (prodFold st r) (lr.fold r) := by
  have hR := two_pow_pred k0 j hj
  have hidx : ∀ x l, 2 * (x * 2 ^ (k0 - (j + 1)) + l) = x * 2 ^ (k0 - j) + 2 * l := fun x l ↦ by rw [hR]; ring
  have hodd : ∀ m t, 2 * m * nT + nT + t = (2 * m + 1) * nT + t := fun m t ↦ by ring
  have hsz : ∀ (t : Array E), t.size = 2 ^ (k0 - j) * 2 ^ lv → t.size / 2 = 2 ^ (k0 - (j + 1)) * 2 ^ lv :=
    fun t ht ↦ by rw [ht, hR, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  have hfp : ∀ (t : Array E), t.size = 2 ^ (k0 - j) * 2 ^ lv → ∀ x < 2 ^ lv, ∀ l < 2 ^ (k0 - (j + 1)),
      (foldPairsA r t).getD (x * 2 ^ (k0 - (j + 1)) + l) 0 =
        t.getD (x * 2 ^ (k0 - j) + 2 * l) 0 * (1 + r) + t.getD (x * 2 ^ (k0 - j) + (2 * l + 1)) 0 * r := by
    intro t ht x hx l hl
    rw [foldPairsA_getD _ _ _ (by
      rw [hsz t ht]
      have := Nat.mul_le_mul_right (2 ^ (k0 - (j + 1))) (show x + 1 ≤ 2 ^ lv by omega)
      rw [Nat.succ_mul, Nat.mul_comm (2 ^ lv)] at this; omega), hidx, Nat.add_assoc]
  have ha : (lr.fold r).a = foldRows lr.a nT r := by simp [LaneRounds.fold, h.nt]
  have hp : (lr.fold r).p = foldRows lr.p nT r := by simp [LaneRounds.fold, h.nt]
  have hA : ∀ l t, t < nT → (lr.fold r).a.getD (l * nT + t) 0 =
      lr.a.getD (2 * l * nT + t) 0 + r * (lr.a.getD (2 * l * nT + t) 0 + lr.a.getD ((2 * l + 1) * nT + t) 0) :=
    fun l t ht ↦ by rw [ha, foldRows_getD' _ _ hT _ (by rw [h.aSize]) _ _ _ ht, hodd]
  have hPf : ∀ l t, t < nT → (lr.fold r).p.getD (l * nT + t) 0 =
      lr.p.getD (2 * l * nT + t) 0 + r * (lr.p.getD (2 * l * nT + t) 0 + lr.p.getD ((2 * l + 1) * nT + t) 0) :=
    fun l t ht ↦ by rw [hp, foldRows_getD' _ _ hT _ h.pSize _ _ _ ht, hodd]
  refine ⟨h.stack, h.lb, h.nt, by simp [LaneRounds.fold, h.rsLen], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ha, size_foldRows, h.aSize, hR, Nat.mul_assoc, show 2 * (2 ^ (k0 - (j + 1)) * nT) = (2 * 2 ^ (k0 - (j + 1))) * nT by ring,
      ceil_half _ _ hT, show (2 * 2 ^ (k0 - (j + 1)) + 1) / 2 = 2 ^ (k0 - (j + 1)) by omega]
  · rw [hp, size_foldRows, h.pSize, ceil_half _ _ hT]
  · have := h.nPle; rw [hR] at this; omega
  · exact hsz _ h.wSize ▸ size_foldPairsA r st.1
  · exact hsz _ h.sSize ▸ size_foldPairsA r st.2
  · intro x hx l hl
    have hl2 : 2 * l + 1 < 2 ^ (k0 - j) := by rw [hR]; omega
    simp only [prodFold]
    rw [hfp _ h.wSize x hx l hl, h.w x hx _ (by omega), h.w x hx _ hl2, sum_mul, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun t ht ↦ by rw [hA l t (mem_range.mp ht)]; ring
  · intro l hl t ht
    have hl2 : 2 * l + 1 < 2 ^ (k0 - j) := by rw [hR]; omega
    simp only [prodFold]
    rw [sum_congr rfl fun x hx ↦ by rw [hfp _ h.sSize x (mem_range.mp hx) l hl], hPf l t ht,
      h.P _ (by omega) t ht, h.P _ hl2 t ht]
    have e : ∀ (f g : Nat → E), (∑ x ∈ range (2 ^ lv), f x) + r * ((∑ x ∈ range (2 ^ lv), f x) +
        ∑ x ∈ range (2 ^ lv), g x) = ∑ x ∈ range (2 ^ lv), (f x + r * (f x + g x)) := by
      intro f g; simp only [mul_add, mul_sum, sum_add_distrib]
    refine (e (fun x ↦ st.2.getD (x * 2 ^ (k0 - j) + 2 * l) 0 * kern t x)
      (fun x ↦ st.2.getD (x * 2 ^ (k0 - j) + (2 * l + 1)) 0 * kern t x)).trans ?_
    exact sum_congr rfl fun x _ ↦ by ring
  · intro x hx l hl hle
    simp only [prodFold]
    rw [hfp _ h.sSize x hx l hl, h.zero x hx _ (by omega) (by omega), h.zero x hx _ (by rw [hR]; omega) (by omega)]
    simp
  · intro x hx l hl
    simp only [prodFold]
    have hrs : (lr.fold r).rs = lr.rs ++ [r] := rfl
    rw [hfp _ h.sSize x hx l hl, h.eq x hx _ (by omega), h.eq x hx _ (by rw [hR]; omega), hrs, pow_succ, mul_two,
      sum_range_add, sum_mul, sum_mul]
    have hlen := h.rsLen
    refine congrArg₂ (· + ·) ?_ ?_
    · refine sum_congr rfl fun l0 hl0 ↦ ?_
      rw [eqTable_append_getD _ _ _ (by rw [hlen, pow_succ]; have := mem_range.mp hl0; omega), hlen,
        ite_of_pos (mem_range.mp hl0)]
      rw [show x * 2 ^ k0 + l * (2 ^ j + 2 ^ j) + l0 = x * 2 ^ k0 + 2 * l * 2 ^ j + l0 by ring]
      ring
    · refine sum_congr rfl fun l0 hl0 ↦ ?_
      rw [eqTable_append_getD _ _ _ (by rw [hlen, pow_succ]; have := mem_range.mp hl0; omega), hlen,
        ite_of_neg (by omega), Nat.add_sub_cancel_left]
      rw [show x * 2 ^ k0 + l * (2 ^ j + 2 ^ j) + (2 ^ j + l0) = x * 2 ^ k0 + (2 * l + 1) * 2 ^ j + l0 by ring]
      ring

/-! ## The folded lane -/

theorem ofFn_getD {n : Nat} (f : Fin n → E) (i : Nat) (hi : i < n) : (Array.ofFn f).getD i 0 = f ⟨i, hi⟩ := by
  simp [Array.getD_eq_getD_getElem?, hi]

theorem foldLanes_acc (stack : Array K) (lb c len : Nat) (wts : Array E) : ∀ nL,
    ((List.range nL).foldl (fun (acc : Array E) l ↦
      Array.ofFn (n := len) fun i ↦
        acc.getD i.val 0 + wts.getD l 0 * ofK (stack.getD (l * lb + c * (8 * laneChunk) + i.val) 0))
      (Array.replicate len 0)).size = len ∧ ∀ i < len,
    ((List.range nL).foldl (fun (acc : Array E) l ↦
      Array.ofFn (n := len) fun i ↦
        acc.getD i.val 0 + wts.getD l 0 * ofK (stack.getD (l * lb + c * (8 * laneChunk) + i.val) 0))
      (Array.replicate len 0)).getD i 0 =
      ∑ l ∈ range nL, wts.getD l 0 * ofK (stack.getD (l * lb + (c * (8 * laneChunk) + i)) 0)
  | 0 => ⟨by simp, fun i hi ↦ by simp [Array.getD_eq_getD_getElem?, hi]⟩
  | nL + 1 => by
    obtain ⟨h1, h2⟩ := foldLanes_acc stack lb c len wts nL
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨by simp, fun i hi ↦ ?_⟩
    rw [sum_range_succ, ofFn_getD _ _ hi, h2 i hi, Nat.add_assoc]

/-- **`fold_lanes`**: output `i` is `Σ_l weights[l]·lane_l[i]` over the lanes that have a weight. -/
theorem foldLanes_spec (stack : Array K) (lb : Nat) (wts : Array E) :
    (foldLanes stack lb wts).size = lb ∧ ∀ i < lb, (foldLanes stack lb wts).getD i 0 =
      ∑ l ∈ range (min (stack.size / lb) wts.size), wts.getD l 0 * ofK (stack.getD (l * lb + i) 0) := by
  set V : Nat → E := fun i ↦
    ∑ l ∈ range (min (stack.size / lb) wts.size), wts.getD l 0 * ofK (stack.getD (l * lb + i) 0)
  have hch : 0 < 8 * laneChunk := by decide
  have hall : ∀ C, (List.range C).foldl (fun out c ↦
      let len := min (8 * laneChunk) (lb - c * (8 * laneChunk))
      let acc := (List.range (min (stack.size / lb) wts.size)).foldl (fun (acc : Array E) l ↦
        Array.ofFn (n := len) fun i ↦
          acc.getD i.val 0 + wts.getD l 0 * ofK (stack.getD (l * lb + c * (8 * laneChunk) + i.val) 0))
        (Array.replicate len 0)
      (List.range len).foldl (fun out i ↦ out.set! (c * (8 * laneChunk) + i) (acc.getD i 0)) out)
      (Array.replicate lb 0) |> fun out ↦ out.size = lb ∧ ∀ i < min lb (C * (8 * laneChunk)), out.getD i 0 = V i := by
    intro C
    induction C with
    | zero => exact ⟨by simp, fun i hi ↦ absurd hi (by simp)⟩
    | succ C ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨hs, hv⟩ := ih
      generalize (List.range C).foldl _ _ = out at hs hv ⊢
      obtain ⟨ha1, ha2⟩ := foldLanes_acc stack lb C (min (8 * laneChunk) (lb - C * (8 * laneChunk))) wts
        (min (stack.size / lb) wts.size)
      have hw := foldl_set_getD (fun i ↦ C * (8 * laneChunk) + i) (fun i ↦ ((List.range (min (stack.size / lb) wts.size)).foldl
          (fun (acc : Array E) l ↦ Array.ofFn (n := min (8 * laneChunk) (lb - C * (8 * laneChunk))) fun i ↦
            acc.getD i.val 0 + wts.getD l 0 * ofK (stack.getD (l * lb + C * (8 * laneChunk) + i.val) 0))
          (Array.replicate (min (8 * laneChunk) (lb - C * (8 * laneChunk))) 0)).getD i 0) V 0
        (List.range (min (8 * laneChunk) (lb - C * (8 * laneChunk)))) out
        (fun i hi ↦ by have := List.mem_range.mp hi; rw [hs]; omega)
        (fun i hi ↦ ha2 i (List.mem_range.mp hi))
      refine ⟨by rw [size_foldl_set, hs], fun i hi ↦ ?_⟩
      by_cases hc : ∃ x ∈ List.range (min (8 * laneChunk) (lb - C * (8 * laneChunk))), C * (8 * laneChunk) + x = i
      · exact (hw i).1 hc
      · rw [(hw i).2 hc]
        apply hv
        rw [Nat.succ_mul] at hi
        by_contra hn
        exact hc ⟨i - C * (8 * laneChunk), List.mem_range.mpr (by omega), by omega⟩
  obtain ⟨hs, hv⟩ := hall ((lb + 8 * laneChunk - 1) / (8 * laneChunk))
  refine ⟨hs, fun i hi ↦ hv i ?_⟩
  have h1 := Nat.div_add_mod (lb + 8 * laneChunk - 1) (8 * laneChunk)
  have h2 := Nat.mod_lt (lb + 8 * laneChunk - 1) hch
  have : lb ≤ (lb + 8 * laneChunk - 1) / (8 * laneChunk) * (8 * laneChunk) := by rw [Nat.mul_comm]; omega
  omega

/-! ## The rounds -/

theorem array_ext_getD (a b : Array E) (hs : a.size = b.size) (h : ∀ i < a.size, a.getD i 0 = b.getD i 0) :
    a = b := by
  apply Array.ext hs
  intro i h1 h2
  have := h i h1
  rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1, Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem h2, Option.getD_some, Option.getD_some] at this

/-- The context of the rounds: `lift` lifts a row of terms, and the stack table `p0` is the
stack's `nL` lanes. -/
structure LaneCtx (k0 lv nT : Nat) (kern : Nat → Nat → E) (stack : Array K) (nL : Nat) (p0 : Array E)
    (lift : Array E → Array E) : Prop where
  hT : 0 < nT
  stackSize : stack.size = nL * 2 ^ lv
  nLle : nL ≤ 2 ^ k0
  liftSize : ∀ a, (lift a).size = 2 ^ lv
  lift : ∀ a, ∀ x < 2 ^ lv, (lift a).getD x 0 = sumRange nT fun t ↦ a.getD t 0 * kern t x
  p0 : ∀ x < 2 ^ lv, ∀ l < 2 ^ k0,
    p0.getD (x * 2 ^ k0 + l) 0 = if l < nL then ofK (stack.getD (l * 2 ^ lv + x) 0) else 0

/-- **After the rounds, `finish` is the tables.** -/
theorem finish_rel (k0 lv nT : Nat) (kern : Nat → Nat → E) (stack : Array K) (nL : Nat) (p0 : Array E)
    (lift : Array E → Array E) (c : LaneCtx k0 lv nT kern stack nL p0 lift) (nP : Nat) (st : Array E × Array E)
    (lr : LaneRounds) (h : Rel k0 lv nT kern stack p0 k0 nP st lr) : st = lr.finish lift := by
  have h1 : 2 ^ (k0 - k0) = 1 := by simp
  refine Prod.ext (array_ext_getD _ _ (by simp only [LaneRounds.finish, c.liftSize]; rw [h.wSize, h1, Nat.one_mul]) fun x hx ↦ ?_)
    (array_ext_getD _ _ ?_ fun x hx ↦ ?_)
  · rw [h.wSize, h1, Nat.one_mul] at hx
    have := h.w x hx 0 (by rw [h1]; decide)
    rw [h1, Nat.mul_one, Nat.add_zero] at this
    rw [this, LaneRounds.finish, c.lift _ x hx, sumRange_eq]
    simp
  · rw [h.sSize, h1, Nat.one_mul, LaneRounds.finish, (foldLanes_spec _ _ _).1, h.lb]
  · rw [h.sSize, h1, Nat.one_mul] at hx
    have := h.eq x hx 0 (by rw [h1]; decide)
    rw [h1, Nat.mul_one, Nat.add_zero, Nat.zero_mul, Nat.add_zero] at this
    rw [this, LaneRounds.finish, (foldLanes_spec _ _ _).2 x (by rw [h.lb]; exact hx), h.lb, h.stack,
      size_eqTable, h.rsLen, c.stackSize, Nat.mul_div_cancel _ (Nat.two_pow_pos _), Nat.min_eq_left c.nLle,
      ← sum_range_add_sum_Ico _ c.nLle, sum_eq_zero (s := Ico _ _) (fun l hl ↦ ?_), add_zero]
    · exact sum_congr rfl fun l hl ↦ by rw [c.p0 x hx l (by have := mem_range.mp hl; have := c.nLle; omega),
        ite_of_pos (mem_range.mp hl)]
    · rw [c.p0 x hx l (mem_Ico.mp hl).2, ite_of_neg (by have := (mem_Ico.mp hl).1; omega), mul_zero]

/-- The rounds from an invariant state. -/
theorem rounds_rel (k0 lv nT : Nat) (kern : Nat → Nat → E) (stack : Array K) (nL : Nat) (p0 : Array E)
    (lift : Array E → Array E) (c : LaneCtx k0 lv nT kern stack nL p0 lift) :
    ∀ n j nP st lr, n + j = k0 → Rel k0 lv nT kern stack p0 j nP st lr →
      (sumcheckBy prodRound prodFold (List.replicate n none) st).bind (fun r ↦ .ret r.2) =
        LaneRounds.rounds lift n lr
  | 0, j, nP, st, lr, hn, h => by
    rw [show j = k0 by omega] at h
    exact congrArg Script.ret (finish_rel k0 lv nT kern stack nL p0 lift c nP st lr h)
  | n + 1, j, nP, st, lr, hn, h => by
    have hj : j < k0 := by omega
    rw [List.replicate_succ, sumcheckBy, Script.bind_assoc, LaneRounds.rounds,
      message_eq k0 lv nT c.hT kern stack p0 j nP hj st lr h, prodRound_eq]
    simp only [wire, List.headD, List.drop]
    congr 1
    funext u
    show Script.sample _ = Script.sample _
    congr 1
    funext r
    rw [Script.bind_assoc]
    simp only [Script.bind]
    rw [Script.bind_assoc]
    exact rounds_rel k0 lv nT kern stack nL p0 lift c n (j + 1) ((nP + 1) / 2) _ _ (by omega)
      (rel_fold k0 lv nT c.hT kern stack p0 j nP hj st lr h r)

/-- **Level 0's lane rounds are the specification's fold rounds**: on the weight table `w`
(`A`'s rows against the terms) and the stack table `p` (`p0`), with the projections `P` of the
stack's `nL` lanes, the `k0` rounds of `LaneRounds` are `foldRoundsA k0 w p`. -/
theorem rounds_eq (k0 lv nT : Nat) (kern : Nat → Nat → E) (stack : Array K) (nL : Nat) (p : Array E)
    (lift : Array E → Array E) (c : LaneCtx k0 lv nT kern stack nL p lift) (a P w : Array E)
    (ha : a.size = 2 ^ k0 * nT) (hPs : P.size = nL * nT)
    (hP : ∀ l < nL, ∀ t < nT, P.getD (l * nT + t) 0 =
      sumRange (2 ^ lv) fun x ↦ ofK (stack.getD (l * 2 ^ lv + x) 0) * kern t x)
    (hws : w.size = 2 ^ (k0 + lv)) (hps : p.size = 2 ^ (k0 + lv))
    (hw : ∀ x < 2 ^ lv, ∀ l < 2 ^ k0, w.getD (x * 2 ^ k0 + l) 0 = sumRange nT fun t ↦ a.getD (l * nT + t) 0 * kern t x) :
    foldRoundsA k0 w p = LaneRounds.rounds lift k0 (LaneRounds.new stack (2 ^ lv) nT a P) := by
  rw [foldRoundsA]
  have hpz : ∀ l, nL ≤ l → ∀ t, P.getD (l * nT + t) 0 = 0 := fun l hl t ↦ by
    simp only [Array.getD_eq_getD_getElem?]
    rw [Array.getElem?_eq_none (by rw [hPs]; have := Nat.mul_le_mul_right nT hl; omega)]; rfl
  refine rounds_rel k0 lv nT kern stack nL p lift c k0 0 nL (w, p) _ (by omega)
    ⟨rfl, rfl, rfl, rfl, by simp [LaneRounds.new, ha], hPs, by simpa using c.nLle, by rw [hws, pow_add]; simp,
      by rw [hps, pow_add]; simp, fun x hx l hl ↦ ?_, fun l hl t ht ↦ ?_, fun x hx l hl hle ↦ ?_,
      fun x hx l hl ↦ ?_⟩
  · simp only [Nat.sub_zero] at hl ⊢
    rw [hw x hx l hl, sumRange_eq]; rfl
  · simp only [Nat.sub_zero] at hl ⊢
    show P.getD _ 0 = _
    by_cases hlL : l < nL
    · rw [hP l hlL t ht, sumRange_eq]
      exact sum_congr rfl fun x hx ↦ by rw [c.p0 x (mem_range.mp hx) l hl, ite_of_pos hlL]
    · rw [hpz l (by omega) t]
      exact (sum_eq_zero fun x hx ↦ by rw [c.p0 x (mem_range.mp hx) l hl, ite_of_neg hlL, zero_mul]).symm
  · simp only [Nat.sub_zero] at hl ⊢
    rw [c.p0 x hx l hl, ite_of_neg (by omega)]
  · simp only [Nat.sub_zero, pow_zero, Nat.mul_one] at hl ⊢
    simp [eqTable, LaneRounds.new]

end ProverAsm.Model.Whir.Induce

end
