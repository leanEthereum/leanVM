/-
  Aggregation.Guest.Packed.Join

  A join of rows by key: a network sorts them, and a lane check on neighbours says that rows with
  the same key carry the same data.
-/

module

public import Aggregation.Guest.Packed.Net

/-!
# Joins by sorting

Rows of a column of keys `K` and a column of data `D` (`n` lanes of `w` bits, values below
`2^(w-1)`), say the occurrences of values and the values' certificate rows, agree when rows with the
same key carry the same data. A generator's network sorts them by key (`Net.run`, swaps only), and
one lane check on the sorted columns and their next lanes (`LExp.joinE`) says: the key does not
decrease, and the next row under the same key carries the same data. `join_spec`: then any two input
rows with the same key carry the same data, since the network moves every row (`Net.run_spec`, onto)
and equal keys sit in one run of the sorted order (`join_run`).
-/

namespace LeanVM.Guest.Packed

@[expose] public section

namespace LExp

/-- `1` when the low `w - 1` bits of `a` and `b` agree. -/
def eqE (a b : LExp) : LExp := and (le a b) (le b a)

/-- The join's check of a lane of key `k` and data `d`, its next lane's `kn` and `dn`, when `nl` (the
next lane exists) is odd: the key does not decrease, and under the same key the data agree. -/
def joinE (k d kn dn nl : LExp) : LExp := ite nl (and (le k kn) (ite (eqE k kn) (eqE d dn) (cst 1))) (cst 1)

end LExp

/-- The join's check on sorted columns `K'` and `D'`. -/
def joinOk (w n : ℕ) (K' D' : ℕ) : Bool :=
  allOne w n (fun k ↦ [K', D', K' >>> w, D' >>> w, ones w (n - 1)].getD k 0)
    (LExp.joinE (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))

/-- **Sorted by a network, joined**: the network `st` (swaps) sorts the columns, and the join's check
holds on the sorted columns. -/
def sortJoinOk (w n : ℕ) (st : List Stage) (K D : ℕ) : Bool :=
  Net.ok w n st && joinOk w n (Net.run w n st K) (Net.run w n st D)


variable {w n : ℕ}

namespace LExp

theorem evalLane_eqE (x : ℕ → ℕ) (a b : LExp) : evalLane w x (eqE a b) =
    if evalLane w x a % 2 ^ (w - 1) = evalLane w x b % 2 ^ (w - 1) then 1 else 0 := by
  simp only [eqE, evalLane]
  by_cases h1 : evalLane w x a % 2 ^ (w - 1) ≤ evalLane w x b % 2 ^ (w - 1) <;>
    by_cases h2 : evalLane w x b % 2 ^ (w - 1) ≤ evalLane w x a % 2 ^ (w - 1) <;> simp [h1, h2] <;> omega

theorem joinE_spec (hw : 2 ≤ w) {x : ℕ → ℕ} {k d kn dn nl : LExp} (h : evalLane w x (joinE k d kn dn nl) = 1)
    (hn : evalLane w x nl % 2 = 1) :
    evalLane w x k % 2 ^ (w - 1) ≤ evalLane w x kn % 2 ^ (w - 1) ∧
      (evalLane w x k % 2 ^ (w - 1) = evalLane w x kn % 2 ^ (w - 1) →
        evalLane w x d % 2 ^ (w - 1) = evalLane w x dn % 2 ^ (w - 1)) := by
  have h1 : (1 : ℕ) % 2 ^ w = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
  simp only [joinE, evalLane, hn, ↓reduceIte, evalLane_eqE] at h
  split_ifs at h with c1 c2 c3 <;> simp_all

end LExp

/-- Equal keys of a sorted column sit in one run: the data, equal across each step under the same
key, are equal between any two rows of the same key. -/
theorem join_run {g D : ℕ → ℕ} (hmono : ∀ i, i + 1 < n → g i ≤ g (i + 1))
    (hsame : ∀ i, i + 1 < n → g i = g (i + 1) → D i = D (i + 1)) :
    ∀ i j, i ≤ j → j < n → g i = g j → D i = D j := by
  have mono : ∀ i j, i ≤ j → j < n → g i ≤ g j := by
    intro i j hij hj
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih => exact (ih (by omega)).trans (hmono j hj)
  intro i j hij hj hg
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    have h1 := mono i j hij (by omega)
    have h2 := hmono j hj
    have hgj : g i = g j := by omega
    rw [ih (by omega) hgj]
    exact hsame j hj (by omega)

/-- **A sort join**: when the network sorts and the join's check holds, any two input rows of the
same key carry the same data (keys and data below `2^(w-1)`). -/
theorem join_spec (hw : 2 ≤ w) {st : List Stage} (hs : ∀ g ∈ st, g.s < w) (hsw : ∀ g ∈ st, g.swap = true)
    {K D : ℕ} (hK : K < 2 ^ (w * n)) (hD : D < 2 ^ (w * n)) (hk : ∀ a < n, lane K w a < 2 ^ (w - 1))
    (hd : ∀ a < n, lane D w a < 2 ^ (w - 1)) (h : sortJoinOk w n st K D = true) :
    ∀ a b, a < n → b < n → lane K w a = lane K w b → lane D w a = lane D w b := by
  have hw0 : 0 < w := by omega
  simp only [sortJoinOk, Bool.and_eq_true] at h
  obtain ⟨σ, hin, hon, hrun⟩ := Net.run_spec hw0 st hs h.1
  obtain ⟨-, rK⟩ := hrun K hK
  obtain ⟨-, rD⟩ := hrun D hD
  have hc := allOne_spec hw h.2
  set g := fun i ↦ lane K w (σ i)
  set E := fun i ↦ lane D w (σ i)
  have hmod : ∀ {x : ℕ}, x < 2 ^ (w - 1) → x % 2 ^ (w - 1) = x := fun hx ↦ Nat.mod_eq_of_lt hx
  have step : ∀ i, i + 1 < n → g i ≤ g (i + 1) ∧ (g i = g (i + 1) → E i = E (i + 1)) := by
    intro i hi
    have hl := hc i (by omega)
    have ev : ∀ k, LExp.evalLane w (fun k ↦ lane ([Net.run w n st K, Net.run w n st D, Net.run w n st K >>> w,
        Net.run w n st D >>> w, ones w (n - 1)].getD k 0) w i) (.var k) =
        lane ([Net.run w n st K, Net.run w n st D, Net.run w n st K >>> w,
          Net.run w n st D >>> w, ones w (n - 1)].getD k 0) w i :=
      fun k ↦ Nat.mod_eq_of_lt (lane_lt _ _ _)
    have := LExp.joinE_spec hw hl (by rw [ev]; simp [lane_ones hw0 (show i < n - 1 by omega)])
    simp only [ev, List.getD_cons_zero, List.getD_cons_succ, lane_shiftRight, rK i (by omega), rD i (by omega),
      rK (i + 1) hi, rD (i + 1) hi] at this
    rw [hmod (hk _ (hin i (by omega))), hmod (hk _ (hin (i + 1) hi)), hmod (hd _ (hin i (by omega))),
      hmod (hd _ (hin (i + 1) hi))] at this
    exact this
  intro a b ha hb hab
  obtain ⟨i, hi, rfl⟩ := hon hsw a ha
  obtain ⟨j, hj, rfl⟩ := hon hsw b hb
  have run := join_run (g := g) (D := E) (fun i h ↦ (step i h).1) (fun i h ↦ (step i h).2)
  rcases Nat.le_total i j with hij | hij
  · exact run i j hij hj hab
  · exact (run j i hij hi hab.symm).symm

end
end LeanVM.Guest.Packed
