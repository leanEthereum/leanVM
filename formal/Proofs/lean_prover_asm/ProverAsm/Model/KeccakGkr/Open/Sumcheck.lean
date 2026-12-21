module

public import ProverAsm.Model.KeccakGkr.Open.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# The opening's sumchecks are the statement's

Both sumchecks of `open` are the statement's `sumcheckBy openRound openFold` on sums of products
of pairs of tables:

- `stepSumcheck_bind`: the step sumcheck's rows `[a_0, a_1, b_0, b_1]` are the pairs `(a_0, b_0)`
  and `(a_1, b_1)`;
- `slotSumcheck_bind`: the slot sumcheck's tables of `64` entries a slot are the `64` pairs of
  slot tables, one a slice.

Each round sends the values at `0` and infinity of the statement's round polynomial, and each fold
is its fold.
-/

namespace ProverAsm.Model.KeccakGkr

open LeanVM.Parameters LeanVM.Prover LeanVM.Prover.KeccakGkr LeanVM.Protocol.Verifier Finset

@[expose] public section

/-! ## Scripts -/

theorem Script.bind_assoc {α β γ : Type} (x : Script α) (f : α → Script β) (g : β → Script γ) :
    (x.bind f).bind g = x.bind fun a ↦ (f a).bind g := by
  induction x with
  | ret a => rfl
  | send x k ih => exact congrArg (Script.send x) ih
  | sample k ih => exact congrArg Script.sample (funext ih)
  | grind k ih => exact congrArg Script.grind ih
  | commit w k ih => exact congrArg (Script.commit w) ih
  | query k ih => exact congrArg Script.query (funext ih)

theorem Script.ret_bind {α β : Type} (a : α) (f : α → Script β) : (Script.ret a).bind f = f a := rfl

theorem Script.bind_ret_unit (x : Script Unit) : x.bind (fun _ ↦ .ret ()) = x := by
  induction x with
  | ret a => rfl
  | send x k ih => exact congrArg (Script.send x) ih
  | sample k ih => exact congrArg Script.sample (funext ih)
  | grind k ih => exact congrArg Script.grind ih
  | commit w k ih => exact congrArg (Script.commit w) ih
  | query k ih => exact congrArg Script.query (funext ih)

/-- Two continuations of a sumcheck that agree on its challenges' length agree. -/
theorem sumcheckBy_bind_congr {σ β : Type} (round : σ → List E) (fold : σ → E → σ) :
    ∀ (modes : List (Option E)) (st : σ) (f g : List E × σ → Script β),
      (∀ y : List E × σ, y.1.length = modes.length → f y = g y) →
      (sumcheckBy round fold modes st).bind f = (sumcheckBy round fold modes st).bind g
  | [], st, f, g, h => h ([], st) rfl
  | mode :: modes, st, f, g, h => by
    simp only [sumcheckBy, Script.bind_assoc]
    refine congrArg _ (funext fun _ ↦ congrArg Script.sample (funext fun c ↦ ?_))
    simp only [Script.ret_bind]
    exact sumcheckBy_bind_congr round fold modes _ _ _ fun y hy ↦ h _ (by simp [hy])

theorem addRoundPoly_plain (a b c : E) :
    Ps.addRoundPoly [a, b, c] false = Script.sendList (wire none [a, b, c]) := rfl

/-! ## Coefficient lists -/

theorem addCoeffs_three (a b c d e f : E) :
    addCoeffs [a, b, c] [d, e, f] = [a + d, b + e, c + f] := rfl

theorem sumCoeffs_three (x y z : ℕ → E) :
    ∀ n, sumCoeffs 3 n (fun u ↦ [x u, y u, z u]) =
      [∑ u ∈ range n, x u, ∑ u ∈ range n, y u, ∑ u ∈ range n, z u]
  | 0 => by simp [sumCoeffs]
  | n + 1 => by
    have h : sumCoeffs 3 (n + 1) (fun u ↦ [x u, y u, z u]) =
        addCoeffs (sumCoeffs 3 n (fun u ↦ [x u, y u, z u])) [x n, y n, z n] := by
      simp only [sumCoeffs, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [h, sumCoeffs_three x y z n, addCoeffs_three, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ]

/-- `prodRound` as its three coefficients. -/
theorem prodRound_eq (A B : Array E) :
    prodRound (A, B) =
      [∑ u ∈ range (A.size / 2), A.getD (2 * u) 0 * B.getD (2 * u) 0,
        ∑ u ∈ range (A.size / 2), (A.getD (2 * u) 0 * (B.getD (2 * u) 0 + B.getD (2 * u + 1) 0) +
          (A.getD (2 * u) 0 + A.getD (2 * u + 1) 0) * B.getD (2 * u) 0),
        ∑ u ∈ range (A.size / 2), (A.getD (2 * u) 0 + A.getD (2 * u + 1) 0) *
          (B.getD (2 * u) 0 + B.getD (2 * u + 1) 0)] :=
  sumCoeffs_three _ _ _ _

/-- An opening round's polynomial at scale one, as the sum of its pairs' coefficients. -/
theorem openRound_eq (pairs : List (Array E × Array E)) :
    openRound ⟨1, pairs⟩ = pairs.foldl (fun acc p ↦ addCoeffs acc (prodRound p)) [0, 0, 0] := by
  simp [openRound, scaleCoeffs]

theorem foldPairsA_size (r : E) (t : Array E) : (foldPairsA r t).size = t.size / 2 := by
  simp [foldPairsA]

theorem foldPairsA_getD (r : E) (t : Array E) (i : ℕ) :
    (foldPairsA r t).getD i 0 =
      if i < t.size / 2 then t.getD (2 * i) 0 * (1 + r) + t.getD (2 * i + 1) 0 * r else 0 := by
  rw [foldPairsA, getD_ofFn]
  split
  · rename_i h
    simp only [Array.getD_eq_getD_getElem?]
    rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem (by omega)]
    rfl
  · rfl

theorem interp_eq (lo hi c : E) : interp lo hi c = lo * (1 + c) + hi * c := by
  rw [interp]; ring

/-! ## Loops -/

theorem foldl_congr {α β : Type} {f g : β → α → β} :
    ∀ {l : List α} (b : β), (∀ b, ∀ a ∈ l, f b a = g b a) → l.foldl f b = l.foldl g b
  | [], _, _ => rfl
  | a :: l, b, h => by
    rw [List.foldl_cons, List.foldl_cons, h b a (by simp)]
    exact foldl_congr _ fun b' a' ha' ↦ h b' a' (by simp [ha'])

/-- The chunks of `1024` rows of a power of two `N ≥ 2` cover its pairs. -/
theorem sum_chunks_pairs {M : Type} [AddCommMonoid M] (F : ℕ → M) {N : ℕ} (hN : ∃ m, N = 2 ^ m)
    (h2 : 2 ≤ N) :
    ∑ c ∈ range ((N + 1023) / 1024), ∑ p ∈ range (min 1024 (N - c * 1024) / 2), F (c * 1024 + 2 * p) =
      ∑ p ∈ range (N / 2), F (2 * p) := by
  obtain ⟨m, rfl⟩ := hN
  by_cases hm : m ≤ 10
  · have hle : 2 ^ m ≤ 1024 := by
      calc 2 ^ m ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) hm
        _ = 1024 := rfl
    rw [show (2 ^ m + 1023) / 1024 = 1 by omega, Finset.sum_range_one]
    simp [min_eq_right hle]
  · obtain ⟨M', hM'⟩ : ∃ M', 2 ^ m = 1024 * M' :=
      ⟨2 ^ (m - 10), by rw [show (1024 : ℕ) = 2 ^ 10 from rfl, ← pow_add]; congr 1; omega⟩
    rw [hM', show (1024 * M' + 1023) / 1024 = M' by omega, show 1024 * M' / 2 = M' * 512 by omega,
      sum_range_blocks _ 512 M']
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hc := Finset.mem_range.mp hc
    rw [show min 1024 (1024 * M' - c * 1024) / 2 = 512 by omega]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1; ring

/-! ## The step sumcheck -/

/-- The row of four tables at `t`. -/
def row4 (A0 A1 B0 B1 : Array E) (t : ℕ) : Vector E 4 :=
  #v[A0.getD t 0, A1.getD t 0, B0.getD t 0, B1.getD t 0]

theorem rowsAndSums_congr {N : ℕ} {row row' : ℕ → Vector E 4} (h : ∀ t < N, row t = row' t) :
    rowsAndSums N row = rowsAndSums N row' := by
  unfold rowsAndSums
  dsimp only
  rw [Prod.mk.injEq]
  constructor
  · congr 1
    funext i
    rw [h _ (by have := i.isLt; omega)]
  · refine foldl_congr _ fun acc c hc ↦ foldl_congr _ fun acc' p hp ↦ ?_
    have hp := List.mem_range.mp hp
    rw [h (c * 1024 + 2 * p) (by omega), h (c * 1024 + 2 * p + 1) (by omega)]

theorem rowsAndSums_rows_getD (N : ℕ) (row : ℕ → Vector E 4) {t k : ℕ} (ht : t < N) (hk : k < 4) :
    (rowsAndSums N row).1.getD (4 * t + k) 0 = (row t).toArray.getD k 0 := by
  rw [rowsAndSums, getD_ofFn_lt _ (by omega)]
  simp only
  rw [show (4 * t + k) / 4 = t by omega, show (4 * t + k) % 4 = k by omega]

theorem rowsAndSums_rows_getD_ge (N : ℕ) (row : ℕ → Vector E 4) {i : ℕ} (hi : 4 * N ≤ i) :
    (rowsAndSums N row).1.getD i 0 = 0 := by
  rw [rowsAndSums, getD_ofFn]
  simp only
  rw [dif_neg' (by omega)]

theorem rowsAndSums_size (N : ℕ) (row : ℕ → Vector E 4) : (rowsAndSums N row).1.size = 4 * N := by
  simp [rowsAndSums]

/-- The statement's round polynomial on two pairs of tables of `N` entries. -/
theorem openRound_two (A0 A1 B0 B1 : Array E) {N : ℕ} (hA0 : A0.size = N) (hA1 : A1.size = N) :
    openRound ⟨1, [(A0, B0), (A1, B1)]⟩ =
      [∑ u ∈ range (N / 2), (A0.getD (2 * u) 0 * B0.getD (2 * u) 0 +
          A1.getD (2 * u) 0 * B1.getD (2 * u) 0),
        ∑ u ∈ range (N / 2), (A0.getD (2 * u) 0 * (B0.getD (2 * u) 0 + B0.getD (2 * u + 1) 0) +
          (A0.getD (2 * u) 0 + A0.getD (2 * u + 1) 0) * B0.getD (2 * u) 0 +
          (A1.getD (2 * u) 0 * (B1.getD (2 * u) 0 + B1.getD (2 * u + 1) 0) +
          (A1.getD (2 * u) 0 + A1.getD (2 * u + 1) 0) * B1.getD (2 * u) 0)),
        ∑ u ∈ range (N / 2), ((A0.getD (2 * u) 0 + A0.getD (2 * u + 1) 0) *
          (B0.getD (2 * u) 0 + B0.getD (2 * u + 1) 0) +
          (A1.getD (2 * u) 0 + A1.getD (2 * u + 1) 0) * (B1.getD (2 * u) 0 + B1.getD (2 * u + 1) 0))] := by
  rw [openRound_eq]
  simp only [List.foldl_cons, List.foldl_nil, prodRound_eq, hA0, hA1, addCoeffs_three, zero_add,
    Finset.sum_add_distrib]

/-- The values at `0` and infinity of the rows of four tables of `N = 2^m ≥ 2` entries are the
statement's round polynomial's. -/
theorem rowsAndSums_sums (A0 A1 B0 B1 : Array E) {N : ℕ} (hN : ∃ m, N = 2 ^ m) (h2 : 2 ≤ N)
    (hA0 : A0.size = N) (hA1 : A1.size = N) :
    (rowsAndSums N (row4 A0 A1 B0 B1)).2 =
      ((openRound ⟨1, [(A0, B0), (A1, B1)]⟩).headD 0, (openRound ⟨1, [(A0, B0), (A1, B1)]⟩).getD 2 0) := by
  set r := row4 A0 A1 B0 B1
  let F : ℕ → E × E := fun i ↦ ((r i)[0] * (r i)[2] + (r i)[1] * (r i)[3],
    ((r i)[0] + (r (i + 1))[0]) * ((r i)[2] + (r (i + 1))[2]) +
      ((r i)[1] + (r (i + 1))[1]) * ((r i)[3] + (r (i + 1))[3]))
  unfold rowsAndSums
  dsimp only
  rw [foldl_range_add _ (fun c ↦ ∑ p ∈ range (min 1024 (N - c * 1024) / 2), F (c * 1024 + 2 * p))
      ?_, sum_chunks_pairs F hN h2, show ((0 : E), (0 : E)) = 0 from rfl, zero_add,
    openRound_two A0 A1 B0 B1 hA0 hA1]
  swap
  · intro acc c
    exact foldl_range_add _ (fun p ↦ F (c * 1024 + 2 * p)) (fun _ _ ↦ rfl) _ _
  simp only [List.headD_cons, List.getD_cons_succ, List.getD_cons_zero]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp [F, r, row4]
  · rw [Prod.snd_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp [F, r, row4]

theorem row4_toArray_getD (A0 A1 B0 B1 : Array E) (t : ℕ) {k : ℕ} (hk : k < 4) :
    (row4 A0 A1 B0 B1 t).toArray.getD k 0 = ([A0, A1, B0, B1].getD k #[]).getD t 0 := by
  interval_cases k <;> rfl

theorem row4_getElem (A0 A1 B0 B1 : Array E) (t : ℕ) {k : ℕ} (hk : k < 4) :
    (row4 A0 A1 B0 B1 t)[k] = ([A0, A1, B0, B1].getD k #[]).getD t 0 := by
  interval_cases k <;> rfl

/-- A table's fold at `j`, as `interp` of its entries `2j, 2j + 1` (zero past the table). -/
theorem interp_fold (X : Array E) (m : ℕ) (hX : X.size = 2 ^ (m + 1)) (c : E) (j : ℕ) :
    interp (X.getD (2 * j) 0) (X.getD (2 * j + 1) 0) c = (foldPairsA c X).getD j 0 := by
  have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
  rw [foldPairsA_getD, interp_eq, hX]
  by_cases hj : j < 2 ^ (m + 1) / 2
  · rw [if_pos' hj]
  · rw [if_neg' hj]
    simp only [Array.getD_eq_getD_getElem?]
    rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]
    simp

/-- A round's fold of the rows is the rows of the folded tables. -/
theorem interp_rows (m : ℕ) (A0 A1 B0 B1 : Array E) (hA0 : A0.size = 2 ^ (m + 1))
    (hA1 : A1.size = 2 ^ (m + 1)) (hB0 : B0.size = 2 ^ (m + 1)) (hB1 : B1.size = 2 ^ (m + 1))
    (c : E) :
    (fun j ↦ Vector.ofFn fun k : Fin 4 ↦
      interp ((rowsAndSums (2 ^ (m + 1)) (row4 A0 A1 B0 B1)).1.getD (4 * (2 * j) + k.val) 0)
        ((rowsAndSums (2 ^ (m + 1)) (row4 A0 A1 B0 B1)).1.getD (4 * (2 * j + 1) + k.val) 0) c) =
      row4 (foldPairsA c A0) (foldPairsA c A1) (foldPairsA c B0) (foldPairsA c B1) := by
  funext j
  have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
  have hX : ∀ k < 4, ([A0, A1, B0, B1].getD k #[]).size = 2 ^ (m + 1) := by
    intro k hk; interval_cases k <;> assumption
  have hF : ∀ k < 4, [foldPairsA c A0, foldPairsA c A1, foldPairsA c B0, foldPairsA c B1].getD k #[] =
      foldPairsA c ([A0, A1, B0, B1].getD k #[]) := by
    intro k hk; interval_cases k <;> rfl
  ext k hk
  rw [Vector.getElem_ofFn, row4_getElem _ _ _ _ _ hk, hF k hk, ← interp_fold _ m (hX k hk) c j]
  by_cases hj : j < 2 ^ m
  · rw [rowsAndSums_rows_getD _ _ (by omega) hk, rowsAndSums_rows_getD _ _ (by omega) hk,
      row4_toArray_getD _ _ _ _ _ hk, row4_toArray_getD _ _ _ _ _ hk]
  · rw [rowsAndSums_rows_getD_ge _ _ (by omega), rowsAndSums_rows_getD_ge _ _ (by omega)]
    simp only [Array.getD_eq_getD_getElem?]
    rw [Array.getElem?_eq_none (by rw [hX k hk]; omega),
      Array.getElem?_eq_none (by rw [hX k hk]; omega)]
    rfl

/-- **The step sumcheck's loop** on the rows of four tables of `2^m` entries is the statement's
sumcheck on the pairs `(a_0, b_0)`, `(a_1, b_1)`, ending in the `a`s left. -/
theorem stepSumcheckGo_bind {β : Type} :
    ∀ (m fuel : ℕ), m ≤ fuel → ∀ (A0 A1 B0 B1 : Array E), A0.size = 2 ^ m → A1.size = 2 ^ m →
    B0.size = 2 ^ m → B1.size = 2 ^ m → ∀ (pre : List E) (k : (E × E) × List E → Script β),
    (stepSumcheckGo fuel (rowsAndSums (2 ^ m) (row4 A0 A1 B0 B1)).1
        (rowsAndSums (2 ^ m) (row4 A0 A1 B0 B1)).2 pre).bind k =
      (sumcheckBy openRound openFold (List.replicate m none) ⟨1, [(A0, B0), (A1, B1)]⟩).bind
        fun y ↦ k (((y.2.pairs.getD 0 (#[], #[])).1.getD 0 0,
          (y.2.pairs.getD 1 (#[], #[])).1.getD 0 0), pre ++ y.1)
  | 0, fuel, _, A0, A1, B0, B1, hA0, hA1, hB0, hB1, pre, k => by
    have e0 := rowsAndSums_rows_getD 1 (row4 A0 A1 B0 B1) (t := 0) (k := 0) (by omega) (by omega)
    have e1 := rowsAndSums_rows_getD 1 (row4 A0 A1 B0 B1) (t := 0) (k := 1) (by omega) (by omega)
    have hs : (rowsAndSums 1 (row4 A0 A1 B0 B1)).1.size = 4 := rowsAndSums_size _ _
    rw [pow_zero]
    have hfin : (stepSumcheckGo fuel (rowsAndSums 1 (row4 A0 A1 B0 B1)).1
        (rowsAndSums 1 (row4 A0 A1 B0 B1)).2 pre) =
        .ret (((rowsAndSums 1 (row4 A0 A1 B0 B1)).1.getD 0 0,
          (rowsAndSums 1 (row4 A0 A1 B0 B1)).1.getD 1 0), pre) := by
      rcases fuel with _ | fuel
      · rw [stepSumcheckGo]
      · rw [stepSumcheckGo, if_neg' (by rw [hs]; decide)]
    rw [hfin, Script.ret_bind, List.replicate_zero, sumcheckBy, Script.ret_bind, List.append_nil, e0, e1]
    rfl
  | m + 1, fuel + 1, hm, A0, A1, B0, B1, hA0, hA1, hB0, hB1, pre, k => by
    have hs : (rowsAndSums (2 ^ (m + 1)) (row4 A0 A1 B0 B1)).1.size / 4 / 2 = 2 ^ m := by
      rw [rowsAndSums_size, pow_succ]; omega
    have hlt : 1 < (rowsAndSums (2 ^ (m + 1)) (row4 A0 A1 B0 B1)).1.size / 4 := by
      rw [rowsAndSums_size, pow_succ]; have := Nat.one_le_two_pow (n := m); omega
    have h2 : 2 ≤ 2 ^ (m + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := m); omega
    rw [stepSumcheckGo, if_pos' hlt]
    dsimp only
    simp only [interp_rows m A0 A1 B0 B1 hA0 hA1 hB0 hB1]
    rw [hs, rowsAndSums_sums A0 A1 B0 B1 ⟨m + 1, rfl⟩ h2 hA0 hA1, openRound_two A0 A1 B0 B1 hA0 hA1]
    simp only [List.replicate_succ, sumcheckBy, Script.bind_assoc, List.headD_cons,
      List.getD_cons_succ, List.getD_cons_zero, openRound_two A0 A1 B0 B1 hA0 hA1]
    rw [addRoundPoly_plain]
    refine congrArg _ (funext fun _ ↦ congrArg Script.sample (funext fun c ↦ ?_))
    have hf : openFold ⟨1, [(A0, B0), (A1, B1)]⟩ c =
        ⟨1, [(foldPairsA c A0, foldPairsA c B0), (foldPairsA c A1, foldPairsA c B1)]⟩ := rfl
    have hsz : ∀ A : Array E, A.size = 2 ^ (m + 1) → (foldPairsA c A).size = 2 ^ m := by
      intro A hA; rw [foldPairsA_size, hA, pow_succ]; omega
    rw [Script.ret_bind, Script.ret_bind, hf, stepSumcheckGo_bind m fuel (by omega) _ _ _ _ (hsz A0 hA0) (hsz A1 hA1) (hsz B0 hB0)
      (hsz B1 hB1)]
    simp [Script.ret_bind]

/-- **The step sumcheck** on rows of four tables of `2^h` entries is the statement's sumcheck on
the pairs `(a_0, b_0)`, `(a_1, b_1)`. -/
theorem stepSumcheck_bind {β : Type} (h : ℕ) (A0 A1 B0 B1 : Array E) (hA0 : A0.size = 2 ^ h)
    (hA1 : A1.size = 2 ^ h) (hB0 : B0.size = 2 ^ h) (hB1 : B1.size = 2 ^ h) (row : ℕ → Vector E 4)
    (hrow : ∀ t < 2 ^ h, row t = row4 A0 A1 B0 B1 t) (k : (E × E) × List E → Script β) :
    (stepSumcheck (2 ^ h) row).bind k =
      (sumcheckBy openRound openFold (List.replicate h none) ⟨1, [(A0, B0), (A1, B1)]⟩).bind
        fun y ↦ k (((y.2.pairs.getD 0 (#[], #[])).1.getD 0 0,
          (y.2.pairs.getD 1 (#[], #[])).1.getD 0 0), y.1) := by
  rw [stepSumcheck, rowsAndSums_congr hrow,
    stepSumcheckGo_bind h _ (Nat.lt_two_pow_self).le _ _ _ _ hA0 hA1 hB0 hB1]
  simp only [List.nil_append]

/-! ## The slot sumcheck -/

/-- The `64` pairs of slot tables of the slot sumcheck's tables `a` (the slices) and `b` (the
weights), `64` entries a slot: pair `z` is the weights' and the slices' tables at slice `z`. -/
def slotPairs (a b : Array E) : List (Array E × Array E) :=
  (List.range 64).map fun z ↦ (Array.ofFn (n := a.size / 64) fun o ↦ b.getD (64 * o.val + z) 0,
    Array.ofFn (n := a.size / 64) fun o ↦ a.getD (64 * o.val + z) 0)

/-- The statement's round polynomial at scale one on pairs of tables, coefficientwise. -/
theorem foldl_prodRound (L : List (Array E × Array E)) :
    ∀ x y z : E, L.foldl (fun acc p ↦ addCoeffs acc (prodRound p)) [x, y, z] =
      [x + (L.map fun p ↦ ((prodRound p).getD 0 0)).sum,
        y + (L.map fun p ↦ ((prodRound p).getD 1 0)).sum,
        z + (L.map fun p ↦ ((prodRound p).getD 2 0)).sum] := by
  induction L with
  | nil => intro x y z; simp
  | cons p L ih =>
    intro x y z
    obtain ⟨A, B⟩ := p
    rw [List.foldl_cons, prodRound_eq, addCoeffs_three, ih]
    simp only [List.map_cons, List.sum_cons, prodRound_eq A B, List.getD_cons_zero,
      List.getD_cons_succ, add_assoc]

theorem slotRoundSums_eq (a b : Array E) :
    slotRoundSums a b =
      (∑ i ∈ range (a.size / 128), ∑ z ∈ range 64, a.getD (128 * i + z) 0 * b.getD (128 * i + z) 0,
        ∑ i ∈ range (a.size / 128), ∑ z ∈ range 64,
          (a.getD (128 * i + z) 0 + a.getD (128 * i + 64 + z) 0) *
            (b.getD (128 * i + z) 0 + b.getD (128 * i + 64 + z) 0)) := by
  let X : ℕ → ℕ → E := fun i z ↦ a.getD (128 * i + z) 0 * b.getD (128 * i + z) 0
  let Y : ℕ → ℕ → E := fun i z ↦ (a.getD (128 * i + z) 0 + a.getD (128 * i + 64 + z) 0) *
    (b.getD (128 * i + z) 0 + b.getD (128 * i + 64 + z) 0)
  have inner : ∀ (acc : E × E) (i : ℕ),
      (List.range 64).foldl (fun (acc : E × E) z ↦ (acc.1 + X i z, acc.2 + Y i z)) acc =
        acc + (∑ z ∈ range 64, X i z, ∑ z ∈ range 64, Y i z) := by
    intro acc i
    rw [foldl_range_add (fun (acc : E × E) z ↦ (acc.1 + X i z, acc.2 + Y i z))
      (fun z ↦ (X i z, Y i z)) (fun _ _ ↦ rfl)]
    exact congrArg (acc + ·) (Prod.ext (Prod.fst_sum ..) (Prod.snd_sum ..))
  unfold slotRoundSums
  rw [foldl_range_add _ (fun i ↦ (∑ z ∈ range 64, X i z, ∑ z ∈ range 64, Y i z)) inner,
    show ((0 : E), (0 : E)) = 0 from rfl, zero_add]
  exact Prod.ext (Prod.fst_sum ..) (Prod.snd_sum ..)

/-- The slot round's values at `0` and infinity are the statement's round polynomial's. -/
theorem slotRoundSums_spec (a b : Array E) :
    slotRoundSums a b =
      ((openRound ⟨1, slotPairs a b⟩).headD 0, (openRound ⟨1, slotPairs a b⟩).getD 2 0) := by
  rw [slotRoundSums_eq, openRound_eq, show ([0, 0, 0] : List E) = [0, 0, 0] from rfl,
    foldl_prodRound]
  simp only [List.headD_cons, List.getD_cons_succ, List.getD_cons_zero, zero_add, slotPairs,
    List.map_map, Function.comp_def, prodRound_eq, Array.size_ofFn, sum_range_list]
  rw [Nat.div_div_eq_div_mul]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> rw [Finset.sum_comm] <;>
    refine Finset.sum_congr rfl fun z hz ↦ Finset.sum_congr rfl fun u hu ↦ ?_
  · have hu := Finset.mem_range.mp hu
    rw [getD_ofFn_lt _ (by omega), getD_ofFn_lt _ (by omega), mul_comm]
    simp only
    rw [show 64 * (2 * u) + z = 128 * u + z by ring]
  · have hu := Finset.mem_range.mp hu
    rw [getD_ofFn_lt _ (by omega), getD_ofFn_lt _ (by omega), getD_ofFn_lt _ (by omega),
      getD_ofFn_lt _ (by omega), mul_comm]
    simp only
    rw [show 64 * (2 * u) + z = 128 * u + z by ring, show 64 * (2 * u + 1) + z = 128 * u + 64 + z by ring]

theorem foldSlots_size (t : Array E) (c : E) : (foldSlots t c).size = t.size / 128 * 64 := by
  simp [foldSlots]

/-- The slot round's fold is the statement's. -/
theorem openFold_slotPairs (a b : Array E) (m : ℕ) (ha : a.size = 64 * 2 ^ (m + 1))
    (hb : b.size = a.size) (c : E) :
    openFold ⟨1, slotPairs a b⟩ c = ⟨1, slotPairs (foldSlots a c) (foldSlots b c)⟩ := by
  have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
  have hfa : (foldSlots a c).size = 64 * 2 ^ m := by rw [foldSlots_size, ha, hp]; omega
  simp only [openFold, slotPairs, List.map_map, Function.comp_def, prodFold]
  congr 1
  refine List.map_congr_left fun z hz ↦ ?_
  have hz := List.mem_range.mp hz
  have key : ∀ t : Array E, t.size = a.size →
      foldPairsA c (Array.ofFn (n := a.size / 64) fun o ↦ t.getD (64 * o.val + z) 0) =
        Array.ofFn (n := (foldSlots a c).size / 64) fun o ↦ (foldSlots t c).getD (64 * o.val + z) 0 := by
    intro t ht
    have hft : (foldSlots t c).size = 64 * 2 ^ m := by rw [foldSlots_size, ht, ha, hp]; omega
    have hs : (foldPairsA c (Array.ofFn (n := a.size / 64) fun o ↦ t.getD (64 * o.val + z) 0)).size =
        2 ^ m := by
      rw [foldPairsA_size, Array.size_ofFn, ha, hp]; omega
    refine Array.ext (by rw [hs, Array.size_ofFn, hfa]; omega) fun i h1 h2 ↦ ?_
    rw [hs] at h1
    rw [Array.getElem_eq_getD 0, foldPairsA_getD, Array.size_ofFn, if_pos' (by rw [ha, hp]; omega),
      getD_ofFn_lt _ (by rw [ha, hp]; omega), getD_ofFn_lt _ (by rw [ha, hp]; omega),
      Array.getElem_ofFn]
    dsimp only
    rw [foldSlots, getD_ofFn_lt _ (by rw [ht, ha, hp]; omega)]
    dsimp only
    rw [show (64 * i + z) / 64 = i by omega, show (64 * i + z) % 64 = z by omega, interp_eq,
      show 64 * (2 * i) + z = 128 * i + z by ring, show 64 * (2 * i + 1) + z = 128 * i + 64 + z by ring]
  rw [key b hb, key a rfl]

/-- **The slot sumcheck's loop** on tables of `2^m` slots is the statement's sumcheck on the `64`
pairs of slot tables, ending in the slices left. -/
theorem slotSumcheckGo_bind {β : Type} :
    ∀ (m fuel : ℕ), m ≤ fuel → ∀ (a b : Array E), a.size = 64 * 2 ^ m → b.size = a.size →
    ∀ (pre : List E) (k : Array E × List E → Script β),
    (slotSumcheckGo fuel a b pre).bind k =
      (sumcheckBy openRound openFold (List.replicate m none) ⟨1, slotPairs a b⟩).bind
        fun y ↦ k ((y.2.pairs.map fun p ↦ p.2.getD 0 0).toArray, pre ++ y.1)
  | 0, fuel, _, a, b, ha, hb, pre, k => by
    have hfin : slotSumcheckGo fuel a b pre = .ret (a, pre) := by
      rcases fuel with _ | fuel
      · rw [slotSumcheckGo]
      · rw [slotSumcheckGo, if_neg' (by rw [ha]; decide)]
    rw [hfin, Script.ret_bind, List.replicate_zero, sumcheckBy, Script.ret_bind, List.append_nil]
    congr 2
    refine Array.ext (by simp [slotPairs, ha]) fun z h1 h2 ↦ ?_
    rw [ha] at h1
    simp only [slotPairs, List.map_map, Function.comp_def, List.getElem_toArray, List.getElem_map,
      List.getElem_range]
    rw [getD_ofFn_lt _ (by rw [ha]; decide), Array.getElem_eq_getD 0]
    simp
  | m + 1, fuel + 1, hm, a, b, ha, hb, pre, k => by
    have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
    have hlt : 64 < a.size := by rw [ha, hp]; have := Nat.one_le_two_pow (n := m); omega
    rw [slotSumcheckGo, if_pos' hlt]
    dsimp only
    rw [slotRoundSums_spec]
    simp only [List.replicate_succ, sumcheckBy, Script.bind_assoc]
    rw [openRound_eq, foldl_prodRound]
    simp only [List.headD_cons, List.getD_cons_succ, List.getD_cons_zero]
    rw [addRoundPoly_plain]
    refine congrArg _ (funext fun _ ↦ congrArg Script.sample (funext fun c ↦ ?_))
    have hfa : (foldSlots a c).size = 64 * 2 ^ m := by rw [foldSlots_size, ha, hp]; omega
    have hfb : (foldSlots b c).size = (foldSlots a c).size := by rw [foldSlots_size, foldSlots_size, hb]
    rw [Script.ret_bind, Script.ret_bind, openFold_slotPairs a b m ha hb c,
      slotSumcheckGo_bind m fuel (by omega) _ _ hfa hfb]
    simp [Script.ret_bind]

/-- **The slot sumcheck** on tables of `2^m` slots is the statement's sumcheck on the `64` pairs of
slot tables. -/
theorem slotSumcheck_bind {β : Type} (m : ℕ) (a b : Array E) (ha : a.size = 64 * 2 ^ m)
    (hb : b.size = a.size) (k : Array E × List E → Script β) :
    (slotSumcheck a b).bind k =
      (sumcheckBy openRound openFold (List.replicate m none) ⟨1, slotPairs a b⟩).bind
        fun y ↦ k ((y.2.pairs.map fun p ↦ p.2.getD 0 0).toArray, y.1) := by
  rw [slotSumcheck, slotSumcheckGo_bind m a.size (by rw [ha]; have := (Nat.lt_two_pow_self (n := m)); omega)
    a b ha hb]
  simp only [List.nil_append]

end

end ProverAsm.Model.KeccakGkr
