module

public import ProverAsm.Model.KeccakGkr.Layer.Model
public import ProverAsm.Model.KeccakGkr.Layer.Basic

/-!
# The position rounds

`localRounds`, the Rust's loop on tables of `1600` entries padded to an even length each round,
sends what the statement's `sumcheckBy (posRound κ) posFold` sends on tables of `2048` entries,
zero past the positions (`localRounds_eq`). The invariant `LocalInv` says the Rust's tables are a
prefix of the statement's and the statement's are zero past it.
-/

namespace ProverAsm.Model.KeccakGkr.Layer

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr

@[expose] public section

/-- The zero entry. -/
abbrev zeroEntry : LocalEntry := ⟨0, 0, 0, 0⟩

/-- Entry `i` of the statement's position tables. -/
def entryOf (st : PosState) (i : ℕ) : LocalEntry :=
  ⟨st.wt.getD i 0, st.t0.getD i 0, st.t1.getD i 0, st.t2.getD i 0⟩

/-- The first `n` entries of the statement's position tables. -/
def truncTables (n : ℕ) (st : PosState) : Array LocalEntry := Array.ofFn (n := n) fun i ↦ entryOf st i

/-- The size the tables of `s` entries keep after a round: padded to even, then halved. -/
def halfUp (s : ℕ) : ℕ := (s + 1) / 2

/-- The Rust's tables are a prefix of the statement's, `2^k` entries each, zero past it. -/
structure LocalInv (k : ℕ) (tables : Array LocalEntry) (st : PosState) : Prop where
  size_wt : st.wt.size = 2 ^ k
  size_t0 : st.t0.size = 2 ^ k
  size_t1 : st.t1.size = 2 ^ k
  size_t2 : st.t2.size = 2 ^ k
  size_le : tables.size ≤ 2 ^ k
  get : ∀ i, tables.getD i zeroEntry = entryOf st i

/-- An entry past the end of an array is the default. -/
theorem getD_of_le {α : Type} (a : Array α) {i : ℕ} (h : a.size ≤ i) (d : α) : a.getD i d = d := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h]

theorem size_localPad (tables : Array LocalEntry) :
    (localPad tables).size = tables.size + tables.size % 2 := by
  unfold localPad
  split <;> simp_all

theorem getD_localPad (tables : Array LocalEntry) (i : ℕ) :
    (localPad tables).getD i zeroEntry = tables.getD i zeroEntry := by
  unfold localPad
  split
  · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]
    split
    · subst_vars; simp
    · rfl
  · rfl

/-- A pair's contribution is `mulLine` of the weight's line on `chiCoeffs` of the tables' lines,
as `posRound` sums it. -/
theorem localPair_eq (κ : E) (lo hi : LocalEntry) :
    localPair κ lo hi = mulLine lo.w (lo.w + hi.w)
      (chiCoeffs κ lo.t0 (lo.t0 + hi.t0) lo.t1 (lo.t1 + hi.t1) lo.t2 (lo.t2 + hi.t2)) := by
  unfold localPair chiCoeffs
  rw [mulLine_three]
  simp only [List.cons.injEq, and_true, true_and]
  constructor <;> ring

theorem localPair_zero (κ : E) : localPair κ zeroEntry zeroEntry = [0, 0, 0, 0] := by
  simp [localPair]

/-- Each pair's contribution as its four coefficients. -/
theorem localPair_four (κ : E) (lo hi : LocalEntry) :
    localPair κ lo hi = [(localPair κ lo hi).getD 0 0, (localPair κ lo hi).getD 1 0,
      (localPair κ lo hi).getD 2 0, (localPair κ lo hi).getD 3 0] := rfl

/-- Sums over pairs `p < m` and over `p < n`, `m ≤ n`, agree when the pairs from `m` on add
nothing. -/
theorem sum_range_extend (f : ℕ → E) {m n : ℕ} (hmn : m ≤ n) (hz : ∀ p, m ≤ p → f p = 0) :
    ∑ p ∈ Finset.range m, f p = ∑ p ∈ Finset.range n, f p := by
  refine Finset.sum_subset (Finset.range_subset_range.2 hmn) fun p _ hp ↦ hz p ?_
  simpa using hp

/-- **A position round** of the Rust is the statement's. -/
theorem localRound_eq (κ : E) {k : ℕ} {tables : Array LocalEntry} {st : PosState}
    (h : LocalInv (k + 1) tables st) : localRound (localPad tables) κ = posRound κ st := by
  have hget (i : ℕ) : (localPad tables).getD i zeroEntry = entryOf st i := by
    rw [getD_localPad, h.get]
  have hev : (localPad tables).size % 2 = 0 := by rw [size_localPad]; omega
  have hpad : (localPad tables).size / 2 ≤ 2 ^ k := by
    have := h.size_le
    rw [size_localPad, pow_succ] at *
    omega
  have hzero (p : ℕ) (hp : (localPad tables).size / 2 ≤ p) :
      localPair κ (entryOf st (2 * p)) (entryOf st (2 * p + 1)) = [0, 0, 0, 0] := by
    rw [← hget, ← hget, getD_of_le _ (by omega), getD_of_le _ (by omega), localPair_zero]
  unfold localRound posRound
  rw [h.size_t0, pow_succ, Nat.mul_div_cancel _ (by norm_num)]
  simp only [hget]
  conv_rhs =>
    enter [3, u]
    rw [show st.wt.getD (2 * u) 0 = (entryOf st (2 * u)).w from rfl,
      show st.wt.getD (2 * u + 1) 0 = (entryOf st (2 * u + 1)).w from rfl,
      show st.t0.getD (2 * u) 0 = (entryOf st (2 * u)).t0 from rfl,
      show st.t0.getD (2 * u + 1) 0 = (entryOf st (2 * u + 1)).t0 from rfl,
      show st.t1.getD (2 * u) 0 = (entryOf st (2 * u)).t1 from rfl,
      show st.t1.getD (2 * u + 1) 0 = (entryOf st (2 * u + 1)).t1 from rfl,
      show st.t2.getD (2 * u) 0 = (entryOf st (2 * u)).t2 from rfl,
      show st.t2.getD (2 * u + 1) 0 = (entryOf st (2 * u + 1)).t2 from rfl, ← localPair_eq]
  rw [funext fun p ↦ localPair_four κ (entryOf st (2 * p)) (entryOf st (2 * p + 1)),
    sumCoeffs_four, sumCoeffs_four]
  have hext (c : ℕ) := sum_range_extend
    (fun p ↦ (localPair κ (entryOf st (2 * p)) (entryOf st (2 * p + 1))).getD c 0) hpad
    fun p hp ↦ by simp only [hzero p hp]; rcases c with _ | _ | _ | _ | c <;> simp
  rw [hext 0, hext 1, hext 2, hext 3]

/-- Entry `u` of a fold, zero past its half. -/
theorem getD_foldPairsA (r : E) (t : Array E) (u : ℕ) :
    (foldPairsA r t).getD u 0 =
      if u < t.size / 2 then t.getD (2 * u) 0 * (1 + r) + t.getD (2 * u + 1) 0 * r else 0 := by
  split
  · simp [foldPairsA, Array.getD_eq_getD_getElem?, *, show 2 * u < t.size by omega,
      show 2 * u + 1 < t.size by omega]
  · simp [foldPairsA, Array.getD_eq_getD_getElem?, *]

theorem interp_eq (lo hi c : E) : interp lo hi c = lo * (1 + c) + hi * c := by
  unfold interp; ring

/-- **A position fold** keeps the invariant, one variable down. -/
theorem localInv_fold {k : ℕ} {tables : Array LocalEntry} {st : PosState}
    (h : LocalInv (k + 1) tables st) (c : E) :
    LocalInv k (localFold tables c) (posFold st c) where
  size_wt := by simp [posFold, foldPairsA, h.size_wt, pow_succ]
  size_t0 := by simp [posFold, foldPairsA, h.size_t0, pow_succ]
  size_t1 := by simp [posFold, foldPairsA, h.size_t1, pow_succ]
  size_t2 := by simp [posFold, foldPairsA, h.size_t2, pow_succ]
  size_le := by
    have := h.size_le
    simp only [localFold, Array.size_ofFn, size_localPad]
    rw [pow_succ] at this
    omega
  get i := by
    have hpad (j : ℕ) : (localPad tables).getD j zeroEntry = entryOf st j := by
      rw [getD_localPad, h.get]
    have hs := h.size_le
    have hev : (localPad tables).size % 2 = 0 := by rw [size_localPad]; omega
    have hsz : (localPad tables).size ≤ 2 ^ (k + 1) := by
      rw [size_localPad, pow_succ] at *; omega
    simp only [entryOf, posFold, getD_foldPairsA, h.size_wt, h.size_t0, h.size_t1, h.size_t2,
      pow_succ, Nat.mul_div_cancel _ (show 0 < 2 by norm_num)]
    by_cases hi : i < (localPad tables).size / 2
    · have hik : i < 2 ^ k := by omega
      rw [localFold, getD_ofFn_lt _ hi]
      simp only [ite_eq_left hik]
      have h0 := hpad (2 * i)
      have h1 := hpad (2 * i + 1)
      -- `localFold` reads the padded tables with default `⟨0, 0, 0, 0⟩`.
      simp only [zeroEntry] at h0 h1
      rw [h0, h1]
      simp only [entryOf, interp_eq]
    · rw [localFold, getD_of_le _ (by simpa using hi)]
      by_cases hik : i < 2 ^ k
      · simp only [ite_eq_left hik]
        have h0 := hpad (2 * i)
        have h1 := hpad (2 * i + 1)
        rw [getD_of_le _ (by omega)] at h0 h1
        simp only [entryOf, LocalEntry.mk.injEq] at h0 h1
        rw [← h0.1, ← h0.2.1, ← h0.2.2.1, ← h0.2.2.2, ← h1.1, ← h1.2.1, ← h1.2.2.1, ← h1.2.2.2]
        simp
      · simp only [ite_eq_right hik]

theorem size_localFold (tables : Array LocalEntry) (c : E) :
    (localFold tables c).size = halfUp tables.size := by
  simp only [localFold, Array.size_ofFn, size_localPad, halfUp]
  omega

/-- The tables are their own truncation. -/
theorem eq_truncTables {k : ℕ} {tables : Array LocalEntry} {st : PosState}
    (h : LocalInv k tables st) : tables = truncTables tables.size st := by
  apply Array.ext (by simp [truncTables])
  intro i h1 _
  simp only [truncTables, Array.getElem_ofFn]
  rw [← h.get i, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1]
  rfl

/-- **The position rounds** of the Rust send the statement's position rounds, and end on the
first `halfUp^[k]` entries of the statement's last tables. -/
theorem localRounds_eq (κ : E) : ∀ (k : ℕ) (tables : Array LocalEntry) (st : PosState)
    (acc : List E), LocalInv k tables st →
    localRounds κ k tables acc =
      (sumcheckBy (posRound κ) posFold (List.replicate k none) st).bind fun r ↦
        Script.ret (truncTables (halfUp^[k] tables.size) r.2, acc ++ r.1)
  | 0, tables, st, acc, h => by
    simp only [localRounds, List.replicate_zero, sumcheckBy, Script.ret_bind,
      Function.iterate_zero, id, List.append_nil]
    rw [← eq_truncTables h]
  | k + 1, tables, st, acc, h => by
    simp only [localRounds, List.replicate_succ, sumcheckBy, Script.bind_assoc, wire,
      localRound_eq κ h]
    refine Script.bind_congr fun _ ↦ ?_
    simp only [Script.sampleE, Script.bind]
    congr 1
    funext c
    rw [localRounds_eq κ k _ _ _ (localInv_fold h c), size_localFold,
      Function.iterate_succ_apply]
    refine Script.bind_congr fun r ↦ ?_
    simp

end

end ProverAsm.Model.KeccakGkr.Layer
