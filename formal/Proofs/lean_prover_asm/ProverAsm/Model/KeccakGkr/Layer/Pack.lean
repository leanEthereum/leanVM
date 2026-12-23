module

public import ProverAsm.Model.KeccakGkr.Layer.Algebra
public import ProverAsm.Model.KeccakGkr.Layer.Product
public import ProverAsm.Model.KeccakGkr.Eval.Basic

/-!
# The statement's pack rounds, read

What the statement's pack rounds (`packRound`, `packFold`) compute, in terms the model's rounds
compute too:

* `chiSum`, `quadSum`: a row's χ sum `F` and its quadratic part `Q`, the same as the model's
  `fRow`, `qRow` (`fRow_eq_chiSum`, `qRow_eq_quadSum`);
* `packRound_eq`: a round's coefficients are `Σ_z eq·F(lo)`, `Σ_z eq·(F(lo) + F(hi) + Q(lo + hi))`
  and `Σ_z eq·Q(lo + hi)`;
* `fullSum`: the claim a state stands for, `Σ_z eq(rest, z)·F(row z)`; `fullSum_eq_round` (the
  claim from a round's values at `0` and `1`), `polyEval_packRound` (a round at a challenge is the
  folded state's claim);
* `getD_eqTable_cons`, `sum_range_two_mul`: the equality table of `r :: rest` and sums over pairs;
* `sumcheckBy_append`: a sumcheck over two lists of rounds is one after the other.
-/

namespace ProverAsm.Model.KeccakGkr.Layer

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr

@[expose] public section

/-! ## A row's χ sum -/

/-- `F`: a row's χ sum, `Σ_j w_j·(κ·t_j + (κ + t_{j+1})·t_{j+2})`. -/
def chiSum (κ : E) (w : Array E) (t : ℕ → E) : E :=
  ∑ j ∈ Finset.range 1600,
    w.getD j 0 * (κ * t j + (κ + t (keccakAlong j 1)) * t (keccakAlong j 2))

/-- `Q`: its quadratic part, `Σ_j w_j·t_{j+1}·t_{j+2}`. -/
def quadSum (w : Array E) (t : ℕ → E) : E :=
  ∑ j ∈ Finset.range 1600, w.getD j 0 * (t (keccakAlong j 1) * t (keccakAlong j 2))

theorem chiSum_congr (κ : E) (w : Array E) {t u : ℕ → E} (h : ∀ j < 1600, t j = u j) :
    chiSum κ w t = chiSum κ w u := by
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj := Finset.mem_range.1 hj
  rw [h j hj, h _ (along_lt' hj 1), h _ (along_lt' hj 2)]

theorem quadSum_congr (w : Array E) {t u : ℕ → E} (h : ∀ j < 1600, t j = u j) :
    quadSum w t = quadSum w u := by
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj := Finset.mem_range.1 hj
  rw [h _ (along_lt' hj 1), h _ (along_lt' hj 2)]

/-- `F` on the line `X + c·Y`. -/
theorem chiSum_line (κ : E) (w : Array E) (X Y : ℕ → E) (c : E) :
    chiSum κ w (fun i ↦ X i + c * Y i) =
      chiSum κ w X + c * (chiSum κ w X + chiSum κ w (fun i ↦ X i + Y i) + quadSum w Y) +
        c ^ 2 * quadSum w Y := by
  simp only [chiSum, quadSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring2

/-- `Q` on the line `X + c·Y`. -/
theorem quadSum_line (w : Array E) (X Y : ℕ → E) (c : E) :
    quadSum w (fun i ↦ X i + c * Y i) =
      quadSum w X + c * (quadSum w X + quadSum w (fun i ↦ X i + Y i) + quadSum w Y) +
        c ^ 2 * quadSum w Y := by
  simp only [quadSum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring2

theorem along_along_2_3 (j : ℕ) (hj : j < 1600) : keccakAlong (keccakAlong j 3) 2 = j := by
  simp only [keccakAlong]; omega

theorem along_along_3_2 (j : ℕ) (hj : j < 1600) : keccakAlong (keccakAlong j 2) 3 = j := by
  simp only [keccakAlong]; omega

/-- Reindexing a sum over the positions by `j ↦ j + 2` along a row. -/
theorem sum_along_two (f : ℕ → E) :
    ∑ j ∈ Finset.range 1600, f (keccakAlong j 2) = ∑ j ∈ Finset.range 1600, f j := by
  refine Finset.sum_nbij' (fun j ↦ keccakAlong j 2) (fun j ↦ keccakAlong j 3) ?_ ?_ ?_ ?_ ?_
  · intro j hj; exact Finset.mem_coe.2 (Finset.mem_range.2 (along_lt' (Finset.mem_range.1 hj) 2))
  · intro j hj; exact Finset.mem_coe.2 (Finset.mem_range.2 (along_lt' (Finset.mem_range.1 hj) 3))
  · intro j hj; exact along_along_3_2 j (Finset.mem_range.1 hj)
  · intro j hj; exact along_along_2_3 j (Finset.mem_range.1 hj)
  · intro j _; rfl

/-- **The model's `F` is the statement's**: its constant `κ·(w_j + w_{j+2})` moves `κ·w_{j+2}`
onto `t_{j+2}`, one position along. -/
theorem fRow_eq_chiSum (rd : RoundData) (t : ℕ → E) :
    fRow rd t = chiSum rd.kappa rd.weights t := by
  have hshift := sum_along_two fun j ↦ rd.kappa * rd.weights.getD j 0 * t j
  have hsplit : fRow rd t = quadSum rd.weights t +
      ∑ j ∈ Finset.range 1600, rd.kappa * rd.weights.getD j 0 * t (keccakAlong j 2) +
      ∑ j ∈ Finset.range 1600, rd.kappa * rd.weights.getD (keccakAlong j 2) 0 *
        t (keccakAlong j 2) := by
    simp only [fRow, quadSum, RoundData.constant, show keccakBits = 1600 from rfl,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hchi : chiSum rd.kappa rd.weights t = quadSum rd.weights t +
      ∑ j ∈ Finset.range 1600, rd.kappa * rd.weights.getD j 0 * t (keccakAlong j 2) +
      ∑ j ∈ Finset.range 1600, rd.kappa * rd.weights.getD j 0 * t j := by
    simp only [chiSum, quadSum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsplit, hchi, hshift]

theorem qRow_eq_quadSum (rd : RoundData) (t : ℕ → E) : qRow rd t = quadSum rd.weights t := by
  simp only [qRow, quadSum, show keccakBits = 1600 from rfl]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-! ## Equality tables and pairs -/

theorem eqTable_one (r : E) : eqTable [r] = #[1 + r, r] := by
  simp [eqTable]

theorem getD_eqTable_cons (r : E) (rest : List E) (z : ℕ) :
    (eqTable (r :: rest)).getD z 0 =
      (if z % 2 = 0 then 1 + r else r) * (eqTable rest).getD (z / 2) 0 := by
  rw [show r :: rest = [r] ++ rest from rfl, eqTable_append_getD, eqTable_one]
  simp only [List.length_singleton, pow_one]
  rcases Nat.mod_two_eq_zero_or_one z with h | h <;> simp [h]

/-- A sum over `2N` indices as a sum over the `N` pairs. -/
theorem sum_range_two_mul (N : ℕ) (f : ℕ → E) :
    ∑ z ∈ Finset.range (2 * N), f z = ∑ z ∈ Finset.range N, (f (2 * z) + f (2 * z + 1)) := by
  rw [Nat.mul_comm, sum_range_mul]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.sum_range_succ, Finset.sum_range_one, Nat.add_zero]

/-- The equality table sums to one. -/
theorem sum_eqTable (p : List E) :
    ∑ z ∈ Finset.range (2 ^ p.length), (eqTable p).getD z 0 = 1 := by
  induction p with
  | nil => simp [eqTable]
  | cons r p ih =>
    rw [List.length_cons, pow_succ, Nat.mul_comm, sum_range_two_mul]
    simp only [getD_eqTable_cons, Nat.mul_mod_right, Nat.mul_add_mod, Nat.reduceMod,
      ite_true, show (1 : ℕ) ≠ 0 by decide, ite_false, Nat.mul_div_right _ (show 0 < 2 by norm_num),
      show ∀ z, (2 * z + 1) / 2 = z by omega]
    refine Eq.trans (Finset.sum_congr rfl fun z _ ↦ ?_) ih
    ring2

/-! ## The statement's round -/

theorem sumCoeffs_congr {k n : ℕ} {v u : ℕ → List E} (h : ∀ i < n, v i = u i) :
    sumCoeffs k n v = sumCoeffs k n u := by
  unfold sumCoeffs
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih fun i hi ↦ h i (by omega), h n (by omega)]

/-- **A pack round's coefficients**: over the pairs of rows `lo = 2z`, `hi = 2z + 1` at
`eq(rest.tail, z)`, `F(lo)`, `F(lo) + F(hi) + Q(lo + hi)` and `Q(lo + hi)`. -/
theorem packRound_eq (κ : E) (w : Array E) (st : PackState) :
    packRound κ w st =
      [∑ z ∈ Finset.range (2 ^ (st.rest.length - 1)),
          (eqTable st.rest.tail).getD z 0 * chiSum κ w (st.get (2 * z)),
        ∑ z ∈ Finset.range (2 ^ (st.rest.length - 1)),
          (eqTable st.rest.tail).getD z 0 * (chiSum κ w (st.get (2 * z)) +
            chiSum κ w (st.get (2 * z + 1)) +
            quadSum w (fun j ↦ st.get (2 * z) j + st.get (2 * z + 1) j)),
        ∑ z ∈ Finset.range (2 ^ (st.rest.length - 1)),
          (eqTable st.rest.tail).getD z 0 *
            quadSum w (fun j ↦ st.get (2 * z) j + st.get (2 * z + 1) j)] := by
  unfold packRound
  dsimp only
  have hinner (z : ℕ) :
      sumCoeffs 3 1600 (fun j ↦ scaleCoeffs (w.getD j 0) (chiCoeffs κ
        ((Array.ofFn (n := 1600) fun j ↦ st.get (2 * z) j.val).getD j 0)
        ((Array.ofFn (n := 1600) fun j ↦
          (Array.ofFn (n := 1600) fun j ↦ st.get (2 * z) j.val).getD j.val 0 +
            st.get (2 * z + 1) j.val).getD j 0)
        ((Array.ofFn (n := 1600) fun j ↦ st.get (2 * z) j.val).getD (keccakAlong j 1) 0)
        ((Array.ofFn (n := 1600) fun j ↦
          (Array.ofFn (n := 1600) fun j ↦ st.get (2 * z) j.val).getD j.val 0 +
            st.get (2 * z + 1) j.val).getD (keccakAlong j 1) 0)
        ((Array.ofFn (n := 1600) fun j ↦ st.get (2 * z) j.val).getD (keccakAlong j 2) 0)
        ((Array.ofFn (n := 1600) fun j ↦
          (Array.ofFn (n := 1600) fun j ↦ st.get (2 * z) j.val).getD j.val 0 +
            st.get (2 * z + 1) j.val).getD (keccakAlong j 2) 0))) =
      [chiSum κ w (st.get (2 * z)),
        chiSum κ w (st.get (2 * z)) + chiSum κ w (st.get (2 * z + 1)) +
          quadSum w (fun j ↦ st.get (2 * z) j + st.get (2 * z + 1) j),
        quadSum w (fun j ↦ st.get (2 * z) j + st.get (2 * z + 1) j)] := by
    have hlo (k : ℕ) (hk : k < 1600) :
        (Array.ofFn (n := 1600) fun j ↦ st.get (2 * z) j.val).getD k 0 = st.get (2 * z) k :=
      getD_ofFn_lt _ hk 0
    have hd (k : ℕ) (hk : k < 1600) :
        (Array.ofFn (n := 1600) fun j ↦
          (Array.ofFn (n := 1600) fun j ↦ st.get (2 * z) j.val).getD j.val 0 +
            st.get (2 * z + 1) j.val).getD k 0 = st.get (2 * z) k + st.get (2 * z + 1) k := by
      rw [getD_ofFn_lt _ hk]; simp only; rw [hlo k hk]
    rw [show (sumCoeffs 3 1600 fun j ↦ scaleCoeffs (w.getD j 0) (chiCoeffs κ _ _ _ _ _ _)) =
        sumCoeffs 3 1600 fun j ↦
          [w.getD j 0 * (κ * st.get (2 * z) j + (κ + st.get (2 * z) (keccakAlong j 1)) *
              st.get (2 * z) (keccakAlong j 2)),
            w.getD j 0 * (κ * (st.get (2 * z) j + st.get (2 * z + 1) j) +
              (st.get (2 * z) (keccakAlong j 1) + st.get (2 * z + 1) (keccakAlong j 1)) *
                st.get (2 * z) (keccakAlong j 2) +
              (κ + st.get (2 * z) (keccakAlong j 1)) *
                (st.get (2 * z) (keccakAlong j 2) + st.get (2 * z + 1) (keccakAlong j 2))),
            w.getD j 0 * ((st.get (2 * z) (keccakAlong j 1) + st.get (2 * z + 1) (keccakAlong j 1)) *
              (st.get (2 * z) (keccakAlong j 2) + st.get (2 * z + 1) (keccakAlong j 2)))] from by
      refine sumCoeffs_congr fun j hj ↦ ?_
      rw [hlo j hj, hlo _ (along_lt' hj 1), hlo _ (along_lt' hj 2), hd j hj,
        hd _ (along_lt' hj 1), hd _ (along_lt' hj 2)]
      simp only [chiCoeffs, scaleCoeffs_three]]
    rw [sumCoeffs_three]
    simp only [List.cons.injEq, and_true]
    refine ⟨Finset.sum_congr rfl fun j _ ↦ rfl, ?_, Finset.sum_congr rfl fun j _ ↦ rfl⟩
    simp only [chiSum, quadSum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring2
  simp only [hinner, scaleCoeffs_three, sumCoeffs_three]

/-! ## The claim a state stands for -/

/-- The claim a state stands for: `Σ_z eq(rest, z)·F(row z)`. -/
def fullSum (κ : E) (w : Array E) (st : PackState) : E :=
  ∑ z ∈ Finset.range (2 ^ st.rest.length), (eqTable st.rest).getD z 0 * chiSum κ w (st.get z)

/-- **The claim from a round's values** at `0` and `1`, `r` the round's coordinate:
`(1 + r)·h(0) + r·h(1)`. -/
theorem fullSum_eq_round (κ : E) (w : Array E) {st : PackState} {r : E} {rest : List E}
    (h : st.rest = r :: rest) :
    fullSum κ w st = (1 + r) * (packRound κ w st).getD 0 0 +
      r * ((packRound κ w st).getD 0 0 + (packRound κ w st).getD 1 0 +
        (packRound κ w st).getD 2 0) := by
  rw [packRound_eq, fullSum, h]
  simp only [List.length_cons, Nat.add_sub_cancel, List.tail_cons, List.getD_cons_zero,
    List.getD_cons_succ]
  rw [pow_succ, Nat.mul_comm, sum_range_two_mul]
  simp only [getD_eqTable_cons, Nat.mul_mod_right, show ∀ z, (2 * z + 1) % 2 = 1 by omega,
    ite_true, show (1 : ℕ) ≠ 0 by decide, ite_false, Nat.mul_div_right _ (show 0 < 2 by norm_num),
    show ∀ z, (2 * z + 1) / 2 = z by omega, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  ring2

/-- Row `z` of a fold, at position `j`. -/
theorem packFold_get (st : PackState) (c : E) {z j : ℕ} (hz : z < 2 ^ (st.rest.length - 1))
    (hj : j < 1600) :
    (packFold st c).get z j = st.get (2 * z) j + c * (st.get (2 * z) j + st.get (2 * z + 1) j) := by
  simp only [packFold]
  rw [getD_ofFn_lt _ hz, getD_ofFn_lt _ hj]

/-- **A round at a challenge** is the claim of the state folded there. -/
theorem polyEval_packRound (κ : E) (w : Array E) (st : PackState) (c : E) :
    polyEval (packRound κ w st) c = fullSum κ w (packFold st c) := by
  rw [packRound_eq, polyEval_three, fullSum, show (packFold st c).rest = st.rest.tail from rfl,
    List.length_tail, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz := Finset.mem_range.1 hz
  rw [chiSum_congr κ w fun j hj ↦ packFold_get st c hz hj, chiSum_line]
  have hhi : chiSum κ w (fun j ↦ st.get (2 * z) j + (st.get (2 * z) j + st.get (2 * z + 1) j)) =
      chiSum κ w (st.get (2 * z + 1)) := by
    congr 1; funext j; ring2
  rw [hhi]
  ring

/-! ## Sumchecks in two parts -/

theorem sumcheckBy_append {σ : Type} (round : σ → List E) (fold : σ → E → σ) :
    ∀ (m1 m2 : List (Option E)) (st : σ), sumcheckBy round fold (m1 ++ m2) st =
      (sumcheckBy round fold m1 st).bind fun r1 ↦
        (sumcheckBy round fold m2 r1.2).bind fun r2 ↦ Script.ret (r1.1 ++ r2.1, r2.2)
  | [], m2, st => by
    simp only [List.nil_append, sumcheckBy, Script.ret_bind, List.nil_append]
    exact (Script.bind_ret _).symm
  | mode :: m1, m2, st => by
    simp only [List.cons_append, sumcheckBy, Script.bind_assoc]
    refine Script.bind_congr fun _ _ ↦ ?_
    simp only [Script.sampleE, Script.bind]
    congr 1
    funext c
    rw [sumcheckBy_append round fold m1 m2, Script.bind_assoc]
    refine Script.bind_congr fun r1 _ ↦ ?_
    rw [Script.bind_assoc]
    refine Script.bind_congr fun r2 _ ↦ ?_
    rw [Script.ret_bind, List.cons_append]

end

end ProverAsm.Model.KeccakGkr.Layer
