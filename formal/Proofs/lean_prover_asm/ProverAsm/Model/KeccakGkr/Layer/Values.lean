module

public import ProverAsm.Model.KeccakGkr.Layer.Table

/-!
# A pass's values on quads, and the value at one

With `F := chiSum rd.kappa rd.weights` and `Q := quadSum rd.weights`:

* `pass_values_four`: a pass over quads of rows (`m ≥ 4`) gives the next round's values at `0` and
  infinity, over the pairs of rows of `T` at `eq(point)`, and the round after's quad, over the quads
  at `eq(point.drop 1)`;
* `valueAtOne_eq`: `value_at_one` is `F` of each pair's second row at `eq(point)`.
-/

namespace ProverAsm.Model.KeccakGkr.Layer

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr

@[expose] public section

/-- Pairs at `eq(r :: rest)` as quads at `eq(rest)`: `interp` of the even and odd pairs' sums. -/
theorem sum_pairs_interp (r : E) (rest : List E) (N : ℕ) (f : ℕ → E) :
    ∑ z ∈ Finset.range (2 * N), (eqTable (r :: rest)).getD z 0 * f z =
      interp (∑ G ∈ Finset.range N, (eqTable rest).getD G 0 * f (2 * G))
        (∑ G ∈ Finset.range N, (eqTable rest).getD G 0 * f (2 * G + 1)) r := by
  rw [sum_range_two_mul]
  simp only [getD_eqTable_cons, Nat.mul_mod_right, show ∀ G, (2 * G + 1) % 2 = 1 by omega,
    ite_true, show (1 : ℕ) ≠ 0 by decide, ite_false, Nat.mul_div_right _ (show 0 < 2 by decide),
    show ∀ G, (2 * G + 1) / 2 = G by omega, interp, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun G _ ↦ ?_
  ring2

/-- **A pass's values on quads** (`m ≥ 4`, `m ≡ 0 mod 4`): the next round's values at `0` and
infinity over the pairs of rows at `eq(point)`, and the round after's quad over the quads of rows
at `eq(point.drop 1)`. -/
theorem pass_values_four (rd : RoundData) (T : ℕ → ℕ → E) {L : Rows} {pads : Array Row}
    (point : List E) (write : ℕ → ℕ → Row) (h4 : 4 ≤ L.m) (hm4 : L.m % 4 = 0) (hpt : point ≠ [])
    (hlive : L.live ≤ L.m)
    (hw : ∀ seg < L.segments, ∀ r < L.live, ∀ j < 1600, (write seg r).getD j 0 = T (r + L.m * seg) j)
    (hp : ∀ seg < L.segments, ∀ r, L.live ≤ r → r < L.m → ∀ j < 1600,
      (pads.getD seg #[]).getD j 0 = T (r + L.m * seg) j) :
    let F := chiSum rd.kappa rd.weights
    let Q := quadSum rd.weights
    let N := L.segments * (L.m / 4)
    let e (G : ℕ) : E := (eqTable (point.drop 1)).getD G 0
    (pass rd L pads point write).2 =
      ((∑ z ∈ Finset.range (2 * N), (eqTable point).getD z 0 * F (T (2 * z)),
        ∑ z ∈ Finset.range (2 * N), (eqTable point).getD z 0 *
          Q (fun j ↦ T (2 * z) j + T (2 * z + 1) j)),
        some ⟨∑ G ∈ Finset.range N, e G * F (T (4 * G)),
          ∑ G ∈ Finset.range N, e G * F (T (4 * G + 1)),
          ∑ G ∈ Finset.range N, e G * Q (fun j ↦ T (4 * G) j + T (4 * G + 1) j),
          ∑ G ∈ Finset.range N, e G * Q (fun j ↦ T (4 * G) j + T (4 * G + 2) j),
          ∑ G ∈ Finset.range N, e G * Q (fun j ↦ T (4 * G + 1) j + T (4 * G + 3) j),
          ∑ G ∈ Finset.range N, e G *
            Q (fun j ↦ T (4 * G) j + T (4 * G + 2) j + (T (4 * G + 1) j + T (4 * G + 3) j))⟩) := by
  obtain ⟨r, rest, rfl⟩ := List.exists_cons_of_ne_nil hpt
  have hs := passSums_eq rd T (r :: rest) write (Or.inr ⟨h4, hm4⟩) hlive hw hp
  have hg : min L.m 4 = 4 := Nat.min_eq_right h4
  rw [hg, ite_eq_left rfl] at hs
  have hq (G : ℕ) := quadSums_groupRows_four rd T G
  dsimp only at hq
  unfold pass
  rw [hg, ite_eq_right (by decide : ¬ (4 < 4)), hs]
  simp only [List.drop_succ_cons, List.drop_zero, List.headD_cons, (hq _).1, (hq _).2.1,
    (hq _).2.2.1, (hq _).2.2.2.1, (hq _).2.2.2.2.1, (hq _).2.2.2.2.2.1, (hq _).2.2.2.2.2.2.1,
    (hq _).2.2.2.2.2.2.2, Nat.add_zero]
  rw [sum_pairs_interp, sum_pairs_interp]
  simp only [show ∀ G, 2 * (2 * G) = 4 * G by omega, show ∀ G, 2 * (2 * G + 1) = 4 * G + 2 by omega]

/-- **`value_at_one`**: `F` of each pair's second row, row `2k + 1` of `T`, at `eq(point)`. -/
theorem valueAtOne_eq (rd : RoundData) (T : ℕ → ℕ → E) {rows : Rows} {table pads : Array Row}
    (hT : TableRepr T rows table pads) (hm : 2 ≤ rows.m) (hm2 : rows.m % 2 = 0) (point : List E)
    (hlen : 2 ^ point.length = rows.segments * (rows.m / 2)) :
    valueAtOne rd table rows pads point =
      ∑ k ∈ Finset.range (2 ^ point.length),
        (eqTable point).getD k 0 * chiSum rd.kappa rd.weights (T (2 * k + 1)) := by
  unfold valueAtOne
  dsimp only
  rw [sumRange_eq, size_eqTable]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk := Finset.mem_range.1 hk
  rw [hlen] at hk
  generalize hh' : rows.m / 2 = h at hk
  have hh : 0 < h := by omega
  have hseg : k / h < rows.segments := by
    rw [Nat.div_lt_iff_lt_mul hh]; exact hk
  have hr : 2 * (k % h) + 1 < rows.m := by
    have := Nat.mod_lt k hh; omega
  have hidx : 2 * (k % h) + 1 + rows.m * (k / h) = 2 * k + 1 := by
    have e : rows.m * (k / h) = 2 * (h * (k / h)) := by
      rw [show rows.m = 2 * h by omega, Nat.mul_assoc]
    have := Nat.div_add_mod k h
    omega
  refine congrArg ((eqTable point).getD k 0 * ·) ?_
  rw [(quadSums_eq rd _).1]
  refine fRow_of rd fun j hj ↦ ?_
  rw [rowFn, hT.get _ hseg _ hr j hj, hidx]

end

end ProverAsm.Model.KeccakGkr.Layer
