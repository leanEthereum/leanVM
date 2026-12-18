module

public import LeanVM.Pcs.Zk.Alg.Cancel
public import LeanVM.Pcs.Zk.Alg.BadConds
public import LeanVM.Pcs.Zk.Alg.BadCount

/-!
# The cancelling mask exists outside a small set of challenges

For data in the zero-knowledge layout, a point that hides the data, fold challenges of level `0`
and an out-of-domain point with no coordinate in `K`, every data difference that is zero at the
point is cancelled by a mask difference (`exists_cancelling_masks`), unless the challenges are bad
(`Bad`). Few challenges are bad (`card_bad_le`): at most `42 / |E|` of them.

The same construction moves the first `17` words of a row that is not opened by any amount, with
no data difference and a view that stays zero (`exists_masks_moving_row`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanPcs.ZkAlg
open LeanVM.Prover (stackWordFast)

/-- A list of `n` elements is the list of its entries. -/
theorem ofFn_getD {n : ℕ} (l : List E) (h : l.length = n) :
    List.ofFn (fun k : Fin n ↦ l.getD k 0) = l := by
  subst h
  refine List.ext_getElem (by simp) fun k h₁ h₂ ↦ ?_
  rw [List.getElem_ofFn, List.getD_eq_getElem _ _ h₂]

/-- **A mask difference cancels a data difference.** For data of `2^(e+5)` words in the layout, a
point `p` that hides the data, fold challenges `αs` of level `0` and an out-of-domain point `z`
with no coordinate in `K`, and challenges that are not bad: for every data difference `δ` that is
zero at `p` there are masks `ρ`, zero where the layout holds the data, such that the view of the
table of `δ` and `ρ` vanishes. -/
theorem exists_cancelling_masks {e R : ℕ} (he : 11 ≤ e) (he' : e + 7 ≤ 64)
    (p : Vector E (e + 5)) (hp : hides p = true) (αs z : List E) (hα : αs.length = 6)
    (hz : z.length = e + 7) (hαK : ∀ x ∈ αs, inK x = false) (hzK : ∀ x ∈ z, inK x = false)
    (Q : List ℕ) (hQ : Q.length + 2 ≤ 2 ^ lowBits) (hbad : ¬ Bad p αs z Q)
    (δ : Vector K (2 ^ (e + 5))) (hδ : multilinearEval (δ.toList.map ofK) p.toList = 0) :
    ∃ ρ : Vector K (2 ^ (e + 5 + 2)),
      (∀ i : Fin (2 ^ (e + 5 + 2)), (dataWord (e + 5) i).isSome → ρ[i] = 0) ∧
        ViewVanishes (e + 5 + 2) R (point p).toList z αs Q (table δ ρ) := by
  have hN := conds_of_not_bad he he' p hp αs z hα hz hαK hzK Q hQ hbad
  obtain ⟨ρ, h0, hv⟩ := exists_masks_of_conds (R := R) he' p Q hN δ hδ
  rw [ofFn_getD z hz, ofFn_getD αs hα] at hv
  exact ⟨ρ, h0, hv⟩

/-- **A mask difference moves a row that is not opened.** Under the hypotheses of
`exists_cancelling_masks`, for a position `π` that is not queried and challenges that are not bad
with `π` among the positions: for every `τ` there are masks `ρ` such that the view of the table of
zero data and `ρ` vanishes and the first `17` words of its row at `π` are `τ`. -/
theorem exists_masks_moving_row {e R : ℕ} (he : 11 ≤ e) (he' : e + 7 ≤ 64)
    (hR : e + 1 + R ≤ 64) (p : Vector E (e + 5)) (hp : hides p = true) (αs z : List E)
    (hα : αs.length = 6) (hz : z.length = e + 7) (hαK : ∀ x ∈ αs, inK x = false)
    (hzK : ∀ x ∈ z, inK x = false) (Q : List ℕ) (π : ℕ) (hπ : π < 2 ^ (e + 1 + R))
    (hQπ : ∀ q ∈ Q, q < 2 ^ (e + 1 + R) ∧ q ≠ π) (hQ : Q.length + 3 ≤ 2 ^ lowBits)
    (hbad : ¬ Bad p αs z (π :: Q)) (τ : Fin 17 → K) :
    ∃ ρ : Vector K (2 ^ (e + 5 + 2)),
      (∀ i : Fin (2 ^ (e + 5 + 2)), (dataWord (e + 5) i).isSome → ρ[i] = 0) ∧
        ViewVanishes (e + 5 + 2) R (point p).toList z αs Q (table (Vector.replicate _ 0) ρ) ∧
        (stackWordFast (e + 5 + 2) R (table (Vector.replicate _ 0) ρ).toArray π).take 17 =
          List.ofFn τ := by
  have hN := conds_of_not_bad he he' p hp αs z hα hz hαK hzK (π :: Q)
    (by rw [List.length_cons]; omega) hbad
  obtain ⟨ρ, h0, hv, hτ⟩ := exists_masks_moving_row_of_conds he' hR p Q π hπ hQπ hN τ
  rw [ofFn_getD z hz, ofFn_getD αs hα] at hv
  exact ⟨ρ, h0, hv, hτ⟩

/-- **The masks reach every out-of-domain value.** For an out-of-domain point `z` with no
coordinate in `K`, and every `v`, there are masks `ρ`, zero where the layout holds the data, such
that the table of zero data and `ρ` takes the value `v` at `z`. -/
theorem exists_masks_oodValue {e : ℕ} (he : 2 ≤ e) (z : List E) (hz : z.length = e + 7)
    (hzK : ∀ x ∈ z, inK x = false) (v : E) :
    ∃ ρ : Vector K (2 ^ (e + 5 + 2)),
      (∀ i : Fin (2 ^ (e + 5 + 2)), (dataWord (e + 5) i).isSome → ρ[i] = 0) ∧
        multilinearEval ((table (Vector.replicate _ 0) ρ).toList.map ofK) z = v := by
  classical
  set zf : Fin (e + 7) → E := fun k ↦ z.getD k 0 with hzf
  have hout : ∀ k, zf k ∉ Set.range (algebraMap K E) := fun k ↦
    notMem_range_of_inK_eq_false (hzK _ (by
      show z.getD k 0 ∈ z
      rw [List.getD_eq_getElem _ _ (by rw [hz]; exact k.isLt)]
      exact List.getElem_mem _))
  have hne1 : ∀ k, 1 - zf k ≠ 0 := fun k h ↦
    hout k ⟨1, by rw [map_one]; exact (sub_eq_zero.mp h)⟩
  set c : E := eqb (zf hC) false * cubeEq (fun b ↦ zf (laneC b)) (fun _ ↦ false) with hc
  have hc0 : c ≠ 0 := by
    refine mul_ne_zero (hne1 _) (Finset.prod_ne_zero_iff.mpr fun b _ ↦ ?_)
    simpa using hne1 (laneC b)
  obtain ⟨A, hA⟩ := mleK_surjective_of_two (zLo zf) (b₁ := ⟨0, by omega⟩) (b₂ := ⟨1, by omega⟩)
    (by simp) (hout _) (hout _) (v / c)
  obtain ⟨ρ, hρ0, hρ⟩ := exists_masks (e := e) fun x h u ↦
    if h = false ∧ u = (fun _ ↦ false) then A x else 0
  refine ⟨ρ, hρ0, ?_⟩
  have hcell : ∀ x h u, cell (table (Vector.replicate (2 ^ (e + 5)) 0) ρ) x h u =
      if h = false ∧ u = (fun _ ↦ false) then A x else 0 := fun x h u ↦ by
    rw [cell_table]
    split_ifs with h1 h2 h2
    · exact absurd h1.1 (by simp [h2.1])
    · exact dcell_replicate_zero x _
    · rw [hρ x h u h1]; simp only [h2, and_self, ↓reduceIte]
    · rw [hρ x h u h1]; simp only [h2, ↓reduceIte]
  rw [← ofFn_getD z hz]
  refine (multilinearEval_toList (n := e + 7) _ zf).trans ?_
  rw [eval_cells', sum_bool]
  have htrue : ∀ u, (fun x ↦ cell (table (Vector.replicate (2 ^ (e + 5)) 0) ρ) x true u) =
      fun _ ↦ 0 := fun u ↦ funext fun x ↦ by rw [hcell]; simp
  simp only [htrue, mleK_zero, mul_zero, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single (fun _ ↦ false) (fun u _ hu ↦ ?_) (by simp)]
  · have hfalse : (fun x ↦ cell (table (Vector.replicate (2 ^ (e + 5)) 0) ρ) x false
        (fun _ ↦ false)) = A := funext fun x ↦ by rw [hcell]; simp
    rw [hfalse]
    have hA' : mleK A (zLo zf) = v / c := hA
    show eqb (zf hC) false * (cubeEq (fun b ↦ zf (laneC b)) (fun _ ↦ false) *
      mleK A (zLo zf)) = v
    rw [hA', ← mul_assoc, ← hc, mul_div_cancel₀ _ hc0]
  · have hz0 : (fun x ↦ cell (table (Vector.replicate (2 ^ (e + 5)) 0) ρ) x false u) =
        fun _ ↦ 0 := funext fun x ↦ by rw [hcell]; simp [hu]
    rw [hz0, mleK_zero, mul_zero]

end LeanPcs.Zk

end
