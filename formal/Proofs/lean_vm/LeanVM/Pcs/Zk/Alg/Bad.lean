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

end LeanPcs.Zk

end
