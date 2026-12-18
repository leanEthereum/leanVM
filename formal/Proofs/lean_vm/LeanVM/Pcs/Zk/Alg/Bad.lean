module

public import LeanVM.Pcs.Zk.Alg.Cancel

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

set_option warningAsError false in -- TODO(ZKALG): until the proof below is written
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
  sorry -- TODO(ZKALG)

set_option warningAsError false in -- TODO(ZKALG): until the proof below is written
open Classical in
/-- **Few challenges are bad**: among the fold challenges of level `0` and the out-of-domain
points, at most `42 |E|^(e+12)` of the `|E|^(e+13)` are bad, for query positions that give fewer
than `2^lowBits` points. -/
theorem card_bad_le {e : ℕ} (he : lowBits ≤ e) (p : Vector E (e + 5)) (Q : List ℕ)
    (hQ : Q.length < 2 ^ lowBits) :
    (Finset.univ.filter fun c : (Fin 6 → E) × (Fin (e + 7) → E) ↦
      Bad p (List.ofFn c.1) (List.ofFn c.2) Q).card ≤ 42 * Fintype.card E ^ (e + 12) := by
  sorry -- TODO(ZKALG)

set_option warningAsError false in -- TODO(ZKALG): until the proof below is written
/-- **A mask difference moves a row that is not opened.** Under the hypotheses of
`exists_cancelling_masks`, for a position `π` that is not queried and challenges that are not bad
with `π` among the positions: for every `τ` there are masks `ρ` such that the view of the table of
zero data and `ρ` vanishes and the first `17` words of its row at `π` are `τ`. -/
theorem exists_masks_moving_row {e R : ℕ} (he : 11 ≤ e) (he' : e + 7 ≤ 64)
    (hR : e + 1 + R ≤ 64) (p : Vector E (e + 5)) (hp : hides p = true) (αs z : List E) (hα : αs.length = 6)
    (hz : z.length = e + 7) (hαK : ∀ x ∈ αs, inK x = false) (hzK : ∀ x ∈ z, inK x = false)
    (Q : List ℕ) (π : ℕ) (hπ : π < 2 ^ (e + 1 + R))
    (hQπ : ∀ q ∈ Q, q < 2 ^ (e + 1 + R) ∧ q ≠ π) (hQ : Q.length + 3 ≤ 2 ^ lowBits)
    (hbad : ¬ Bad p αs z (π :: Q)) (τ : Fin 17 → K) :
    ∃ ρ : Vector K (2 ^ (e + 5 + 2)),
      (∀ i : Fin (2 ^ (e + 5 + 2)), (dataWord (e + 5) i).isSome → ρ[i] = 0) ∧
        ViewVanishes (e + 5 + 2) R (point p).toList z αs Q (table (Vector.replicate _ 0) ρ) ∧
        (stackWordFast (e + 5 + 2) R (table (Vector.replicate _ 0) ρ).toArray π).take 17 =
          List.ofFn τ := by
  sorry -- TODO(ZKALG)

end LeanPcs.Zk

end
