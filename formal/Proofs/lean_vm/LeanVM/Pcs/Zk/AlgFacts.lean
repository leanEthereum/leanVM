module

public import LeanVM.Pcs.Zk.Coupling
public import LeanVM.Pcs.Zk.Alg.Bad
import Mathlib.Algebra.CharP.Two

/-!
# The algebra of the layout, as the zero-knowledge proof takes it

`algFacts`: the hypotheses `AlgFacts good` of the steps' proofs, from the algebra of
`LeanVM/Pcs/Zk/Alg/`, for the challenges `good`: the point hides the data, there are six fold
challenges of level `0`, none in `K`, the out-of-domain point has no coordinate in `K`, the opened
positions are few, and the challenges are not `Bad`.

One fact on the layout is not in the algebra yet and stays a hypothesis of `algFacts`: some data
takes any value at a point that hides the data.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (stackWordFast stackTableA basisTableA prodRound prodFold wire)

/-- **The good challenges** of an opening of data of `2^n` words at the point `p`: `p` hides the
data, the fold challenges of level `0` are six, none in `K`, the out-of-domain point has `n + 2`
coordinates, none in `K`, the opened positions are at most `2^lowBits - 2`, and the challenges are
not `Bad`. -/
def good (n _logInvRate : Nat) (p : Vector E n) (oodPoint : List E) (coins : Level0Coins) : Prop :=
  Zk.hides p = true ∧ coins.alphas.length = 6 ∧ oodPoint.length = n + 2 ∧
    (∀ x ∈ coins.alphas, inK x = false) ∧ (∀ x ∈ oodPoint, inK x = false) ∧
    coins.queries.length + 2 ≤ 2 ^ lowBits ∧
    ∀ (e : Nat) (h : n = e + 5), ¬ Bad (h ▸ p) coins.alphas oodPoint coins.queries

/-- The weight and the table folded together are each folded. -/
theorem foldl_prodFold (alphas : List E) (w p : Array E) :
    alphas.foldl prodFold (w, p) = (foldedTable alphas w, foldedTable alphas p) := by
  induction alphas generalizing w p with
  | nil => rfl
  | cons α rest ih => exact ih _ _

/-- **A table whose view of level `0` vanishes is invisible.** -/
theorem invisible_of_viewVanishes {m logInvRate : Nat} {point oodPoint : List E}
    {coins : Level0Coins} {table : Vector K (2 ^ m)} (hα : coins.alphas.length = 6)
    (h : ViewVanishes m logInvRate point oodPoint coins.alphas coins.queries table) :
    Invisible m logInvRate point oodPoint coins table where
  rounds i hi x hx := by
    have hr := h.rounds coins.epsilon i (by rw [hα]; exact hi)
    rw [level0Fold, level0Weight, foldl_prodFold, hr] at hx
    simp only [wire, List.headD_cons, List.drop_succ_cons, List.drop_zero, List.mem_cons,
      List.not_mem_nil, or_false, or_self] at hx
    exact hx
  folded x hx := by
    have hf := h.folded
    rw [level0Fold, foldl_prodFold, List.take_of_length_le (by rw [hα]; exact le_rfl), hf] at hx
    simp only [Array.toList_replicate, List.mem_replicate] at hx
    exact hx.2
  rows q hq x hx := by
    rw [h.rows q hq] at hx
    exact (List.mem_replicate.mp hx).2
  ood := h.oodValue

/-- **The algebra of the layout** for the good challenges, given the fact on the layout that is
not in the algebra yet. -/
theorem algFacts
    (hdata : ∀ (n : Nat) (p : Vector E n), Zk.hides p = true → ∀ value : E,
      ∃ data : Vector K (2 ^ n), evalWords data p.toList = value) :
    AlgFacts good where
  layoutEval n logInvRate hvalid data masks p := by
    obtain ⟨e, rfl⟩ : ∃ e, n = e + 5 := ⟨n - 5, by
      have := hvalid.2; simp only [Zk.minVariables] at this; omega⟩
    exact multilinearEval_table_point data masks p
  existsData := hdata
  existsOodMask n logInvRate hvalid oodPoint hlen hall data := by
    obtain ⟨e, rfl⟩ : ∃ e, n = e + 5 := ⟨n - 5, by
      have := hvalid.2; simp only [Zk.minVariables] at this; omega⟩
    have hzK : ∀ x ∈ oodPoint, inK x = false := fun x hx ↦ by
      simpa using List.all_eq_true.mp hall x hx
    obtain ⟨masks, -, hmasks⟩ := exists_masks_oodValue (e := e)
      (by have := hvalid.2; simp only [Zk.minVariables] at this; omega) oodPoint hlen hzK
      (evalWords (Zk.table data (Vector.replicate _ 0)) oodPoint)
    have h : evalWords (Zk.table (Vector.replicate _ 0) masks) oodPoint =
        evalWords (Zk.table data (Vector.replicate _ 0)) oodPoint := hmasks
    exact ⟨masks, by rw [table_eq_add, evalWords_add, h, CharTwo.add_self_eq_zero]⟩
  cancel n logInvRate hvalid p oodPoint coins hgood data hdata := by
    obtain ⟨e, rfl⟩ : ∃ e, n = e + 5 := ⟨n - 5, by
      have := hvalid.2; simp only [Zk.minVariables] at this; omega⟩
    obtain ⟨hp, hα, hz, hαK, hzK, hQ, hbad⟩ := hgood
    have he : 11 ≤ e := by have := hvalid.2; simp only [Zk.minVariables] at this; omega
    have he' : e + 7 ≤ 64 := by
      have := hvalid.1.2.1; simp only [maxVariables] at this; omega
    obtain ⟨masks, -, hv⟩ := exists_cancelling_masks (R := logInvRate) he he' p hp coins.alphas
      oodPoint hα hz hαK hzK coins.queries hQ (hbad e rfl) data hdata
    exact ⟨masks, invisible_of_viewVanishes hα hv⟩
  moveBlock n logInvRate hvalid p oodPoint coins leaf hgood hleaf hqueries block hblock := by
    obtain ⟨e, rfl⟩ : ∃ e, n = e + 5 := ⟨n - 5, by
      have := hvalid.2; simp only [Zk.minVariables] at this; omega⟩
    obtain ⟨hp, hα, hz, hαK, hzK, hQ, hbad⟩ := hgood
    have he : 11 ≤ e := by have := hvalid.2; simp only [Zk.minVariables] at this; omega
    have he' : e + 7 ≤ 64 := by
      have := hvalid.1.2.1; simp only [maxVariables] at this; omega
    have hR : e + 1 + logInvRate ≤ 64 := by
      have h4 : logInvRate ≤ 4 := hvalid.1.2.2.2
      omega
    have hexp : e + 5 - 4 + logInvRate = e + 1 + logInvRate := by omega
    rw [hexp] at hleaf hqueries
    obtain ⟨masks, -, hv, hτ⟩ := exists_masks_moving_row (R := logInvRate) he he' hR p hp
      coins.alphas oodPoint hα hz hαK hzK coins.queries leaf hleaf hqueries
      (by simpa only [List.length_cons, Nat.add_assoc] using hQ) (hbad e rfl)
      (fun i : Fin 17 ↦ block.getD i 0)
    refine ⟨masks, invisible_of_viewVanishes hα hv, ?_⟩
    rw [hτ]
    refine List.ext_getElem (by simp [hblock]) fun i h1 h2 ↦ ?_
    rw [List.getElem_ofFn, List.getD_eq_getElem _ _ h2]

end LeanPcs.Zk

end
