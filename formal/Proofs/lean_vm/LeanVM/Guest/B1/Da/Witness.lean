/-
  LeanVM.Guest.B1.Da.Witness

  A LeanDA witness as `da_verify`'s honest data: its rows' cells, their orthogonality to the dual
  codeword cell by cell, and the root it opens as the tree `da_verify` builds.

  The witness and `Da.MatrixWitness.Opens` are Benedikt Wagner's LeanDA formalization, as ported here.
-/

module

public import LeanVM.Guest.B1.Da.VerifyMath
import LeanVM.ToMathlib.Finset
import Mathlib.Data.List.GetD

/-!
# A witness, cell by cell

`wSyms w i j`: cell `j` of codeword `i` (`LeanDa.listCell`) as words (`LeanDa.Symbol.toE`), padded
outside the matrix, every limb `2` zero (`wSyms_top`); `wLog w`:
the padded count's log. `witness_eq`: the witness is `⟨daRows r (wSyms w)⟩`; `wDot`: each row is
orthogonal to the dual codeword of `z`, cell by cell; `opens_eq`: the root it opens is
`daRoot r (wLog w) (wSyms w)`.
-/

namespace LeanVM.Guest.B1.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

@[expose] public section

/-- A witness's cells: cell `j` of codeword `i`, its symbols as words, padded outside the matrix. -/
def wSyms (w : LeanVM.Da.MatrixWitness) (i j : ℕ) : List E :=
  if i < w.rows.length ∧ j < 128 then (LeanDa.listCell (w.rows.getD i []) j).map LeanDa.Symbol.toE
  else List.replicate 128 0

/-- **A witness's cells have zero limbs `2`.** -/
theorem wSyms_top (w : LeanVM.Da.MatrixWitness) (i j : ℕ) : ∀ c ∈ wSyms w i j, c.limb 2 = 0 := by
  intro c hc
  unfold wSyms at hc
  split at hc
  · obtain ⟨s, -, rfl⟩ := List.mem_map.mp hc
    rfl
  · rw [List.eq_of_mem_replicate hc]
    exact limb_zero 2

/-- The padded count's log: every matrix has `LeanDa.maxRows` rows. -/
def wLog (_w : LeanVM.Da.MatrixWitness) : ℕ := LeanDa.logMaxRows

/-- A list of `128` blocks of `128` is the flattening of its blocks. -/
theorem flatMap_blocks {α : Type} (l : List α) (d : α) (hl : l.length = 128 * 128) (f : ℕ → List α)
    (hf : ∀ j, (f j).length = 128) (hfj : ∀ j < 128, f j = (l.drop (128 * j)).take 128) :
    (List.range 128).flatMap f = l := by
  have hlen := length_flatMap_range f 128 128 hf
  refine List.ext_getElem (by rw [hlen, hl]) fun k h1 h2 => ?_
  have hk : k = 128 * (k / 128) + k % 128 := by omega
  rw [← List.getD_eq_getElem _ d h1, ← List.getD_eq_getElem _ d h2]
  conv_lhs => rw [hk]
  rw [flatMap_getD f 128 hf d 128 (k / 128) (k % 128) (by omega) (by omega), hfj _ (by omega)]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop]
  rw [ite_pos' (by omega)]
  congr 2
  omega

theorem wSyms_length (w : LeanVM.Da.MatrixWitness)
    (hrow : ∀ row ∈ w.rows, row.length = 2 ^ LeanDa.logM) (i j : ℕ) : (wSyms w i j).length = 128 := by
  unfold wSyms
  split
  · rename_i h
    have hl := hrow (w.rows.getD i []) (by rw [List.getD_eq_getElem _ _ h.1]; exact List.getElem_mem _)
    rw [List.length_map, LeanDa.listCell, LeanDa.cellSymbols, List.length_take, List.length_drop, hl]
    simp only [LeanDa.logM]
    omega
  · rw [List.length_replicate]

/-- **A witness is its cells.** -/
theorem witness_eq {w : LeanVM.Da.MatrixWitness} {root : LeanPcs.Digest320} {z : E} (hw : w.Opens root z) :
    w = ⟨daRows w.rows.length (wSyms w)⟩ := by
  obtain ⟨-, -, hrow, -, -⟩ := hw
  obtain ⟨rows⟩ := w
  simp only at hrow ⊢
  congr 1
  refine List.ext_getElem (by simp [daRows]) fun i h1 h2 => ?_
  simp only [daRows, List.getElem_map, List.getElem_range]
  have hl := hrow _ (List.getElem_mem h1)
  simp only [LeanDa.logM] at hl
  rw [flatMap_blocks (rows[i].map LeanDa.Symbol.toE) 0 (by rw [List.length_map, hl]) _
    (wSyms_length ⟨rows⟩ hrow i) fun j hj => ?_, List.map_map]
  · exact (List.map_id _).symm.trans (List.map_congr_left fun s _ ↦ rfl)
  simp only [wSyms, h1, hj, and_self, ite_true, LeanDa.listCell, LeanDa.cellSymbols,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some, mul_comm j 128,
    List.map_take, List.map_drop]

theorem wSyms_len {w : LeanVM.Da.MatrixWitness} {root : LeanPcs.Digest320} {z : E} (hw : w.Opens root z)
    (i j : ℕ) : (wSyms w i j).length = 128 := wSyms_length w hw.2.2.1 i j

/-- **A witness's rows are orthogonal to the dual codeword**, cell by cell. -/
theorem wDot {w : LeanVM.Da.MatrixWitness} {root : LeanPcs.Digest320} {z : E} (hw : w.Opens root z) :
    ∀ i < w.rows.length, ∑ h ∈ Finset.range 128, ∑ e ∈ Finset.range 128,
      dualAt z (128 * h + e) * (wSyms w i h).getD e 0 = 0 := by
  intro i hi
  have hw' := hw
  rw [witness_eq hw] at hw'
  have hlen : (daRows w.rows.length (wSyms w)).length = w.rows.length := by simp [daRows]
  have hrow := hw'.2.2.2.2 ((daRows w.rows.length (wSyms w))[i]'(by rw [hlen]; exact hi))
    (List.getElem_mem _)
  have he : (daRows w.rows.length (wSyms w))[i]'(by rw [hlen]; exact hi) =
      ((List.range 128).flatMap (wSyms w i)).map symbolOf := by simp [daRows]
  have hrt : ∀ c ∈ (List.range 128).flatMap (wSyms w i), c.limb 2 = 0 := fun c hc => by
    obtain ⟨h, -, hc⟩ := List.mem_flatMap.mp hc
    exact wSyms_top w i h c hc
  have hfun := dual_mul_rowE z hrt
  rw [he, LeanDa.innerProduct_eq_sum, Finset.sum_congr rfl fun b _ => hfun b,
    Fin.sum_univ_eq_sum_range (fun b => dualAt z b *
      ((List.range 128).flatMap (wSyms w i)).getD b 0) (2 ^ 14),
    show 2 ^ 14 = 128 * 128 by norm_num, Finset.sum_range_mul 128 128] at hrow
  refine (Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun e he => ?_).trans hrow
  have hj' := Finset.mem_range.mp hj
  have he' := Finset.mem_range.mp he
  rw [flatMap_getD (wSyms w i) 128 (wSyms_len hw i) 0 128 j e hj' he']

/-- **The root a witness opens** is the tree `da_verify` builds over its cells. -/
theorem opens_eq {w : LeanVM.Da.MatrixWitness} {root : LeanPcs.Digest320} {z : E} (hw : w.Opens root z) :
    root = daRoot w.rows.length (wLog w) (wSyms w) := by
  have ho := opens_of (z := z) hw.1 hw.2.1 rfl (wSyms_len hw) (fun i _ h _ ↦ wSyms_top w i h) (wDot hw)
  rw [← witness_eq hw] at ho
  exact hw.2.2.2.1.symm.trans ho.2.2.2.1

end
end LeanVM.Guest.B1.Da
