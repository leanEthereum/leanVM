/-
  LeanVM.Guest.B1.Sig.SphincsGluePaths

  The paths' part of `verify_lean_sphincs`'s parts: the windows' arms and the layers' T cells give
  the premises of `sp_low_path` and `sp_top_path_root`.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsGlueCells
public import LeanVM.Guest.B1.Sig.SharedSpe
public import LeanVM.Guest.B1.Sig.SpPaths
import Mathlib.Tactic.IntervalCases

/-!
# The paths, in the check's parts

Lower layer `l`'s window takes the arm `spWinArm ρ l`, the leaf of the index's position (`sp_position0`,
`sp_position1`), and the top layer's three windows' arms are the pieces of the top leaf `I / 2^10`.
The paths' rows are `sp_low_path` and `sp_top_path_root`, over the layers' T cells (`spg_tcell`) and
the paths' siblings cut back from `spPathBytes`.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

@[expose] public section

variable {rd : Reader} {ρ : SphName → E}

/-- **A lower layer's path climbs** from its leaf slot to the next layer's signed slot. -/
theorem spg_low (hs : Cmd.SatList rd ρ sphincsRef) {l : ℕ} (hl : l < 2) :
    Id.run (Sphincs.OverPermutation.climb (m := Id) (Sphincs.OverPermutation.treeNode (m := Id) keccakF1600 (spHint ρ).pBytes l
      (Sphincs.position (spIndexOf ρ) l).1) (slotValue (ρ (.leaf l 0)) (ρ (.leaf l 1)))
      (Sphincs.position (spIndexOf ρ) l).2 (Sphincs.OverPermutation.chunks (spPathBytes ρ l) HashSig.valueBytes)) =
      slotValue (ρ (.signed (l + 1) 0)) (ρ (.signed (l + 1) 1)) := by
  obtain ⟨hl', -⟩ := sp_layers_arms (sp_ref_parts hs).2.2.2.1
  obtain ⟨hlt, harm⟩ := hl' l hl
  have hpos : (Sphincs.position (spIndexOf ρ) l).2 = spWinArm ρ l := by
    have a0 := (hl' 0 (by omega)).1
    have a1 := (hl' 1 (by omega)).1
    have hI := spIndexOf_eq ρ
    interval_cases l
    · rw [sp_position0, hI]; simp only; omega
    · rw [sp_position1, hI]; simp only; omega
  have h5 : Sphincs.layerHeights.getD l 0 = 5 := by interval_cases l <;> rfl
  rw [hpos, chunks_spPathBytes, h5]
  exact sp_low_arm (length_pBytes _) (spg_tcell hs (by omega)) harm

/-- **The top layer's path climbs** from its leaf slot to the root the digest input's cells hold. -/
theorem spg_top (hs : Cmd.SatList rd ρ sphincsRef) :
    Id.run (Sphincs.OverPermutation.climb (m := Id) (Sphincs.OverPermutation.treeNode (m := Id) keccakF1600 (spHint ρ).pBytes 2
      (Sphincs.position (spIndexOf ρ) 2).1) (slotValue (ρ (.leaf 2 0)) (ρ (.leaf 2 1)))
      (Sphincs.position (spIndexOf ρ) 2).2 (Sphincs.OverPermutation.chunks (spPathBytes ρ 2) HashSig.valueBytes)) =
      placedBytes (4 : Fin 8) [spDg2.eval ρ, spDg3.eval ρ] := by
  obtain ⟨hl', ht⟩ := sp_layers_arms (sp_ref_parts hs).2.2.2.1
  obtain ⟨hI, -⟩ := sp_hx_pins (sp_ref_parts hs).2.2.2.1
  obtain ⟨a2, h2⟩ := ht 0 (by omega)
  obtain ⟨a3, h3⟩ := ht 1 (by omega)
  obtain ⟨a4, h4⟩ := ht 2 (by omega)
  have p2 := sp_position2 hI
  have a0 := (hl' 0 (by omega)).1
  have a1 := (hl' 1 (by omega)).1
  have hc := spg_tcell hs (l := 2) (by omega)
  rw [p2] at hc
  have h5 : Sphincs.layerHeights.getD 2 0 = 20 := rfl
  rw [p2, chunks_spPathBytes, h5]
  have hleaf : spTopLeaf (spWinArm ρ 2) (spWinArm ρ 3) (spWinArm ρ 4) = spIndexOf ρ / 2 ^ 10 := by
    rw [spIndexOf_eq]
    simp only [spWinArms] at a2 a3 a4
    unfold spTopLeaf
    omega
  have := sp_top_path_root (length_pBytes _) (b0 := spWinArm ρ 2) (b1 := spWinArm ρ 3) (b2 := spWinArm ρ 4)
    (by simpa [spWinArms] using a2) (by simpa [spWinArms] using a3) hc h2 h3 h4 rfl
  rw [hleaf] at this
  exact this

end
end LeanVM.Guest.B1.Sig
