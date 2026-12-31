/-
  LeanVM.Guest.B1.Sig.SphincsGlueCells

  The hashes' words `0` and `1` in `verify_lean_sphincs` as bytes of `P ‖ ADRS`, from the hint and the
  index's pins.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsMdBits
public import LeanVM.Guest.B1.Sig.SphincsDigest
public import LeanVM.Guest.B1.Sig.SharedSpp
import LeanVM.Core.Value.Tower
import Mathlib.Tactic.IntervalCases

/-!
# The hashes' words

The hint's words `h[0..5]` are `P` (`spHint`), and the hashes' word `0` (`spC0`) is `P`'s first sixteen
bytes. Layer `l`'s word `1` is `h[4]` plus the layer, the tree and, but for a path's rows, the key pair
(`tc0_eval`, `tk0_eval` and the like, at the index's pieces `sp_hx_idx`), at the layer's position
`Sphincs.position` of the index the windows spell (`spIndexOf`). So both are the words `SpCells` asks: of
a layer's key, and for the bottom one of FORS (`spg_key_cells`), and of a layer's path
(`spg_tree_cells`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref
open LeanVM.Core.Value LeanVM.Core.Value.Keccak

@[expose] public section

variable {rd : Reader} {ρ : SphName → E}

/-! ## The hashes' words -/

/-- **The hashes' words** `0` and `1` spell `P ‖ ADRS`, its type byte zero, when word `1` is the number of
`h[4]`, the layer, the tree and the key pair. -/
theorem spg_cells (hs : Cmd.SatList rd ρ sphincsRef) {t : E} {l tree leaf : ℕ} (hl : l < 3) (ht : tree < 2 ^ 32)
    (e : t = eOfNat192 (addrWord1 ((spHint ρ).p 4) l tree 0 leaf)) :
    SpCells (spC0.eval ρ) t (spHint ρ).pBytes l tree leaf := by
  obtain ⟨ho, hw, -⟩ := sp_hint hs
  have hP := length_pBytes (spHint ρ)
  obtain ⟨h0, hb⟩ := word0_bytes hP
  have h4 : leNat (spHint ρ).pBytes / 2 ^ 128 = (spHint ρ).p 4 := by
    have := (leNat_take_eq (spHint ρ).pBytes (k := 16) (by omega)).2
    rw [pBytes_drop, leNat_leBytes, show (256 : ℕ) ^ 4 = 2 ^ 32 by norm_num, Nat.mod_eq_of_lt (ho.p 4 (by decide)),
      show (256 : ℕ) ^ 16 = 2 ^ 128 by norm_num] at this
    exact this.symm
  exact ⟨hP, by omega, ht, WordHolds.ext (hw.gc0_holds ho) h0 ((hw.gc0_bytes ho).trans hb.symm), by rw [e, h4]⟩

/-- The hint's word `h[4]`: `P`'s last four bytes. -/
theorem spg_h4 (hs : Cmd.SatList rd ρ sphincsRef) :
    ρ (.h 4) = eOfNat192 ((spHint ρ).p 4) ∧ (spHint ρ).p 4 < 2 ^ 32 := by
  obtain ⟨ho, hw, -⟩ := sp_hint hs
  have hp := ho.p 4 (by decide)
  exact ⟨(hw.p 4 (by decide)).trans (word_eq0 (by omega)), hp⟩

/-- The bottom layer's tree, from the top leaf and the middle layer's. -/
private theorem tree0_eq (I : ℕ) : I / 2 ^ 5 = 32 * (I / 2 ^ 10) + I / 2 ^ 5 % 2 ^ 5 := by omega

/-- **A layer's key's words** `0` and `1`, at the layer's position in the index the windows spell. -/
theorem spg_key_cells (hs : Cmd.SatList rd ρ sphincsRef) {l : ℕ} (hl : l < 3) :
    SpCells (spC0.eval ρ) ((spTk l).eval ρ) (spHint ρ).pBytes l (Sphincs.position (spIndexOf ρ) l).1
      (Sphincs.position (spIndexOf ρ) l).2 := by
  obtain ⟨hI, hx⟩ := sp_hx_idx (sp_ref_parts hs).2.2.2.1
  obtain ⟨h4, hp⟩ := spg_h4 hs
  interval_cases l
  · rw [sp_position0]
    refine spg_cells hs hl (by show _ / _ < _; omega) ((tk0_eval h4 hp hx (by omega) (by omega) (by omega)).trans ?_)
    rw [← tree0_eq]
  · rw [sp_position1]
    exact spg_cells hs hl (by show _ / _ < _; omega) (tk1_eval h4 hp hx (by omega) (by omega))
  · rw [sp_position2 hI]
    exact spg_cells hs hl (by norm_num) (tk2_eval h4 hp hx (by omega))

/-- **A layer's path's words** `0` and `1`, its key pair zero. -/
theorem spg_tree_cells (hs : Cmd.SatList rd ρ sphincsRef) {l : ℕ} (hl : l < 3) :
    SpCells (spC0.eval ρ) ((spTb l).eval ρ) (spHint ρ).pBytes l (Sphincs.position (spIndexOf ρ) l).1 0 := by
  obtain ⟨hI, hx⟩ := sp_hx_idx (sp_ref_parts hs).2.2.2.1
  obtain ⟨h4, hp⟩ := spg_h4 hs
  interval_cases l
  · rw [sp_position0]
    refine spg_cells hs hl (by show _ / _ < _; omega) ((tc0_eval h4 hp hx (by omega) (by omega)).trans ?_)
    rw [← tree0_eq]
  · rw [sp_position1]
    exact spg_cells hs hl (by show _ / _ < _; omega) (tc1_eval h4 hp hx (by omega))
  · rw [sp_position2 hI]
    exact spg_cells hs hl (by norm_num) (tb2_eval h4 hp)

end
end LeanVM.Guest.B1.Sig
