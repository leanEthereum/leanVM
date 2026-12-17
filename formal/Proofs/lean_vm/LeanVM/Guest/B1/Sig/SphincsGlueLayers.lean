/-
  LeanVM.Guest.B1.Sig.SphincsGlueLayers

  The layers' part of `verify_lean_sphincs`'s parts: each `sp_layer` call's frame gives the
  premises of `sl_sound`.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsGlueCells
public import LeanVM.Guest.B1.Sig.SphincsGlueRange
public import LeanVM.Guest.B1.Sig.SharedSpe
public import LeanVM.Guest.B1.Sig.SpLayerMeaning
import LeanVM.Guest.CoreLemmas
import Mathlib.Tactic.IntervalCases

/-!
# A layer's call, in the check's parts

A call of `sp_layer` at layer `l` has valuation `ρ'` with `sp_layer`'s parameters the call's
arguments (`spLayerArgs l`): the hashes' cell `0`, the layer's T cell and key pair's cell, the
signed slot, the window table, and the edges `edges[2 l + 2]`, `edges[2 l + 3]`. Its cells are
`P ‖ ADRS` of the layer's position (`spg_layerCells`), its counter's bytes are read through the
window table (`SlBytes`, from the commands' `range`s and `load`s), the edges are words of `K` with
`last_w` below `2^16` (`spg_edges`), so `sl_sound` gives the layer's WOTS+C signature.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value.Keccak

@[expose] public section

variable {rd : Reader} {ρ : SphName → E}

/-- **Layer `l`'s call** at the valuation `ρ'` of `sp_layer`'s names: its parameters are the call's
arguments, its body holds, it returns the layer's leaf slot. -/
def SpLayerAt (rd : Reader) (ρ : SphName → E) (l : ℕ) (ρ' : LName → E) : Prop :=
  spLayerRef.params.map ρ' = (spLayerArgs l).map (Tm.eval ρ) ∧ Cmd.SatList rd ρ' spLayerRef.body ∧
    spLayerRef.rets.map (Tm.eval ρ') = [ρ (.leaf l 0), ρ (.leaf l 1)]

/-- **A call's counter bytes are read through the window table.** -/
theorem spg_slBytes {rd : Reader} {ρ' : LName → E} (hr : ImageReader rd) (hb : ByteBits rd (ρ' .bb))
    (h : Cmd.SatList rd ρ' spLayerRef.body) : SlBytes ρ' := by
  simp only [spLayerRef, Cmd.satList_append, Cmd.satList_unroll, Cmd.satList_cons, Cmd.satList_nil,
    and_true] at h
  obtain ⟨⟨⟨⟨⟨hc, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  intro j hj
  have := hc j (Nat.zero_le _) hj
  simp only [slByte, Cmd.satList_cons, Cmd.satList_nil, and_true] at this
  exact sp_byte_n (n := 256) (bb := lv .bb) hr hb (by omega) le_rfl spBound256_eq this.1 this.2

/-- **A layer's call's WOTS+C signature reaches its leaf slot**, from its signed slot. -/
theorem spg_wots1 (hs : Cmd.SatList rd ρ sphincsRef) (hr : ImageReader rd) (hbb : ByteBits rd (ρ .bb))
    {l : ℕ} (hl : l < 3) {ρ' : LName → E} (hc : SpLayerAt rd ρ l ρ') :
    Id.run (Sphincs.OverPermutation.wotsPublicKeyFromSignature (m := Id) LeanVM.Semantics.keccakF1600 (spHint ρ).pBytes l
      (Sphincs.position (spIndexOf ρ) l).1 (Sphincs.position (spIndexOf ρ) l).2
      (slotValue (ρ (.signed l 0)) (ρ (.signed l 1))) (spCounterBytes ρ' ++ spChainBytes ρ')) =
      some (slotValue (ρ (.leaf l 0)) (ρ (.leaf l 1))) := by
  obtain ⟨hpar, hbody, hret⟩ := hc
  simp only [spLayerRef, spLayerParams, spLayerArgs, List.map_cons, List.map_nil, List.cons.injEq,
    and_true, Tm.eval, lv, sv] at hpar
  obtain ⟨hc0, ht, hkp, hm0, hm1, hbb', hlo, hlw⟩ := hpar
  simp only [spLayerRef, List.map_cons, List.map_nil, List.cons.injEq, and_true, Tm.eval, lv] at hret
  obtain ⟨hl0, hl1⟩ := hret
  obtain ⟨-, hK, h16⟩ := spg_edges hs
  have hB := spg_slBytes hr (by rw [hbb']; exact hbb) hbody
  have h := sl_sound hB hbody (spg_layerCells hs hl hc0 ht hkp)
    (by rw [hlo]; exact hK _ (by omega) (by omega)) (by rw [hlw]; exact hK _ (by omega) (by omega))
    (by
      rw [hlw]
      interval_cases l
      · exact h16.1
      · exact h16.2.1
      · exact h16.2.2)
  rw [hm0, hm1, hl0, hl1] at h
  exact h

end
end LeanVM.Guest.B1.Sig
