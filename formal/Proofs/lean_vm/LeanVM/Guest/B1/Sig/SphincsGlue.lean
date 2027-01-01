/-
  LeanVM.Guest.B1.Sig.SphincsGlue

  The pieces of `verify_lean_sphincs`'s check as the steps of leanSPHINCS's verification (`SpParts`).
-/

module

public import LeanVM.Guest.B1.Sig.SphincsVerify
public import LeanVM.Guest.B1.Sig.SphincsMdBits
public import LeanVM.Guest.B1.Sig.SphincsFors
public import LeanVM.Guest.B1.Sig.SpLayerMeaning
import LeanVM.Core.Lemmas
import Mathlib.Tactic.IntervalCases

/-!
# The parts of the check

`SpParts` is what the check's commands conclude, over the valuation `ρ` of its names and the valuations `ρl l` of its
three `sp_layer` calls, for the key `P ‖ root` the claim holds and the index and FORS leaves that its digest spells:
each field is the premise of one step of `Sphincs.OverPermutation.verifyBytes` (`SpVerifyParts.verifyBytes_of`), which
`SphincsEnd.sp_verify` assembles.

`sp_parts` proves it on a memory image's reader and `main`'s window table. The hashes' words `0` and `1` are those of
each layer's position in the index that the windows spell (`spg_key_words`, `spg_tree_words`); with them `sl_sound`
gives each call's WOTS+C signature (`SpLayerAt`, `spg_wots`), `sp_low_arm` and `sp_top_path` the paths, and
`sp_fors_sound` the FORS key.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref
open LeanVM.Core.Value.Keccak (cellBytes wordValue)

@[expose] public section

section Parts

open Sphincs Sphincs.OverPermutation
open HashSig (valueBytes)

/-- **The pieces of the check's verification**, for `P`, the key's root `root`, and the index and
FORS leaf indices the digest spells. -/
structure SpParts (ρ : SphName → E) (ρl : ℕ → LName → E) (P root : List UInt8) (index : ℕ)
    (indices : List ℕ) : Prop where
  /-- The digest cells `d[0]`, `d[1]` spell the index and the FORS leaves. -/
  md : spMdOf (cellBytes (ρ (.d 0)) ++ cellBytes (ρ (.d 1))) = (index, indices)
  /-- The FORS signature reaches the value the bottom layer signs. -/
  fors : Id.run (forsPublicKeyFromSignature (m := Id) LeanVM.Semantics.keccakF1600 P (position index 0).1
    (position index 0).2 indices (spForsBytes ρ)) = wordValue (ρ (.signed 0))
  /-- Layer `l`'s WOTS+C signature reaches its leaf from its signed value. -/
  wots : ∀ l < 3, Id.run (wotsPublicKeyFromSignature (m := Id) LeanVM.Semantics.keccakF1600 P l
    (position index l).1 (position index l).2 (wordValue (ρ (.signed l)))
    (spCounterBytes (ρ (.ctr l)) ++ spChainBytes (ρl l))) = some (wordValue (ρ (.leaf l)))
  /-- A lower layer's path climbs from its leaf to the value the next layer signs. -/
  low : ∀ l < 2, Id.run (climb (m := Id) (treeNode (m := Id) LeanVM.Semantics.keccakF1600 P l
    (position index l).1) (wordValue (ρ (.leaf l))) (position index l).2
    (chunks (spPathBytes ρ l) valueBytes)) = wordValue (ρ (.signed (l + 1)))
  /-- The top layer's path climbs from its leaf to the root. -/
  top : Id.run (climb (m := Id) (treeNode (m := Id) LeanVM.Semantics.keccakF1600 P 2
    (position index 2).1) (wordValue (ρ (.leaf 2))) (position index 2).2
    (chunks (spPathBytes ρ 2) valueBytes)) = root

end Parts

variable {rd : Reader} {ρ : SphName → E}

/-! ## The hashes' words -/

/-- **A layer's key's words** `0` and `1`, at the layer's position in the index the windows spell. -/
theorem spg_key_words (hs : Cmd.SatList rd ρ sphincsRef) {l : ℕ} (hl : l < 3) :
    HashWords (spC0.eval ρ) ((spTk l).eval ρ) (spHint ρ).pBytes l (Sphincs.position (spIndexOf ρ) l).1
      (Sphincs.position (spIndexOf ρ) l).2 :=
  have hx := sp_hx_idx (sp_ref_parts hs).2.2.2.1
  layer_key_words (sp_hint hs).2.1 (sp_hint hs).1 hx.1 hx.2 hl

/-- **A layer's path's words** `0` and `1`, its key pair zero. -/
theorem spg_tree_words (hs : Cmd.SatList rd ρ sphincsRef) {l : ℕ} (hl : l < 3) :
    HashWords (spC0.eval ρ) ((spTb l).eval ρ) (spHint ρ).pBytes l (Sphincs.position (spIndexOf ρ) l).1 0 :=
  have hx := sp_hx_idx (sp_ref_parts hs).2.2.2.1
  layer_tree_words (sp_hint hs).2.1 (sp_hint hs).1 hx.1 hx.2 hl

/-! ## The pieces -/

/-- **The FORS signature reaches the bottom layer's signed value** at the index and leaf indices the
windows spell. -/
theorem spg_fors (hs : Cmd.SatList rd ρ sphincsRef) :
    Id.run (Sphincs.OverPermutation.forsPublicKeyFromSignature (m := Id) LeanVM.Semantics.keccakF1600 (spHint ρ).pBytes
      (Sphincs.position (spIndexOf ρ) 0).1 (Sphincs.position (spIndexOf ρ) 0).2 (spIndicesOf ρ)
      (spForsBytes ρ)) = wordValue (ρ (.signed 0)) :=
  (sp_fors_sound ((Cmd.satList_unroll _ _ _).mpr fun ch _ hch => (sp_ref_parts hs).2.1 ch hch)
    (sp_ref_parts hs).2.2.1 (spg_key_words hs (l := 0) (by omega))).symm

/-- **Layer `l`'s call** at the valuation `ρ'` of `sp_layer`'s names: its parameters are the call's
arguments, its body holds, it returns the layer's leaf. -/
def SpLayerAt (rd : Reader) (ρ : SphName → E) (l : ℕ) (ρ' : LName → E) : Prop :=
  spLayerRef.params.map ρ' = (spLayerArgs l).map (Tm.eval ρ) ∧ Cmd.SatList rd ρ' spLayerRef.body ∧
    spLayerRef.rets.map (Tm.eval ρ') = [ρ (.leaf l)]

/-- **A layer's call's WOTS+C signature reaches its leaf**, from its signed value. -/
theorem spg_wots (hs : Cmd.SatList rd ρ sphincsRef) {l : ℕ} (hl : l < 3) {ρ' : LName → E}
    (hc : SpLayerAt rd ρ l ρ') :
    Id.run (Sphincs.OverPermutation.wotsPublicKeyFromSignature (m := Id) LeanVM.Semantics.keccakF1600 (spHint ρ).pBytes l
      (Sphincs.position (spIndexOf ρ) l).1 (Sphincs.position (spIndexOf ρ) l).2
      (wordValue (ρ (.signed l))) (spCounterBytes (ρ (.ctr l)) ++ spChainBytes ρ')) =
      some (wordValue (ρ (.leaf l))) := by
  obtain ⟨hpar, hbody, hret⟩ := hc
  simp only [spLayerRef, spLayerParams, spLayerArgs, List.map_cons, List.map_nil, List.cons.injEq,
    and_true, Tm.eval, lv, sv] at hpar hret
  obtain ⟨hc0, ht, hm, hctr⟩ := hpar
  have h := sl_sound hbody (by rw [hctr]; exact (sp_range_words hs).2.2.2 l hl)
    (by rw [hc0, ht]; exact spg_key_words hs hl)
  rwa [hm, hctr, hret] at h

/-- **A lower layer's path climbs** from its leaf to the value the next layer signs. -/
theorem spg_low (hs : Cmd.SatList rd ρ sphincsRef) {l : ℕ} (hl : l < 2) :
    Id.run (Sphincs.OverPermutation.climb (m := Id) (Sphincs.OverPermutation.treeNode (m := Id) keccakF1600 (spHint ρ).pBytes l
      (Sphincs.position (spIndexOf ρ) l).1) (wordValue (ρ (.leaf l)))
      (Sphincs.position (spIndexOf ρ) l).2 (Sphincs.OverPermutation.chunks (spPathBytes ρ l) HashSig.valueBytes)) =
      wordValue (ρ (.signed (l + 1))) := by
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
  exact sp_low_arm (spg_tree_words hs (by omega)) harm

/-- **The top layer's path climbs** from its leaf to the root the hint spells. -/
theorem spg_top (hs : Cmd.SatList rd ρ sphincsRef) :
    Id.run (Sphincs.OverPermutation.climb (m := Id) (Sphincs.OverPermutation.treeNode (m := Id) keccakF1600 (spHint ρ).pBytes 2
      (Sphincs.position (spIndexOf ρ) 2).1) (wordValue (ρ (.leaf 2)))
      (Sphincs.position (spIndexOf ρ) 2).2 (Sphincs.OverPermutation.chunks (spPathBytes ρ 2) HashSig.valueBytes)) =
      (spHint ρ).rootBytes := by
  have hL := (sp_ref_parts hs).2.2.2.1
  obtain ⟨hI, -⟩ := sp_hx_idx hL
  have hc := spg_tree_words hs (l := 2) (by omega)
  rw [sp_position2 hI] at hc ⊢
  rw [chunks_spPathBytes, show Sphincs.layerHeights.getD 2 0 = 20 from rfl]
  have := sp_top_path (top := spIndexOf ρ / 2 ^ 10) (by omega) hc fun w hw => by
    rw [sp_topArm hL hw]
    exact ((sp_layers_arms hL).2 w hw).2
  rw [spRoot_eq hs, wordValue_valueWord (length_rootBytes _)] at this
  exact this

/-! ## Together -/

/-- **What the pieces of the check's proof conclude**, for the valuations the check meets: whenever
the check's commands hold on a memory image's reader and `main`'s window table, and its three
`sp_layer` calls are valuations of `spLayerRef`, `SpParts` holds for the index and FORS leaf indices
the windows spell, the key's root being the hint's. -/
theorem sp_parts {rd : Reader} {ρ : SphName → E} {ρl : ℕ → LName → E} (hs : Cmd.SatList rd ρ sphincsRef)
    (hr : ImageReader rd) (hb : ByteBits rd (ρ .bb)) (hl : ∀ l < 3, SpLayerAt rd ρ l (ρl l)) :
    SpParts ρ ρl (spHint ρ).pBytes (spHint ρ).rootBytes
      (spIndexOf ρ) (spIndicesOf ρ) :=
  ⟨sp_md_cells hs hr hb, spg_fors hs, fun l hl' => spg_wots hs hl' (hl l hl'),
    fun _ hl' => spg_low hs hl', spg_top hs⟩

end
end LeanVM.Guest.B1.Sig
