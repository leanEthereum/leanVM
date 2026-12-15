/-
  LeanVM.Guest.B1.Sig.SphincsGlue

  The pieces of `verify_lean_sphincs`'s check, assembled: `SpParts`.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsGlueFors
public import LeanVM.Guest.B1.Sig.SphincsGlueLayers
public import LeanVM.Guest.B1.Sig.SphincsGluePaths

/-!
# What the pieces conclude, assembled

For the check's commands (`Cmd.SatList rd ρ sphincsRef`) on a memory image's reader and `main`'s
window table, whose three `sp_layer` calls hold (`SpLayerAt`): the digest cells spell the index and
FORS leaves the windows give (`sp_md_cells`), and the FORS signature (`spg_fors`), each layer's
WOTS+C signature (`spg_wots1`) and each path (`spg_low`, `spg_top`) are the steps of the
verification (`SpParts`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

@[expose] public section

/-- **What the pieces of the check's proof conclude**, for the valuations the check meets: whenever
the check's commands hold on a memory image's reader and `main`'s window table, and its three
`sp_layer` calls are valuations of `spLayerRef`, `SpParts` holds for the index and FORS leaf indices
the windows spell, the key's root being the digest input's cells `2` and `3` at byte `8`
(`sp_root_cells`). -/
theorem sp_parts {rd : Reader} {ρ : SphName → E} {ρl : ℕ → LName → E} (hs : Cmd.SatList rd ρ sphincsRef)
    (hr : ImageReader rd) (hb : ByteBits rd (ρ .bb)) (hl : ∀ l < 3, SpLayerAt rd ρ l (ρl l)) :
    SpParts ρ ρl (spHint ρ).pBytes (placedBytes (4 : Fin 8) [spDg2.eval ρ, spDg3.eval ρ])
      (spIndexOf ρ) (spIndicesOf ρ) :=
  ⟨sp_md_cells hs hr hb, spg_fors hs, fun l hl' => spg_wots1 hs hr hb hl' (hl l hl'),
    fun _ hl' => spg_low hs hl', spg_top hs⟩

end
end LeanVM.Guest.B1.Sig
