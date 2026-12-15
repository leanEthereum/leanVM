/-
  LeanVM.Guest.B1.Sig.SphincsGlueFors

  The FORS part of `verify_lean_sphincs`'s parts: the cells' bytes and the edges' facts give the
  premises of `sp_fors_sound`.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsGlueCells
public import LeanVM.Guest.B1.Sig.SphincsGlueRange
public import LeanVM.Guest.B1.Sig.SharedSpe

/-!
# FORS, in the check's parts

`sp_fors_sound_ref` reads the trees' and the key's commands with the cells holding `P ‖ ADRS` of
the bottom position (`spg_forsAddr`) and the stream's last cell's edges (`spg_edges`); the leaf
indices its arms spell are the windows' (`spIndicesOf`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

@[expose] public section

variable {rd : Reader} {ρ : SphName → E}

/-- **The FORS signature reaches the bottom layer's signed slot** at the index and leaf indices the
windows spell. -/
theorem spg_fors (hs : Cmd.SatList rd ρ sphincsRef) :
    Id.run (Sphincs.OverPermutation.forsPublicKeyFromSignature (m := Id) LeanVM.Semantics.keccakF1600 (spHint ρ).pBytes
      (Sphincs.position (spIndexOf ρ) 0).1 (Sphincs.position (spIndexOf ρ) 0).2 (spIndicesOf ρ)
      (spForsBytes ρ)) = slotValue (ρ (.signed 0 0)) (ρ (.signed 0 1)) :=
  (sp_fors_sound_ref hs (spg_forsAddr hs) (spg_edges hs).1).symm

end
end LeanVM.Guest.B1.Sig
