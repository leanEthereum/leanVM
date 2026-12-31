/-
  LeanVM.Guest.B1.Sig.SphincsGlueFors

  The FORS part of `verify_lean_sphincs`'s parts: the hashes' words give the premise of
  `sp_fors_sound`.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsGlueCells
public import LeanVM.Guest.B1.Sig.SphincsFors
public import LeanVM.Guest.B1.Sig.SharedSpe

/-!
# FORS, in the check's parts

`sp_fors_sound_ref` reads the trees' and the key's commands with the hashes' words holding `P ‖ ADRS` of
the bottom position (`spg_key_cells`); the leaf indices its arms spell are the windows' (`spIndicesOf`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref
open LeanVM.Core.Value.Keccak

@[expose] public section

variable {rd : Reader} {ρ : SphName → E}

/-- **The FORS signature reaches the bottom layer's signed value** at the index and leaf indices the
windows spell. -/
theorem spg_fors (hs : Cmd.SatList rd ρ sphincsRef) :
    Id.run (Sphincs.OverPermutation.forsPublicKeyFromSignature (m := Id) LeanVM.Semantics.keccakF1600 (spHint ρ).pBytes
      (Sphincs.position (spIndexOf ρ) 0).1 (Sphincs.position (spIndexOf ρ) 0).2 (spIndicesOf ρ)
      (spForsBytes ρ)) = wordValue (ρ (.signed 0)) :=
  (sp_fors_sound_ref hs (spg_key_cells hs (l := 0) (by omega))).symm

end
end LeanVM.Guest.B1.Sig
