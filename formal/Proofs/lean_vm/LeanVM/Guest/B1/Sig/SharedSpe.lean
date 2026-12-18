/-
  LeanVM.Guest.B1.Sig.SharedSpe

  What `verify_lean_sphincs`'s parts establish about the signature it reads: the statements of the
  index, FORS, layer and path pieces, as the conditions `Sphincs.OverPermutation.verifyBytes` is assembled from.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsVerify
public import LeanVM.Guest.B1.Sig.SpDigestBits

/-!
# The parts of the check

`SpParts` is what the pieces of the proof of `verify_lean_sphincs` conclude, over the valuation
`ρ` of its names and the valuations `ρl l` of its three `sp_layer` calls, for the key `P ‖ root` the
claim holds and the index and FORS leaves `(index, indices)` its digest spells:

* the digest cells spell `(index, indices)` (`md`, the windows and the FORS dispatches);
* the FORS signature (`spForsBytes`) reaches the bottom layer's signed slot (`fors`);
* layer `l`'s WOTS+C signature, its counter and chains, reaches its leaf slot from its signed slot
  (`wots`, the layer's call);
* the lower layers' paths climb from a leaf slot to the next layer's signed slot (`low`) and the top
  layer's to the root (`top`).

Each is the premise of one step of `Sphincs.OverPermutation.verifyBytes` (`SpVerifyParts.verifyBytes_of`), so
`SphincsEnd.sp_verify` assembles them.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics Sphincs Sphincs.OverPermutation
open LeanVM.Core.Value.Keccak (cellBytes)
open HashSig (valueBytes)

@[expose] public section

/-- **The pieces of the check's verification**, for `P`, the key's root `root`, and the index and
FORS leaf indices the digest spells. -/
structure SpParts (ρ : SphName → E) (ρl : ℕ → LName → E) (P root : List UInt8) (index : ℕ)
    (indices : List ℕ) : Prop where
  /-- The digest cells `d[0]`, `d[1]` spell the index and the FORS leaves. -/
  md : spMdOf (cellBytes (ρ (.d 0)) ++ cellBytes (ρ (.d 1))) = (index, indices)
  /-- The FORS signature reaches the bottom layer's signed slot. -/
  fors : Id.run (forsPublicKeyFromSignature (m := Id) LeanVM.Semantics.keccakF1600 P (position index 0).1
    (position index 0).2 indices (spForsBytes ρ)) = slotValue (ρ (.signed 0 0)) (ρ (.signed 0 1))
  /-- Layer `l`'s WOTS+C signature reaches its leaf slot from its signed slot. -/
  wots : ∀ l < 3, Id.run (wotsPublicKeyFromSignature (m := Id) LeanVM.Semantics.keccakF1600 P l
    (position index l).1 (position index l).2 (slotValue (ρ (.signed l 0)) (ρ (.signed l 1)))
    (spCounterBytes (ρl l) ++ spChainBytes (ρl l))) = some (slotValue (ρ (.leaf l 0)) (ρ (.leaf l 1)))
  /-- A lower layer's path climbs from its leaf slot to the next layer's signed slot. -/
  low : ∀ l < 2, Id.run (climb (m := Id) (treeNode (m := Id) LeanVM.Semantics.keccakF1600 P l
    (position index l).1) (slotValue (ρ (.leaf l 0)) (ρ (.leaf l 1))) (position index l).2
    (chunks (spPathBytes ρ l) valueBytes)) = slotValue (ρ (.signed (l + 1) 0)) (ρ (.signed (l + 1) 1))
  /-- The top layer's path climbs from its leaf slot to the root. -/
  top : Id.run (climb (m := Id) (treeNode (m := Id) LeanVM.Semantics.keccakF1600 P 2
    (position index 2).1) (slotValue (ρ (.leaf 2 0)) (ρ (.leaf 2 1))) (position index 2).2
    (chunks (spPathBytes ρ 2) valueBytes)) = root

end
end LeanVM.Guest.B1.Sig
