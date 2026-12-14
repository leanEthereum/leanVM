/-
  LeanVM.Guest.B1.Sig.XmssHonestTop

  `verify_lean_xmss`'s reference commands hold at the honest words of a verifying signature.
-/

module

public import LeanVM.Guest.B1.Sig.XmssHonestP
public import LeanVM.Guest.B1.Sig.XmssHonestG2
public import LeanVM.Guest.B1.Sig.XmssHonestKey
public import LeanVM.Guest.B1.Sig.XmssHonestWin

/-!
# `verify_lean_xmss`, complete at the honest words

`xmssRef_honest`: for a signature that verifies, the claim's cells at the pointer `p` and a memory
holding the first `256` words, the commands of `xmssRef` hold of `xHonest rd p pk e m sig`, the
words an honest run gives each name. The pieces are the prologue (`XmssHonestP`), the groups
(`XmssHonestG2`), the key (`XmssHonestKey`) and the windows (`XmssHonestWin`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Node LeanVM.Guest.Prover

@[expose] public section

/-- **`verify_lean_xmss`'s commands hold at the honest words** of a verifying signature. -/
theorem xmssRef_honest {rd : Reader} {p : E} {pk : LeanXmss.PublicKey} {e : LeanXmss.LeafIndex}
    {m : HashSig.Message} {sig : LeanXmss.Signature}
    (hm : ∀ i < 256, (rd (addressOfIndex i)).isSome = true)
    (hc : ∀ i < 5, LoadHolds rd p i ((cellsOfBytes (LeanXmssClaim.bytes (pk, m))).getD i 0))
    (hv : LeanXmss.verifyWithKeccak pk e m sig = true) :
    Cmd.SatList rd (xHonest rd p pk e m sig) xmssRef := by
  simp only [xmssRef, Cmd.satList_append, and_assoc]
  exact ⟨xInK_holds, xRanges_holds, xClaim_holds hc, ⟨xDigCmd_holds, trivial⟩,
    xGroupRanges_holds hm, xGroups_holds hv, xKey_holds, xWindows_holds hm hv⟩

end
end LeanVM.Guest.B1.Sig
