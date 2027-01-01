/-
  LeanVM.Guest.B1.Sig.SphincsHonestEnd

  `verify_lean_sphincs` is complete for a verifying signature.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsHonestComplete
public import LeanVM.Guest.B1.Sig.SphincsHonestCall
public import LeanVM.Guest.B1.Sig.SphincsHonestPops

/-!
# `verify_lean_sphincs` is complete

`verify_lean_sphincs_complete_end`: for a key, a message and a signature that verify, on a memory
holding its first `256` words and the window table, with the claim's cells at the pointer, the
statements of `verify_lean_sphincs` hold of the honest words, popping the signature's hints, wherever
the call relation reads `sp_layer` as `spLayerR`. The layers' calls hold by `spLayerCall_sat` and
the names' runs spell the hints by `honestPops`: what is left are the memory's and the pointer's
facts a caller has.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref
open LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Core.Value LeanVM.Protocol.Verifier
open Sphincs.OverPermutation (verifyWithKeccak)
open HashSig (Message)

@[expose] public section

/-- **`verify_lean_sphincs` is complete for a verifying signature.** -/
theorem verify_lean_sphincs_complete_end {pk : Sphincs.PublicKey} {m : Message}
    {σ : Sphincs.Signature} {rd : Reader} {bb p : E} {C : CallRel} {σ' : Val}
    (hC : ∀ args rets, C fn_idx% «sp_layer» args rets ↔ spLayerR rd args rets)
    (hm : ∀ i < 256, (rd (addressOfIndex i)).isSome)
    (hbbL : ∀ v < 256, LoadHolds rd bb v (word v 0))
    (hc : ClaimCellsAt rd p (Prover.cellsOfBytes (Node.LeanSphincsClaim.bytes (pk, m))))
    (hv : verifyWithKeccak pk m σ = true)
    (hsg : p = σ' sphSigner) (hbb : bb = σ' sphBb) :
    Completes C rd sphLo sphHi sphSeg σ' fun σ'' =>
      σ'' = sphPatch σ' (sphHonest pk m σ rd bb p) ∧ ∀ σ''', AgreeBelow sphHi σ'' σ''' →
        SplicePops rd σ''' sphSeg [spLayerPops pk m σ 0, spLayerPops pk m σ 1, spLayerPops pk m σ 2]
          (sphSegPops pk m σ) :=
  verify_lean_sphincs_complete_honest hC hm hbbL hc hv (fun _ hl => spLayerCall_sat hm hv hl) hsg hbb
    (honestPops hv)

end
end LeanVM.Guest.B1.Sig
