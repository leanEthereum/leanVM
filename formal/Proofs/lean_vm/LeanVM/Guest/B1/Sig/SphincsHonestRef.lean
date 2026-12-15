/-
  LeanVM.Guest.B1.Sig.SphincsHonestRef

  `verify_lean_sphincs`'s commands hold at the honest words of a verifying signature.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsHonestP
public import LeanVM.Guest.B1.Sig.SphincsHonestKeyRows
public import LeanVM.Guest.B1.Sig.SphincsHonestHyper
public import LeanVM.Guest.B1.Sig.SphincsDigestHonest

/-!
# `verify_lean_sphincs`, honestly

`sphincsRef_honest`: on a memory holding its first `256` words and the window table at `bb`, with the
claim's cells at the pointer `p`, a signature that verifies gives `verify_lean_sphincs`'s names
their words (`sphHonest`) at which every command holds. The pieces are the prologue
(`SphincsHonestP`), the FORS trees (`SphincsHonestFors`), the FORS key (`SphincsHonestKeyRows`), the
hypertree (`SphincsHonestHyper`, its layers' calls a hypothesis `hcall`, which `sl_honest` gives)
and the digest's cells (`SphincsDigestHonest`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

@[expose] public section

/-- **The prologue holds at the honest words.** -/
theorem spPrologue_holds {pk : Sphincs.PublicKey} {m : HashSig.Message} {σ : Sphincs.Signature} {rd : Reader}
    {bb p : E} (hm : ∀ i < 256, (rd (addressOfIndex i)).isSome)
    (hc : ClaimCellsAt rd p (Prover.cellsOfBytes (Node.LeanSphincsClaim.bytes (pk, m)))) :
    Cmd.SatList rd (sphHonest pk m σ rd bb p) spPrologue := by
  unfold spPrologue
  simp only [Cmd.satList_append, Cmd.satList_cons, Cmd.satList_nil, and_true]
  exact ⟨⟨⟨⟨⟨⟨spInK_holds, spRangeRows_holds⟩, spJunkRanges_holds hm⟩, spStores_holds hc⟩, spDigCmd_holds⟩,
    spWinRanges_holds hm⟩, spForsRanges_holds hm⟩

/-- **`verify_lean_sphincs`'s commands hold at the honest words** of a verifying signature, given its
layers' calls. -/
theorem sphincsRef_honest {pk : Sphincs.PublicKey} {m : HashSig.Message} {σ : Sphincs.Signature}
    {rd : Reader} {bb p : E} (hm : ∀ i < 256, (rd (addressOfIndex i)).isSome)
    (hbb : ∀ v < 256, LoadHolds rd bb v (word v 0))
    (hc : ClaimCellsAt rd p (Prover.cellsOfBytes (Node.LeanSphincsClaim.bytes (pk, m))))
    (hv : Sphincs.OverPermutation.verifyWithKeccak pk m σ = true)
    (hcall : ∀ l < 3, (spLayerCall l).Sat rd (sphHonest pk m σ rd bb p)) :
    Cmd.SatList rd (sphHonest pk m σ rd bb p) sphincsRef := by
  unfold sphincsRef
  simp only [Cmd.satList_append]
  refine ⟨⟨⟨⟨spPrologue_holds hm hc, ?_⟩, forsKey_sat⟩, spLayers_sat hv hcall⟩, sph_digest hbb⟩
  rw [Cmd.satList_unroll]
  exact fun ch _ hch => forsTree_sat (by have : spTrees = 17 := rfl; omega) rootsPlaced

end
end LeanVM.Guest.B1.Sig
