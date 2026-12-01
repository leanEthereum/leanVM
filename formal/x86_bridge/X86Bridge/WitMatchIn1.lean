module

public import X86Bridge.WitDecLens
public import X86Bridge.WitChildOf
public import X86Bridge.WitMatchOf
public import X86Bridge.DigestSdH

/-!
# `Match`'s regions and lengths from `aggregate`

The x86 node's input (`nodeIn`) holds `formal/`'s input's keys: a signer's claim is `claimBytes` of the decoded claim
(32-byte keys and messages, `DecLens`). With `aggregate`'s facts (`AggFacts`), the children's statements' claims are the
input's (`childOf_ok`), so the region fields of `Match` follow from `region_of`.
-/

@[expose] public section

namespace X86Bridge.Wit

open X86 LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.FvEntry LeanVM.Node
open LeanVM.Protocol.Verifier LeanVM.Guest.Prover
open X86.Pilot.NodeAggModel (Fns In Region Defer ChildV cells h2s)
open X86.Pilot.FvPModel (nodeIn childV signerClaim claimOf)

section
variable {c : X86.Pilot.FvPModel.CompiledV} {i : X86.Pilot.FvPModel.InputW}

theorem nodeIn_xmss (hl : ∀ s ∈ i.xmss, Decode.SigLens 2404 s) :
    (nodeIn (X86.Pilot.FvPModel.progOf c) i).xmss =
      (rawOf (EndDecode.inputOf i).toInput.xmss).map xmssKey := by
  simp only [nodeIn, EndDecode.inputOf, Decode.InputW.toInput, rawOf, List.map_map]
  refine List.map_congr_left fun s hs => ?_
  obtain ⟨h1, h2, -⟩ := hl s hs
  simp only [Function.comp_apply, signerClaim, xmssKey, Decode.toXmss]
  exact (X86Bridge.Digest.claimBytes_xmss h1 h2).symm

theorem nodeIn_sphincs (hl : ∀ s ∈ i.sphincs, Decode.SigLens 7740 s) :
    (nodeIn (X86.Pilot.FvPModel.progOf c) i).sphincs =
      (rawOf (EndDecode.inputOf i).toInput.sphincs).map sphincsKey := by
  simp only [nodeIn, EndDecode.inputOf, Decode.InputW.toInput, rawOf, List.map_map]
  refine List.map_congr_left fun s hs => ?_
  obtain ⟨h1, h2, -⟩ := hl s hs
  simp only [Function.comp_apply, signerClaim, sphincsKey, Decode.toSphincs]
  exact (X86Bridge.Digest.claimBytes_sphincs h1 h2).symm

theorem nodeIn_childX (hl : ∀ ch ∈ i.children, ∀ p ∈ ch.1.xmss, Decode.ClLens p) :
    (nodeIn (X86.Pilot.FvPModel.progOf c) i).children.map (·.xmss) =
      ((EndDecode.inputOf i).toInput.children.map (·.1.leanXmss)).map (List.map xmssKey) := by
  simp only [nodeIn, EndDecode.inputOf, Decode.InputW.toInput, List.map_map]
  refine List.map_congr_left fun ch hch => ?_
  simp only [Function.comp_apply, childV, Decode.toChild, Decode.ClaimsW.toClaims, EndDecode.childOf,
    EndDecode.claimsOf, List.map_map]
  refine List.map_congr_left fun p hp => ?_
  obtain ⟨h1, h2⟩ := hl ch hch p hp
  simp only [Function.comp_apply, claimOf, xmssKey, Decode.claimOf]
  exact (X86Bridge.Digest.claimBytes_xmss h1 h2).symm

theorem nodeIn_childS (hl : ∀ ch ∈ i.children, ∀ p ∈ ch.1.sphincs, Decode.ClLens p) :
    (nodeIn (X86.Pilot.FvPModel.progOf c) i).children.map (·.sphincs) =
      ((EndDecode.inputOf i).toInput.children.map (·.1.leanSphincs)).map (List.map sphincsKey) := by
  simp only [nodeIn, EndDecode.inputOf, Decode.InputW.toInput, List.map_map]
  refine List.map_congr_left fun ch hch => ?_
  simp only [Function.comp_apply, childV, Decode.toChild, Decode.ClaimsW.toClaims, EndDecode.childOf,
    EndDecode.claimsOf, List.map_map]
  refine List.map_congr_left fun p hp => ?_
  obtain ⟨h1, h2⟩ := hl ch hch p hp
  simp only [Function.comp_apply, claimOf, sphincsKey, Decode.claimOf]
  exact (X86Bridge.Digest.claimBytes_sphincs h1 h2).symm

end

end X86Bridge.Wit

end
