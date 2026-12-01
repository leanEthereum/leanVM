module

public import X86Bridge.WitMatchIn5

/-!
# The node's input against `formal/`'s children

`ChRel I d table seed chs`: the x86 node's children (`I.children`) are `formal/`'s input's children `d.children`
(claims' bytes, DA roots, points), and `chs` are the children `aggregate` built from them (`childOf`).
`chRel_of` proves it for `I = nodeIn p i`, `d` the input read from `i`.
-/

@[expose] public section

namespace X86Bridge.Wit

open X86 LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.FvEntry LeanVM.Node
open LeanVM.Protocol.Verifier LeanVM.Guest.Prover
open X86.Pilot.NodeAggModel (Fns In Region)
open X86.Pilot.FvPModel (nodeIn childV)
open X86Bridge.BatchAD (vE)

structure ChRel (I : In) (d : Input) (table : Array K) (seed : Digest)
    (chs : List (Child × Array E × Array E)) : Prop where
  fa : List.Forall₂ (fun a b => childOf table.toList table seed a = .ok b) d.children chs
  xmss : I.children.map (·.xmss) = (d.children.map (·.1.leanXmss)).map (List.map xmssKey)
  sph : I.children.map (·.sphincs) = (d.children.map (·.1.leanSphincs)).map (List.map sphincsKey)
  da : d.children.map (·.1.daCommitment) = I.children.map fun c => c.da.map digestOfBytes
  pt : d.children.map (·.2.bytecodePoint) = I.children.map fun c => c.point.map vE

theorem chRel_of {c : X86.Pilot.FvPModel.CompiledV} {i : X86.Pilot.FvPModel.InputW} {table : Array K} {seed : Digest}
    {chs : List (Child × Array E × Array E)} (hl : Decode.DecLens (EndDecode.inputOf i))
    (hfa : List.Forall₂ (fun a b => childOf table.toList table seed a = .ok b)
      (EndDecode.inputOf i).toInput.children chs) :
    ChRel (nodeIn (X86.Pilot.FvPModel.progOf c) i) (EndDecode.inputOf i).toInput table seed chs := by
  refine ⟨hfa, nodeIn_childX fun ch hch p hp => hl.childX (EndDecode.childOf ch) (List.mem_map_of_mem hch) p hp,
    nodeIn_childS fun ch hch p hp => hl.childS (EndDecode.childOf ch) (List.mem_map_of_mem hch) p hp, ?_, ?_⟩
  · simp only [nodeIn, EndDecode.inputOf, Decode.InputW.toInput, List.map_map]
    refine List.map_congr_left fun ch _ => ?_
    simp [childV, Decode.toChild, Decode.ClaimsW.toClaims, EndDecode.childOf, EndDecode.claimsOf]
  · simp only [nodeIn, EndDecode.inputOf, Decode.InputW.toInput, List.map_map]
    refine List.map_congr_left fun ch _ => ?_
    simp only [Function.comp_apply, childV, Decode.toChild, Decode.ProofW.toProof, EndDecode.childOf,
      EndDecode.proofOf, List.map_map]
    refine List.map_congr_left fun x _ => ?_
    exact (vE_toV_toE x).symm

end X86Bridge.Wit

end
