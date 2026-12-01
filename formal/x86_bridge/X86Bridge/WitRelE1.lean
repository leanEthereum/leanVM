module

public import X86Bridge.WitRelCore

/-!
# The statement's digest and the published fields from `aggregate`'s node

`digest_fields`: the node model's `statement_digest` call on the plan's signers, the picked DA root and the reduced
claim is `formal/`'s `statementDigest` of `node`'s statement, as elements. `defer_leaf`, `defer_batch`: the reduced
claim's cells.
-/

@[expose] public section

namespace X86Bridge.Wit

open X86 LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.FvEntry LeanVM.Node
open LeanVM.Protocol.Verifier LeanVM.Guest.Prover
open X86.Pilot.NodeAggModel (Fns In Region Defer ChildV item kbc cSums cClaims cPis leafOf)
open X86.Pilot.FvPModel (nodeIn xElem sElem progOf)
open X86Bridge.BatchAD (vE vE_zero)

/-- **The plan's signers** are the declared claims' bytes. -/
theorem signers_eq {F : Fns} (hF : X86Bridge.Plan.PlanOk F) {α : Type} [BEq α] [LawfulBEq α] (key : α → List UInt8)
    (hk : Function.Injective key) {raw : List α} {children : List (List α)}
    (hN : (X86.Pilot.PBModel.allOf (raw.map key) (children.map (List.map key))).length < X86.Pilot.PBModel.umax)
    {r : Region} (hr : F.plan (raw.map key) (children.map (List.map key)) = some r) :
    r.signers = (declaredClaims key raw children).map key := by
  obtain ⟨r', hr', -, h2, -⟩ := X86Bridge.Plan.planOk_eq hF key hk raw children hN
  rw [hr] at hr'
  cases hr'
  exact h2

/-- The model's picked DA root. -/
abbrev daRootOf (I : In) : Option X86.Pilot.NodeAggModel.Root :=
  (I.children.getD ((I.children.findIdx? (·.da.isSome)).getD I.children.length) ⟨[], [], none, []⟩).da

/-- **The model's root is the first child's with a root**, read as `formal/`'s. -/
theorem daRoot_formal {I : In} {d : Input} {table : Array K} {seed : Digest}
    {chs : List (Child × Array E × Array E)} (R : ChRel I d table seed chs) :
    (daRootOf I).map digestOfBytes = (d.children.find? fun x => x.1.daCommitment.isSome).bind fun a =>
      a.1.daCommitment := by
  have e1 := getD_find_da ChildV.da ⟨[], [], none, []⟩ rfl I.children
  rw [← da_root_eq R]
  exact congrArg (Option.map digestOfBytes) e1

/-- **`statement_digest`'s model on the node's values** is `formal/`'s digest of `node`'s statement. -/
theorem digest_fields {hHost : XHost} {F : Fns} {c : X86.Pilot.FvPModel.CompiledV} {i : X86.Pilot.FvPModel.InputW}
    {table : Array K} {seed : Digest} {node : Node} (gf : GFacts c table seed)
    (hdl : Decode.DecLens (EndDecode.inputOf i))
    (hf : AggFacts table.toList table seed (EndDecode.inputOf i).toInput node)
    (P : NodePins hHost F table seed (progOf c).nTable (progOf c).iv (kbc (nodeIn (progOf c) i)))
    {chs : List (Child × Array E × Array E)}
    (R : ChRel (nodeIn (progOf c) i) (EndDecode.inputOf i).toInput table seed chs)
    (nX : (X86.Pilot.PBModel.allOf ((rawOf (EndDecode.inputOf i).toInput.xmss).map xmssKey)
      (((EndDecode.inputOf i).toInput.children.map (·.1.leanXmss)).map (List.map xmssKey))).length <
        X86.Pilot.PBModel.umax)
    (nS : (X86.Pilot.PBModel.allOf ((rawOf (EndDecode.inputOf i).toInput.sphincs).map sphincsKey)
      (((EndDecode.inputOf i).toInput.children.map (·.1.leanSphincs)).map (List.map sphincsKey))).length <
        X86.Pilot.PBModel.umax)
    {rx rs : Region}
    (hrX : F.plan (nodeIn (progOf c) i).xmss ((nodeIn (progOf c) i).children.map (·.xmss)) = some rx)
    (hrS : F.plan (nodeIn (progOf c) i).sphincs ((nodeIn (progOf c) i).children.map (·.sphincs)) = some rs)
    {defer : Defer} (hdef : node.statement.deferredClaim.cells = (defer.1 ++ [defer.2]).map vE) :
    F.digest (nodeIn (progOf c) i).iv rx.signers rs.signers (daRootOf (nodeIn (progOf c) i)) defer =
      some (X86.Pilot.NodeAggModel.h2s (digestBytes (statementDigest seed node.statement))) := by
  rw [nodeIn_xmss hdl.xmss, nodeIn_childX fun ch hch p hp =>
    hdl.childX (EndDecode.childOf ch) (List.mem_map_of_mem hch) p hp] at hrX
  rw [nodeIn_sphincs hdl.sphincs, nodeIn_childS fun ch hch p hp =>
    hdl.childS (EndDecode.childOf ch) (List.mem_map_of_mem hch) p hp] at hrS
  have sx := signers_eq P.plan xmssKey X86Bridge.Plan.xmssKey_injective nX hrX
  have ss := signers_eq P.plan sphincsKey X86Bridge.Plan.sphincsKey_injective nS hrS
  have hda : F.daDigest (daRootOf (nodeIn (progOf c) i)) = some (digestBytes node.statement.claims.daDigest) := by
    rw [P.da, hf.statementDa, ← daRoot_formal R]
    rfl
  have hIiv : (nodeIn (progOf c) i).iv = digestBytes seed := gf.iv
  rw [P.digest, hIiv, sx, ss, ← hf.statementX, ← hf.statementS]
  exact X86Bridge.Digest.sdV_eq (daD := F.daDigest) seed node.statement hda hdef

/-- **A leaf's reduced claim** is the table's leaf claim: its cells are the model's `leafOf`. -/
theorem defer_leaf {c : X86.Pilot.FvPModel.CompiledV} {i : X86.Pilot.FvPModel.InputW} {table : Array K}
    {seed : Digest} (gf : GFacts c table seed) {s : NodeStatement}
    (hs : s.deferredClaim = Batch.leafClaim table (Nat.log2 table.size)) :
    s.deferredClaim.cells =
      ((leafOf (nodeIn (progOf c) i)).1 ++ [(leafOf (nodeIn (progOf c) i)).2]).map vE := by
  have hv : X86.Pilot.NodeAggModel.vars (nodeIn (progOf c) i) = Nat.log2 table.size := by
    show Nat.log2 (progOf c).nTable = _
    rw [gf.nT]
  have hItab : (nodeIn (progOf c) i).table = table.toList.map (·.toBitVec) := gf.tab
  rw [hs]
  simp only [DeferredBytecodeClaim.cells, Batch.leafClaim, List.map_append, List.map_singleton]
  congr 1
  · show _ = List.map vE (List.replicate (X86.Pilot.NodeAggModel.vars (nodeIn (progOf c) i)) 0)
    rw [hv, List.map_replicate, vE_zero]
  · exact congrArg (fun x : E => [x]) (leaf_of hItab gf.pos (Nat.log2 table.size)).symm

/-- **A batched node's reduced claim**: the model's batching result has the cells of `formal/`'s. -/
theorem defer_batch {s : NodeStatement} {reduced : DeferredBytecodeClaim} {defer : Defer}
    (hs : s.deferredClaim = reduced) (hp : defer.1.map vE = reduced.bytecodePoint)
    (hv : vE defer.2 = reduced.bytecodeValue) :
    s.deferredClaim.cells = (defer.1 ++ [defer.2]).map vE := by
  rw [hs]
  simp only [DeferredBytecodeClaim.cells, List.map_append, List.map_singleton, hp, hv]

end X86Bridge.Wit

end
