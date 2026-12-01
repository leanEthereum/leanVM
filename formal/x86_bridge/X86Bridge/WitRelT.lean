module

public import X86Bridge.WitRelE3

/-!
# What a trace says of the node

For any trace of the node model's values (`RunTrace`), when `aggregate` returns a node: the statement's digest the model
hands to `prove` is `statementDigest` of the node's statement as elements (`trace_out`), and the published fields are
the node's claims (`trace_claims`). With `hints_honest` this is everything `ProveRel` is stated over.
-/

@[expose] public section

namespace X86Bridge.Wit

open X86 LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.FvEntry LeanVM.Node
open LeanVM.Protocol.Verifier LeanVM.Guest.Prover
open X86.Pilot.NodeAggModel (Fns In Region Defer ChildV item kbc cSums cClaims cPis leafOf)
open X86.Pilot.FvPModel (nodeIn xElem sElem progOf proofV)
open X86Bridge.BatchAD (vE vE_zero)

/-- A deferred claim's cells fix its point. -/
theorem defer_point {s : NodeStatement} {defer : Defer}
    (h : s.deferredClaim.cells = (defer.1 ++ [defer.2]).map vE) : defer.1.map vE = s.deferredClaim.bytecodePoint := by
  simp only [DeferredBytecodeClaim.cells, List.map_append, List.map_singleton] at h
  exact (List.append_inj' h.symm (by simp)).1

/-- **The model's reduced claim** has the node's deferred claim's cells, for any trace. -/
theorem trace_defer {hHost : XHost} {F : Fns} {c : X86.Pilot.FvPModel.CompiledV} {i : X86.Pilot.FvPModel.InputW}
    {table : Array K} {seed : Digest} {node : Node} (gf : GFacts c table seed)
    (hagg : aggregate table.toList table seed (EndDecode.inputOf i).toInput = .ok node)
    (hdl : Decode.DecLens (EndDecode.inputOf i))
    (P : NodePins hHost F table seed (progOf c).nTable (progOf c).iv (kbc (nodeIn (progOf c) i)))
    {rx rs : Region} {csums : List (List X86.Model.V)} {carried : List Defer} {pis : List (List X86.Model.V)}
    {ws : List (List X86.Model.V × List X86.Pilot.ADCallees.Strm)} {das : List (List UInt8)}
    {bh : List X86.Pilot.ADCallees.Strm} {pick' : ℕ} {defer : Defer} {pi : List X86.Model.V}
    (ht : RunTrace F (nodeIn (progOf c) i) rx rs csums carried pis ws das bh pick' defer pi) :
    node.statement.deferredClaim.cells = (defer.1 ++ [defer.2]).map vE := by
  have hf := aggregate_ok hagg
  obtain ⟨chs, hfa, hwc, hcx, hcsph, hcd, hwd, hleaf, hbat⟩ := children_facts hf
  have R := chRel_of (c := c) hdl hfa
  set I := nodeIn (progOf c) i with hI
  have hItab : I.table = table.toList.map (·.toBitVec) := gf.tab
  obtain ⟨hlc1, hlc2⟩ := chs_length R
  have hpts := pts_of_chRel R
  by_cases hn : I.children = []
  · have hc0 : chs = [] := by
      have : chs.length = 0 := by rw [hlc1, ← hlc2, hn]; rfl
      exact List.length_eq_zero_iff.mp this
    obtain ⟨hd0, -⟩ := ht.leaf hn
    subst hd0
    exact defer_leaf (i := i) gf (hleaf hc0)
  · have hchne : chs ≠ [] := fun h => hn (List.length_eq_zero_iff.mp (by rw [hlc2, ← hlc1, h]; rfl))
    obtain ⟨fsums, fresh, hfs, hfr, hb⟩ := ht.batch hn
    obtain ⟨shape, dims⟩ := shape_core gf P R hpts ht.csumsEq ht.carriedEq ht.pisEq ht.wsEq hfs hfr hchne
      ht.nChildren
    rw [hItab] at hb
    obtain ⟨-, hdp, hdv⟩ := batch_of P.batch shape dims hb (hbat hchne)
    exact defer_batch (s := node.statement) rfl hdp hdv

/-- **The digest `run` hands to `prove`** is `statementDigest` of the node's statement, as elements, and the claim's
point is the node's. -/
theorem trace_out {hHost : XHost} {F : Fns} {c : X86.Pilot.FvPModel.CompiledV} {i : X86.Pilot.FvPModel.InputW}
    {table : Array K} {seed : Digest} {node : Node} (gf : GFacts c table seed)
    (hagg : aggregate table.toList table seed (EndDecode.inputOf i).toInput = .ok node)
    (hdl : Decode.DecLens (EndDecode.inputOf i))
    (P : NodePins hHost F table seed (progOf c).nTable (progOf c).iv (kbc (nodeIn (progOf c) i)))
    (L : NodeLimits (hHost := hHost) i (EndDecode.inputOf i).toInput node.statement node.witness)
    {rx rs : Region} {csums : List (List X86.Model.V)} {carried : List Defer} {pis : List (List X86.Model.V)}
    {ws : List (List X86.Model.V × List X86.Pilot.ADCallees.Strm)} {das : List (List UInt8)}
    {bh : List X86.Pilot.ADCallees.Strm} {pick' : ℕ} {defer : Defer} {pi : List X86.Model.V}
    (ht : RunTrace F (nodeIn (progOf c) i) rx rs csums carried pis ws das bh pick' defer pi) :
    eV pi = digestCells (statementDigest seed node.statement) ∧
      defer.1.map vE = node.statement.deferredClaim.bytecodePoint := by
  have hdef := trace_defer gf hagg hdl P ht
  have hf := aggregate_ok hagg
  obtain ⟨chs, hfa, -⟩ := children_facts hf
  have R := chRel_of (c := c) hdl hfa
  have hdig := digest_fields gf hdl hf P R L.nX L.nS ht.planX ht.planS hdef
  have hpk := ht.pickEq
  subst hpk
  have e := ht.digest
  rw [hdig] at e
  have e' := Option.some.inj e
  refine ⟨?_, defer_point hdef⟩
  rw [← e']
  exact X86Bridge.Digest.h2s_digestBytes _

/-- **A decoded root is 32 bytes where `run` picks it.** -/
theorem daRoot_len {i : X86.Pilot.FvPModel.InputW} {c : X86.Pilot.FvPModel.CompiledV}
    (h32 : ∀ ch ∈ i.children, ∀ r, ch.1.da = some r → r.length = 32) :
    ∀ r, daRootOf (nodeIn (progOf c) i) = some r → r.length = 32 := by
  intro r hr
  have e1 := getD_find_da (fun x : ChildV => x.da) ⟨[], [], none, []⟩ rfl (nodeIn (progOf c) i).children
  have e2 : daRootOf (nodeIn (progOf c) i) = _ := e1
  rw [e2] at hr
  cases hf : (nodeIn (progOf c) i).children.find? (fun x => x.da.isSome) with
  | none => simp [hf] at hr
  | some ch =>
    rw [hf] at hr
    have hm := List.mem_of_find?_eq_some hf
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    exact h32 x hx r hr

/-- **The published fields are the node's claims**: the plan's signers and the picked root. -/
theorem trace_claims {hHost : XHost} {F : Fns} {c : X86.Pilot.FvPModel.CompiledV} {i : X86.Pilot.FvPModel.InputW}
    {table : Array K} {seed : Digest} {node : Node}
    (hagg : aggregate table.toList table seed (EndDecode.inputOf i).toInput = .ok node)
    (hdl : Decode.DecLens (EndDecode.inputOf i))
    (h32 : ∀ ch ∈ i.children, ∀ r, ch.1.da = some r → r.length = 32)
    (P : NodePins hHost F table seed (progOf c).nTable (progOf c).iv (kbc (nodeIn (progOf c) i)))
    (L : NodeLimits (hHost := hHost) i (EndDecode.inputOf i).toInput node.statement node.witness)
    {rx rs : Region}
    (hrX : F.plan (nodeIn (progOf c) i).xmss ((nodeIn (progOf c) i).children.map (·.xmss)) = some rx)
    (hrS : F.plan (nodeIn (progOf c) i).sphincs ((nodeIn (progOf c) i).children.map (·.sphincs)) = some rs) :
    rx.signers = node.claims.leanXmss.map xmssKey ∧ rs.signers = node.claims.leanSphincs.map sphincsKey ∧
      daRootOf (nodeIn (progOf c) i) = node.claims.daCommitment.map digestBytes := by
  have hf := aggregate_ok hagg
  obtain ⟨chs, hfa, -⟩ := children_facts hf
  have R := chRel_of (c := c) hdl hfa
  rw [nodeIn_xmss hdl.xmss, nodeIn_childX fun ch hch p hp =>
    hdl.childX (EndDecode.childOf ch) (List.mem_map_of_mem hch) p hp] at hrX
  rw [nodeIn_sphincs hdl.sphincs, nodeIn_childS fun ch hch p hp =>
    hdl.childS (EndDecode.childOf ch) (List.mem_map_of_mem hch) p hp] at hrS
  refine ⟨?_, ?_, ?_⟩
  · rw [signers_eq P.plan xmssKey X86Bridge.Plan.xmssKey_injective L.nX hrX, hf.claimsX, hf.statementX]
  · rw [signers_eq P.plan sphincsKey X86Bridge.Plan.sphincsKey_injective L.nS hrS, hf.claimsS, hf.statementS]
  · rw [hf.claimsDa, ← daRoot_formal R]
    cases hr : daRootOf (nodeIn (progOf c) i) with
    | none => rfl
    | some r =>
      simp only [Option.map_some]
      rw [X86Bridge.Wire.digestBytes_digestOfBytes r (daRoot_len (c := c) h32 r hr)]

end X86Bridge.Wit

end
