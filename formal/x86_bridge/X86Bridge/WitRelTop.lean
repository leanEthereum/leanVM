module

public import X86Bridge.WitRelProve

/-!
# `NodeRel` from the model's pins

`nodeRel_of`: the node's obligation `NodeRel F c` follows from `NodePins` (a choice of each callee model, tied to its
contract), the deployed limits, the guest's values, and one obligation on the prover, `ProveObl` (`Prove_2`'s phases).
`ChildrenVerified` (where the node model returns, `formal/`'s `childOf` accepts every child) follows from the child
task's pin (`WitCPin.acc`) and the pins on the digest the node passes it (`childrenVerified_of`).
Nothing else of `NodeRel` is assumed: where `aggregate` returns, the model's checks pass and its callees return
(`trace_of_agg`) and its hints, digest and claims are `formal/`'s (`hints_honest`, `trace_out`, `trace_claims`); where
`run` returns, `aggregate` does (`agg_of_trace`).
-/

@[expose] public section

namespace X86Bridge.Wit

open X86 LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier LeanVM.FvEntry LeanVM.Node LeanVM.Guest
open X86.Pilot.NodeAggModel (Fns run kbc)
open X86.Pilot.FvPModel (nodeIn progOf varsOf CompiledV InputW guestOfC decodeW)
open X86Bridge.EndModel (NodeRel formalOut)
open X86Bridge.EndOut (OutRel)

/-- **The deployed guest's stacked bytecode and seed** (`formal/`'s `aggregate` runs over them). -/
abbrev gTable : Array K := (bytecodeWords guestProgram).toArray

theorem gTable_toList : gTable.toList = bytecodeWords guestProgram := List.toList_toArray

/-- **The input's deployed limits** on every decoded input within `X86.End.maxInputBytes`: the claim lists fit `u64`,
each signer's element is in some memory with the image loaded (`InputLimits`), and the node's counts are `u32`
(`Small`). -/
structure NodeDeployed {hHost : XHost} (c : CompiledV) : Prop where
  input : ∀ (input : List UInt8) (i : InputW), decodeW (varsOf c) input = some i →
    input.length ≤ X86.End.maxInputBytes → InputLimits (hHost := hHost) i (EndDecode.inputOf i).toInput
  small : ∀ (input : List UInt8) (i : InputW), decodeW (varsOf c) input = some i →
    input.length ≤ X86.End.maxInputBytes → ∀ node,
    aggregate gTable.toList gTable (deployedSeed guestProgram) (EndDecode.inputOf i).toInput = .ok node →
    Small node.statement node.witness

/-- **Where the node model returns, `formal/`'s `childOf` accepts every child of the input** (no `InvalidChild` from
`aggregate`). Proved from the child task's pin (`childrenVerified_of`): `childOf` is the child task's unchecked replay
and caps, so the task returning on a child means `childOf` accepts it. -/
def ChildrenVerified (F : Fns) (c : CompiledV) : Prop :=
  ∀ (input : List UInt8) (i : InputW), decodeW (varsOf c) input = some i →
    (run F (guestOfC c) (nodeIn (progOf c) i)).isSome →
    ∃ chs, firstError ((EndDecode.inputOf i).toInput.children.map
      (childOf gTable.toList gTable (deployedSeed guestProgram))) = .ok chs

/-- The node's limits from the deployed ones. -/
theorem nodeLimits_of {hHost : XHost} {c : CompiledV} (Lm : NodeDeployed (hHost := hHost) c)
    {input : List UInt8} {i : InputW} (hdec : decodeW (varsOf c) input = some i)
    (hlen : input.length ≤ X86.End.maxInputBytes) {node : Node}
    (hagg : aggregate gTable.toList gTable (deployedSeed guestProgram) (EndDecode.inputOf i).toInput =
      .ok node) :
    NodeLimits (hHost := hHost) i (EndDecode.inputOf i).toInput node.statement node.witness :=
  ⟨Lm.small input i hdec hlen node hagg, (Lm.input input i hdec hlen).nX, (Lm.input input i hdec hlen).nS,
    (Lm.input input i hdec hlen).hexX, (Lm.input input i hdec hlen).hexS⟩

end X86Bridge.Wit

/-! ## `ChildrenVerified` from the child task's pin -/

namespace X86Bridge.Wit

open X86 LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.FvEntry LeanVM.Node
open LeanVM.Protocol.Verifier LeanVM.Guest LeanVM.Guest.Prover
open X86.Pilot.NodeAggModel (Fns In item kbc run)
open X86.Pilot.FvPModel (nodeIn childV proofV progOf varsOf CompiledV InputW decodeW)
open X86Bridge.BatchAD (vE)

/-- `firstError` returns where every result does. -/
theorem firstError_of_all {α β ε : Type} {f : α → Except ε β} :
    ∀ {l : List α}, (∀ a ∈ l, ∃ b, f a = .ok b) → ∃ r, firstError (l.map f) = .ok r
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    obtain ⟨r, hr⟩ := firstError_of_all (l := l) fun x hx => h x (List.mem_cons_of_mem _ hx)
    refine ⟨b :: r, ?_⟩
    simp only [firstError, List.map_cons, List.mapM_cons, id] at hr ⊢
    rw [hb, hr]
    rfl

/-- **`ChRel`'s relations that need no child accepted**: the model's children's claims, DA roots and points are the
input's. -/
theorem chMaps_of {c : CompiledV} {i : InputW} (hl : Decode.DecLens (EndDecode.inputOf i)) :
    (nodeIn (progOf c) i).children.map (·.xmss) =
      ((EndDecode.inputOf i).toInput.children.map (·.1.leanXmss)).map (List.map xmssKey) ∧
    (nodeIn (progOf c) i).children.map (·.sphincs) =
      ((EndDecode.inputOf i).toInput.children.map (·.1.leanSphincs)).map (List.map sphincsKey) ∧
    (EndDecode.inputOf i).toInput.children.map (·.1.daCommitment) =
      (nodeIn (progOf c) i).children.map (fun c => c.da.map digestOfBytes) ∧
    (EndDecode.inputOf i).toInput.children.map (·.2.bytecodePoint) =
      (nodeIn (progOf c) i).children.map (fun c => c.point.map vE) := by
  refine ⟨nodeIn_childX fun ch hch p hp => hl.childX (EndDecode.childOf ch) (List.mem_map_of_mem hch) p hp,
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

/-- **The digest the node passes child `k`'s task** is `formal/`'s digest of the child's statement (`childStmt`),
whether or not `childOf` accepts the child. -/
theorem childPi_eq {F : Fns} {c : CompiledV} {i : InputW} {table : Array K} {seed : Digest}
    (gf : GFacts c table seed) (hsums : SumsPin F table) (hD : F.digest = X86Bridge.Digest.sdV F.daDigest)
    (hDa : X86Bridge.Digest.DaPin F) (hl : Decode.DecLens (EndDecode.inputOf i))
    {csums : List (List X86.Model.V)} {carried : List X86.Pilot.NodeAggModel.Defer} {pis : List (List X86.Model.V)}
    (hpts : ∀ c' ∈ (nodeIn (progOf c) i).children, c'.point.length = Nat.log2 table.size)
    (hcs : X86.Pilot.NodeAggModel.cSums F (nodeIn (progOf c) i) = some csums)
    (hcl : X86.Pilot.NodeAggModel.cClaims F (nodeIn (progOf c) i) csums = some carried)
    (hpis : X86.Pilot.NodeAggModel.cPis F (nodeIn (progOf c) i) carried = some pis)
    {k : ℕ} (hkd : k < (EndDecode.inputOf i).toInput.children.length) :
    eV (pis.getD k []) =
      digestCells (statementDigest seed (childStmt table (EndDecode.inputOf i).toInput.children[k])) := by
  set I := nodeIn (progOf c) i with hI
  set d := (EndDecode.inputOf i).toInput with hd
  obtain ⟨mx, ms, mda, mpt⟩ := chMaps_of (c := c) hl
  have hlen : I.children.length = d.children.length := by
    have := congrArg List.length mda
    simpa using this.symm
  have hkI : k < I.children.length := by omega
  obtain ⟨hl1, hl2, hcf⟩ := carried_facts hsums gf.tab hpts hcs hcl
  have h := mapM_forall₂ hpis
  have hplen := h.length_eq
  simp only [List.length_zip] at hplen
  have a := (List.forall₂_iff_get.mp h).2 k (by simp only [List.length_zip]; omega) (by omega)
  simp only [List.get_eq_getElem, List.getElem_zip] at a
  obtain ⟨v, hc, -, hv⟩ := hcf k hkI
  have exm := getElem_map_eq (l2 := d.children) (g := fun c => c.1.leanXmss.map xmssKey)
    (by rw [mx, List.map_map]; rfl) hkI hkd
  have esp := getElem_map_eq (l2 := d.children) (g := fun c => c.1.leanSphincs.map sphincsKey)
    (by rw [ms, List.map_map]; rfl) hkI hkd
  have eda := getElem_map_eq mda hkd hkI
  have ept := getElem_map_eq mpt hkd hkI
  rw [hD] at a
  have hdaM : F.daDigest I.children[k].da = some (digestBytes (daDigest (d.children[k].1.daCommitment))) := by
    rw [hDa, eda]
    rfl
  have hIiv : I.iv = digestBytes seed := gf.iv
  rw [List.getD_eq_getElem _ _ (by omega)] at hc
  rw [hc, hIiv, exm, esp] at a
  have key := X86Bridge.Digest.sdV_eq (daD := F.daDigest) seed (childStmt table d.children[k])
    (da := I.children[k].da) (defer := (I.children[k].point, v)) hdaM
    (by
      show (Batch.claimFromSums d.children[k].2.bytecodePoint
        (Batch.bytecodeSums table d.children[k].2.bytecodePoint)).cells = _
      rw [ept]
      simp only [DeferredBytecodeClaim.cells, Batch.claimFromSums, List.map_append, List.map_singleton] at hv ⊢
      rw [hv])
  have a' : X86Bridge.Digest.sdV F.daDigest (digestBytes seed)
      (d.children[k].1.leanXmss.map (claimBytes xmssPublicKeyBytes))
      (d.children[k].1.leanSphincs.map (claimBytes Sphincs.PublicKey.toBytes)) I.children[k].da
      (I.children[k].point, v) = some pis[k] := a
  have key' : X86Bridge.Digest.sdV F.daDigest (digestBytes seed)
      (d.children[k].1.leanXmss.map (claimBytes xmssPublicKeyBytes))
      (d.children[k].1.leanSphincs.map (claimBytes Sphincs.PublicKey.toBytes)) I.children[k].da
      (I.children[k].point, v) = some (X86.Pilot.NodeAggModel.h2s
        (digestBytes (statementDigest seed (childStmt table d.children[k])))) := key
  rw [a'] at key'
  have e := Option.some.inj key'
  rw [List.getD_eq_getElem _ _ (by omega), e]
  exact X86Bridge.Digest.h2s_digestBytes _

/-- **`ChildrenVerified` from the child task's pin**: where the node model returns, every child's task returned
(`item`), on the child's own digest (`childPi_eq`), so `WitCPin.acc` gives `childOf` accepting it. -/
theorem childrenVerified_of {F : Fns} {c : CompiledV} {table : Array K} {seed : Digest} {bytecode : List K}
    (gf : GFacts c table seed) (hsums : SumsPin F table) (hD : F.digest = X86Bridge.Digest.sdV F.daDigest)
    (hDa : X86Bridge.Digest.DaPin F)
    (hA : WitCPin F bytecode table seed (progOf c).nTable (progOf c).iv
      (X86.Pilot.NodeAggModel.tz (progOf c).nOps)) :
    ∀ (input : List UInt8) (i : InputW), decodeW (varsOf c) input = some i →
      (run F (X86.Pilot.FvPModel.guestOfC c) (nodeIn (progOf c) i)).isSome →
      ∃ chs, firstError ((EndDecode.inputOf i).toInput.children.map (childOf bytecode table seed)) = .ok chs := by
  intro input i hdec hrun
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hrun
  obtain ⟨rx, rs, csums, carried, pis, ws, das, bh, pick', defer, pi, ht, -⟩ := run_hints' ho
  have hD' : Decode.decodeW (varsOf c) input = some (EndDecode.inputOf i) := by
    rw [EndDecode.decodeW_eq, hdec]
    rfl
  have hdl := Decode.decodeW_lens hD'
  obtain ⟨-, -, mda, mpt⟩ := chMaps_of (c := c) hdl
  set I := nodeIn (progOf c) i with hI
  set d := (EndDecode.inputOf i).toInput with hd
  have hlen : I.children.length = d.children.length := by
    have := congrArg List.length mda
    simpa using this.symm
  have hpts : ∀ c' ∈ I.children, c'.point.length = Nat.log2 table.size := fun c' hc' => by
    rw [ht.points c' hc']
    show Nat.log2 (progOf c).nTable = _
    rw [gf.nT]
  apply firstError_of_all
  intro ch hch
  obtain ⟨k, hkd, rfl⟩ := List.mem_iff_getElem.mp hch
  have hkI : k < I.children.length := by omega
  have hki : k < i.children.length := by simpa [hI, nodeIn] using hkI
  have hw := mapM_forall₂ ht.wsEq
  have hwl := hw.length_eq
  simp only [List.length_range] at hwl
  have a := (List.forall₂_iff_get.mp hw).2 k (by simp only [List.length_range]; omega) (by omega)
  simp only [List.get_eq_getElem, List.getElem_range] at a
  unfold item at a
  simp only [hkI, ↓reduceIte] at a
  have hpr : I.proofs.getD k ⟨[], []⟩ = proofV i.children[k].2 := by
    simp [hI, nodeIn, List.getD_eq_getElem?_getD, hki]
  rw [hpr] at a
  have hpt : d.children[k].2.bytecodePoint.length = Nat.log2 table.size := by
    have ept := getElem_map_eq mpt hkd hkI
    rw [ept, List.length_map]
    exact hpts _ (List.getElem_mem hkI)
  have hpi := childPi_eq gf hsums hD hDa hdl hpts ht.csumsEq ht.carriedEq ht.pisEq hkd
  have hdk : d.children[k] =
      ((EndDecode.claimsOf i.children[k].1).toClaims, (EndDecode.proofOf i.children[k].2).toProof) := by
    simp [hd, EndDecode.inputOf, Decode.InputW.toInput, Decode.toChild, EndDecode.childOf]
  rw [hdk] at hpt hpi ⊢
  exact hA.acc _ _ _ hpt hpi (Option.isSome_iff_exists.mpr ⟨_, a⟩)

end X86Bridge.Wit

end
