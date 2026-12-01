module

public import X86Bridge.WitRelE2

/-!
# `trace_of_agg`: `aggregate` returning a node gives the node model a trace

Under `NodePins` and the input's limits, when `formal/`'s `aggregate` returns a node, every check `run` makes passes
and every callee model it calls returns: there are values with `RunTrace` and `RunGuards` (so `run` returns exactly
when `prove` does, `run_of_parts`).
-/

@[expose] public section

namespace X86Bridge.Wit

open X86 LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.FvEntry LeanVM.Node
open LeanVM.Protocol.Verifier LeanVM.Guest.Prover
open X86.Pilot.NodeAggModel (Fns In Region Defer ChildV item kbc cSums cClaims cPis leafOf)
open X86.Pilot.FvPModel (nodeIn xElem sElem progOf proofV)
open X86Bridge.BatchAD (vE vE_zero)

theorem trace_of_agg {hHost : XHost} {F : Fns} {c : X86.Pilot.FvPModel.CompiledV} {i : X86.Pilot.FvPModel.InputW}
    {table : Array K} {seed : Digest} {node : Node} (gf : GFacts c table seed)
    (hdl : Decode.DecLens (EndDecode.inputOf i))
    (hagg : aggregate table.toList table seed (EndDecode.inputOf i).toInput = .ok node)
    (P : NodePins hHost F table seed (progOf c).nTable (progOf c).iv (kbc (nodeIn (progOf c) i)))
    (L : NodeLimits (hHost := hHost) i (EndDecode.inputOf i).toInput node.statement node.witness) :
    ∃ rx rs csums carried pis ws das bh pick defer pi,
      RunTrace F (nodeIn (progOf c) i) rx rs csums carried pis ws das bh pick defer pi ∧
      RunGuards (nodeIn (progOf c) i) rx rs pick := by
  have hf := aggregate_ok hagg
  obtain ⟨chs, hfa, hwc, hcx, hcsph, hcd, hwd, hleaf, hbat⟩ := children_facts hf
  have R := chRel_of (c := c) hdl hfa
  set I := nodeIn (progOf c) i with hI
  have hItab : I.table = table.toList.map (·.toBitVec) := gf.tab
  have hIiv : I.iv = digestBytes seed := gf.iv
  have hvars : X86.Pilot.NodeAggModel.vars I = Nat.log2 table.size := by
    show Nat.log2 (progOf c).nTable = _
    rw [gf.nT]
  obtain ⟨hlc1, hlc2⟩ := chs_length R
  have hpts := pts_of_chRel R
  -- the regions
  have hrX' : F.plan ((rawOf (EndDecode.inputOf i).toInput.xmss).map xmssKey)
      (((EndDecode.inputOf i).toInput.children.map (·.1.leanXmss)).map (List.map xmssKey)) =
      some (X86Bridge.Plan.regionOf (X86.Pilot.PBModel.plan ((rawOf (EndDecode.inputOf i).toInput.xmss).map xmssKey)
        (((EndDecode.inputOf i).toInput.children.map (·.1.leanXmss)).map (List.map xmssKey)))) :=
    P.plan _ _ L.nX
  have hrS' : F.plan ((rawOf (EndDecode.inputOf i).toInput.sphincs).map sphincsKey)
      (((EndDecode.inputOf i).toInput.children.map (·.1.leanSphincs)).map (List.map sphincsKey)) =
      some (X86Bridge.Plan.regionOf (X86.Pilot.PBModel.plan
        ((rawOf (EndDecode.inputOf i).toInput.sphincs).map sphincsKey)
        (((EndDecode.inputOf i).toInput.children.map (·.1.leanSphincs)).map (List.map sphincsKey)))) :=
    P.plan _ _ L.nS
  generalize X86Bridge.Plan.regionOf (X86.Pilot.PBModel.plan ((rawOf (EndDecode.inputOf i).toInput.xmss).map xmssKey)
    (((EndDecode.inputOf i).toInput.children.map (·.1.leanXmss)).map (List.map xmssKey))) = rx at hrX'
  generalize X86Bridge.Plan.regionOf (X86.Pilot.PBModel.plan
    ((rawOf (EndDecode.inputOf i).toInput.sphincs).map sphincsKey)
    (((EndDecode.inputOf i).toInput.children.map (·.1.leanSphincs)).map (List.map sphincsKey))) = rs at hrS'
  have hrX : F.plan I.xmss (I.children.map (·.xmss)) = some rx := by
    rw [hI, nodeIn_xmss hdl.xmss, nodeIn_childX fun ch hch p hp =>
      hdl.childX (EndDecode.childOf ch) (List.mem_map_of_mem hch) p hp]
    exact hrX'
  have hrS : F.plan I.sphincs (I.children.map (·.sphincs)) = some rs := by
    rw [hI, nodeIn_sphincs hdl.sphincs, nodeIn_childS fun ch hch p hp =>
      hdl.childS (EndDecode.childOf ch) (List.mem_map_of_mem hch) p hp]
    exact hrS'
  have hordX := rawOrder_eq P.plan xmssKey X86Bridge.Plan.xmssKey_injective L.nX hrX'
  have hordS := rawOrder_eq P.plan sphincsKey X86Bridge.Plan.sphincsKey_injective L.nS hrS'
  -- the carried claims
  obtain ⟨csums, carried, e1, e2⟩ := sums_ex P.sums (fun c : X86.Pilot.NodeAggModel.ChildV => c.point) I.children hpts
  have hcs : cSums F I = some csums := by
    unfold cSums
    rw [hItab]
    exact e1
  have hcl : cClaims F I csums = some carried := by
    unfold cClaims
    exact e2
  obtain ⟨hl1, hl2, hcf⟩ := carried_facts P.sums hItab hpts hcs hcl
  have hcar : ∀ k (hk : k < I.children.length), ∃ v, carried.getD k ([], 0) = (I.children[k].point, v) ∧
      vE v = (Batch.claimFromSums (I.children[k].point.map vE)
        (Batch.bytecodeSums table (I.children[k].point.map vE))).bytecodeValue := fun k hk => by
    obtain ⟨v, a, -, b⟩ := hcf k hk
    exact ⟨v, a, b⟩
  -- the children's digests
  obtain ⟨pis, hpis⟩ : ∃ pis, cPis F I carried = some pis := by
    unfold cPis
    apply mapM_exists_idx
    intro k hk
    simp only [List.length_zip] at hk
    have hkc : k < chs.length := by omega
    have hkI : k < I.children.length := by omega
    have e := digest_child gf P R hcar hkc hkI
    simp only [List.getElem_zip]
    rw [← List.getD_eq_getElem _ ([], 0) (by omega : k < carried.length)]
    rw [e]
    rfl
  have hpisF := pis_fields P.digest P.da R hIiv hpis hcar hl2
  -- the pool's results
  have hbld : (pick (EndDecode.inputOf i).toInput.xmss
      (sortedFirsts xmssKey (rawOf (EndDecode.inputOf i).toInput.xmss))).all xmssHintsBuild = true ∧
      (pick (EndDecode.inputOf i).toInput.sphincs
      (sortedFirsts sphincsKey (rawOf (EndDecode.inputOf i).toInput.sphincs))).all sphincsHintsBuild = true := by
    simpa only [Bool.and_eq_true] using hf.builds
  obtain ⟨ws, hws⟩ : ∃ ws, (List.range (I.children.length + rx.rawOrder.length + rs.rawOrder.length)).mapM
      (item F I rx rs pis) = some ws := by
    apply mapM_exists_idx
    intro k hk
    have hk' : k < I.children.length + rx.rawOrder.length + rs.rawOrder.length := by simpa using hk
    simp only [List.getElem_range]
    by_cases h1 : k < I.children.length
    · exact item_child P R (by omega) (hpisF k (by omega))
    · by_cases h2 : k < I.children.length + rx.rawOrder.length
      · exact item_x P.wit hdl hbld.1 L.hexX hordX (show I.children.length ≤ k by omega) h2
      · exact item_s P.wit hdl hbld.2 L.hexS hordS (show I.children.length + rx.rawOrder.length ≤ k by omega) hk'
  have witF := witc_fields (c := c) (i := i) P.witC R hws hpisF
  have hwsl : ws.length = I.children.length + rx.rawOrder.length + rs.rawOrder.length := by
    have := (mapM_forall₂ hws).length_eq
    simpa using this.symm
  -- the DA digests
  have hdas : I.children.mapM (fun c => F.daDigest c.da) =
      some (I.children.map fun c => digestBytes (daDigest (c.da.map digestOfBytes))) := by
    rw [P.da]
    exact mapM_some (fun c : X86.Pilot.NodeAggModel.ChildV => digestBytes (daDigest (c.da.map digestOfBytes))) _
  have hguard : RunGuards I rx rs ((I.children.findIdx? (·.da.isSome)).getD I.children.length) := by
    refine ⟨fun ⟨h1, h2, h3⟩ => hf.publishes ?_, fun j hj => ?_, fun j hj => ?_⟩
    · have sx := signers_eq P.plan xmssKey X86Bridge.Plan.xmssKey_injective L.nX hrX'
      have ss := signers_eq P.plan sphincsKey X86Bridge.Plan.sphincsKey_injective L.nS hrS'
      rw [sx, List.isEmpty_map] at h1
      rw [ss, List.isEmpty_map] at h2
      have h3' : (((EndDecode.inputOf i).toInput.children.find? fun x => x.1.daCommitment.isSome).bind
          fun a => a.1.daCommitment).isNone = true := by
        rw [← daRoot_formal R]
        have h3'' : (daRootOf I).isNone = true := h3
        cases hr : daRootOf I with
        | none => rfl
        | some r => rw [hr] at h3''; simp at h3''
      simp only [Bool.and_eq_true]
      exact ⟨⟨h1, h2⟩, h3'⟩
    · rw [hordX] at hj
      have : j < i.xmss.length := by
        simpa [rawOf, EndDecode.inputOf, Decode.InputW.toInput] using
          sortedFirsts_lt xmssKey (rawOf (EndDecode.inputOf i).toInput.xmss) hj
      show j < (i.xmss.map xElem).length
      rw [List.length_map]
      exact this
    · rw [hordS] at hj
      have : j < i.sphincs.length := by
        simpa [rawOf, EndDecode.inputOf, Decode.InputW.toInput] using
          sortedFirsts_lt sphincsKey (rawOf (EndDecode.inputOf i).toInput.sphincs) hj
      show j < (i.sphincs.map sElem).length
      rw [List.length_map]
      exact this
  have hrate : 1 ≤ I.rate ∧ I.rate ≤ 4 := ⟨hf.rate.1, hf.rate.2⟩
  have hnch : I.children.length ≤ 16 := by
    have := hf.nch
    rw [hlc2]
    exact this
  have hpoints : ∀ c' ∈ I.children, c'.point.length = X86.Pilot.NodeAggModel.vars I := fun c' hc' => by
    rw [hvars]
    exact hpts c' hc'
  have hsort := (sorted_children_iff R).mpr hf.sorted
  by_cases hn : I.children = []
  · have hc0 : chs = [] := by
      have : chs.length = 0 := by rw [hlc1, ← hlc2, hn]; rfl
      exact List.length_eq_zero_iff.mp this
    have hdef := defer_leaf (i := i) gf (hleaf hc0)
    have hdig := digest_fields gf hdl hf P R L.nX L.nS hrX hrS hdef
    exact ⟨rx, rs, csums, carried, pis, ws, _, [], _, leafOf I, _,
      ⟨hrate, hnch, hpoints, hsort, hrX, hrS, hcs, hcl, hpis, hws, hdas, rfl, fun h => absurd hn h,
        fun _ => ⟨rfl, rfl⟩, hdig⟩, hguard⟩
  · have hchne : chs ≠ [] := fun h => hn (List.length_eq_zero_iff.mp (by rw [hlc2, ← hlc1, h]; rfl))
    obtain ⟨fsums, fresh, e1, e2⟩ := sums_ex P.sums (fun w : List X86.Model.V × List X86.Pilot.ADCallees.Strm => w.1)
      (ws.take I.children.length) (by
        intro a ha
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
        simp only [List.length_take] at hk
        have hkc : k < chs.length := by omega
        have := (witF k hkc).2.1
        rw [List.getD_eq_getElem _ _ (by omega)] at this
        simpa [List.getElem_take] using this)
    have hfs : ((ws.take I.children.length).mapM fun w => F.sums I.table w.1) = some fsums := by
      rw [hItab]
      exact e1
    obtain ⟨shape, dims⟩ := shape_core gf P R hpts hcs hcl hpis hws hfs e2 hchne hnch
    obtain ⟨bh, defer, hb⟩ := batch_some P.batch shape dims (hbat hchne)
    obtain ⟨-, hdp, hdv⟩ := batch_of P.batch shape dims hb (hbat hchne)
    have hdef := defer_batch (s := node.statement) rfl hdp hdv
    have hdig := digest_fields gf hdl hf P R L.nX L.nS hrX hrS hdef
    exact ⟨rx, rs, csums, carried, pis, ws, _, bh, _, defer, _,
      ⟨hrate, hnch, hpoints, hsort, hrX, hrS, hcs, hcl, hpis, hws, hdas, rfl,
        fun _ => ⟨fsums, fresh, hfs, e2, by rw [hItab]; exact hb⟩, fun h => absurd h hn, hdig⟩, hguard⟩

end X86Bridge.Wit

end
