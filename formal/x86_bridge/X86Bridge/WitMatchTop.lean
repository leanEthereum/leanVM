module

public import X86Bridge.WitMatchAll
public import X86Bridge.PinBatchDims

/-!
# `hints_honest`
-/

@[expose] public section

namespace X86Bridge.Wit

open X86 LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.FvEntry LeanVM.Node
open LeanVM.Protocol.Verifier LeanVM.Guest.Prover
open X86.Pilot.NodeAggModel (Fns In Region Defer item kbc)
open X86.Pilot.FvPModel (nodeIn xElem sElem progOf)
open X86Bridge.BatchAD (vE)

/-- A scheme's raw signers' picked claims: the signatures' claims are `pick` of the raw claims. -/
theorem sigs_claims {α β γ : Type} (xs : List (α × β × γ)) (order : List ℕ) :
    ((pick xs order).map fun x => ((x.1, x.2.1), x.2.2)).map (·.1) = pick (rawOf xs) order := by
  rw [rawOf, pick_map_fun, List.map_map]
  rfl

theorem hints_honest {hHost : XHost} {F : Fns} {c : X86.Pilot.FvPModel.CompiledV}
    {i : X86.Pilot.FvPModel.InputW} {table : Array K} {seed : Digest} {node : Node}
    (hiv : (progOf c).iv = digestBytes seed) (htab : (progOf c).table = table.toList.map (·.toBitVec))
    (hnT : (progOf c).nTable = table.size) (h0 : 0 < table.size) (hdim : TableDims table)
    (hdl : Decode.DecLens (EndDecode.inputOf i))
    (hagg : aggregate table.toList table seed (EndDecode.inputOf i).toInput = .ok node)
    (P : NodePins hHost F table seed (progOf c).nTable (progOf c).iv (kbc (nodeIn (progOf c) i)))
    (L : NodeLimits (hHost := hHost) i (EndDecode.inputOf i).toInput node.statement node.witness)
    {rx rs : Region} {csums : List (List X86.Model.V)} {carried : List Defer} {pis : List (List X86.Model.V)}
    {ws : List (List X86.Model.V × List X86.Pilot.ADCallees.Strm)} {das : List (List UInt8)}
    {bh : List X86.Pilot.ADCallees.Strm} {pick' : ℕ} {defer : Defer} {pi : List X86.Model.V}
    (ht : RunTrace F (nodeIn (progOf c) i) rx rs csums carried pis ws das bh pick' defer pi) :
    strmE (allHints F (nodeIn (progOf c) i) rx rs
        ((ws.drop (nodeIn (progOf c) i).children.length).map (·.2)) carried das
        ((ws.take (nodeIn (progOf c) i).children.length).map (·.2)) bh pick') =
      (LeanVM.Guest.guestStreams table.toList seed node.statement node.witness).map
        fun p => (X86.Pilot.NewCall0XModel.nm p.1, p.2) := by
  have hf := aggregate_ok hagg
  obtain ⟨chs, hfa, hwc, hcx, hcsph, hcd, hwd, hleaf, hbat⟩ := children_facts hf
  have R := chRel_of (c := c) hdl hfa
  set I := nodeIn (progOf c) i with hI
  have hItab : I.table = table.toList.map (·.toBitVec) := htab
  have hIiv : I.iv = digestBytes seed := hiv
  obtain ⟨hlc1, hlc2⟩ := chs_length R
  have hpts : ∀ c' ∈ I.children, c'.point.length = Nat.log2 table.size := fun c' hc' => by
    rw [ht.points c' hc']
    show Nat.log2 (progOf c).nTable = _
    rw [hnT]
  obtain ⟨hl1, hl2, hcf⟩ := carried_facts P.sums hItab hpts ht.csumsEq ht.carriedEq
  have hcar : ∀ k (hk : k < I.children.length), ∃ v, carried.getD k ([], 0) = (I.children[k].point, v) ∧
      vE v = (Batch.claimFromSums (I.children[k].point.map vE)
        (Batch.bytecodeSums table (I.children[k].point.map vE))).bytecodeValue := fun k hk => by
    obtain ⟨v, a, -, b⟩ := hcf k hk
    exact ⟨v, a, b⟩
  have hpisF := pis_fields P.digest P.da R hIiv ht.pisEq hcar hl2
  have witF := witc_fields (c := c) (i := i) P.witC R ht.wsEq hpisF
  -- the regions
  have hrX : F.plan ((rawOf (EndDecode.inputOf i).toInput.xmss).map xmssKey)
      (((EndDecode.inputOf i).toInput.children.map (·.1.leanXmss)).map (List.map xmssKey)) = some rx := by
    have := ht.planX
    rwa [nodeIn_xmss hdl.xmss, nodeIn_childX fun ch hch p hp =>
      hdl.childX (EndDecode.childOf ch) (List.mem_map_of_mem hch) p hp] at this
  have hrS : F.plan ((rawOf (EndDecode.inputOf i).toInput.sphincs).map sphincsKey)
      (((EndDecode.inputOf i).toInput.children.map (·.1.leanSphincs)).map (List.map sphincsKey)) = some rs := by
    have := ht.planS
    rwa [nodeIn_sphincs hdl.sphincs, nodeIn_childS fun ch hch p hp =>
      hdl.childS (EndDecode.childOf ch) (List.mem_map_of_mem hch) p hp] at this
  have hsX : node.witness.xmssSignatures.map (·.1) =
      pick (rawOf (EndDecode.inputOf i).toInput.xmss)
        (sortedFirsts xmssKey (rawOf (EndDecode.inputOf i).toInput.xmss)) := by
    rw [hf.sigX]
    exact sigs_claims _ _
  have hsS : node.witness.sphincsSignatures.map (·.1) =
      pick (rawOf (EndDecode.inputOf i).toInput.sphincs)
        (sortedFirsts sphincsKey (rawOf (EndDecode.inputOf i).toInput.sphincs)) := by
    rw [hf.sigS]
    exact sigs_claims _ _
  have rmX := region_match P.plan xmssKey X86Bridge.Plan.xmssKey_injective xCellsF xCells_eq L.nX hrX hf.statementX
    hsX (nsig := node.witness.xmssSignatures.length) (by simp)
  have rmS := region_match P.plan sphincsKey X86Bridge.Plan.sphincsKey_injective sCellsF sCells_eq L.nS hrS
    hf.statementS hsS (nsig := node.witness.sphincsSignatures.length) (by simp)
  have hlensX : I.children.map (·.xmss.length) = node.witness.children.map (·.statement.claims.xmss.length) := by
    calc I.children.map (·.xmss.length) = (I.children.map (·.xmss)).map List.length := by rw [List.map_map]; rfl
      _ = ((EndDecode.inputOf i).toInput.children.map (·.1.leanXmss)).map List.length := by
        rw [R.xmss]
        simp only [List.map_map]
        exact List.map_congr_left fun x _ => by simp [Function.comp_def]
      _ = (node.witness.children.map (·.statement.claims.xmss)).map List.length := by rw [hcx]
      _ = _ := by rw [List.map_map]; rfl
  have hlensS : I.children.map (·.sphincs.length) =
      node.witness.children.map (·.statement.claims.sphincs.length) := by
    calc I.children.map (·.sphincs.length) = (I.children.map (·.sphincs)).map List.length := by
          rw [List.map_map]; rfl
      _ = ((EndDecode.inputOf i).toInput.children.map (·.1.leanSphincs)).map List.length := by
        rw [R.sph]
        simp only [List.map_map]
        exact List.map_congr_left fun x _ => by simp [Function.comp_def]
      _ = (node.witness.children.map (·.statement.claims.sphincs)).map List.length := by rw [hcsph]
      _ = _ := by rw [List.map_map]; rfl
  have hcd' : node.witness.children.map (·.statement.claims.daDigest) =
      ((EndDecode.inputOf i).toInput.children.map (·.1.daCommitment)).map daDigest := by
    rw [hcd, List.map_map]
    rfl
  have hm : Match F I rx rs
      (node.witness.xmssSignatures.map (fun c => xmssHints c.1.1 c.1.2 c.2) ++
        node.witness.sphincsSignatures.map (fun c => sphincsHints c.1.1 c.1.2 c.2)) carried das
      (node.witness.children.map (LeanVM.Guest.Prover.childHints table.toList))
      (if node.witness.children = [] then [] else batchPushes node.witness.batchingHints) pick' table.toList seed
      node.statement node.witness :=
    { count := P.count
      small := L.small
      iv := iv_of hIiv
      xSigners := rmX.1
      sSigners := rmS.1
      xDups := by unfold xPlan; rw [hcx]; exact rmX.2.1
      sDups := by unfold sPlan; rw [hcsph]; exact rmS.2.1
      xRaw := rmX.2.2.1
      sRaw := rmS.2.2.1
      xSlots := by unfold xPlan; rw [hcx]; exact rmX.2.2.2
      sSlots := by unfold sPlan; rw [hcsph]; exact rmS.2.2.2
      xLens := hlensX
      sLens := hlensS
      sigs := rfl
      defer := defer_fields P.dcells P.sums hItab hpts ht.csumsEq ht.carriedEq hwd R.pt
      da := da_fields P.da ht.dasEq hcd' R.da
      child := fun k hk => by
        rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map]
      noMatrix := hf.noMatrix
      leaf := fun hnil => by
        have hc : chs = [] := by
          rw [hnil] at hwc
          exact List.map_eq_nil_iff.mp hwc.symm
        rw [hleaf hc]
        exact leaf_of hItab h0 _
      batch := fun h => by simp [h]
      pick := ht.pickEq.trans (pick_field hf.noMatrix hcd (children_rooted hf) hf.statementDa R.da) }
  -- the signers' streams
  have hordX := rawOrder_eq P.plan xmssKey X86Bridge.Plan.xmssKey_injective L.nX hrX
  have hordS := rawOrder_eq P.plan sphincsKey X86Bridge.Plan.sphincsKey_injective L.nS hrS
  have hX' : node.witness.xmssSignatures.map (fun c => xmssHints c.1.1 c.1.2 c.2) =
      (pick (i.xmss.map Decode.toXmss) rx.rawOrder).map (fun x => xmssHints x.1 x.2.1 x.2.2) := by
    rw [hf.sigX, hordX, List.map_map]
    rfl
  have hS' : node.witness.sphincsSignatures.map (fun c => sphincsHints c.1.1 c.1.2 c.2) =
      (pick (i.sphincs.map Decode.toSphincs) rs.rawOrder).map (fun x => sphincsHints x.1 x.2.1 x.2.2) := by
    rw [hf.sigS, hordS, List.map_map]
    rfl
  have lX : (node.witness.xmssSignatures.map (fun c => xmssHints c.1.1 c.1.2 c.2)).length = rx.rawOrder.length := by
    rw [List.length_map]
    exact rmX.2.2.1.symm
  have hsigl : (node.witness.xmssSignatures.map (fun c => xmssHints c.1.1 c.1.2 c.2) ++
      node.witness.sphincsSignatures.map (fun c => sphincsHints c.1.1 c.1.2 c.2)).length =
      rx.rawOrder.length + rs.rawOrder.length := by
    simp only [List.length_append, List.length_map]
    rw [rmX.2.2.1, rmS.2.2.1]
  have hoX : ∀ k ∈ rx.rawOrder, k < i.xmss.length := fun k hk => by
    rw [hordX] at hk
    simpa [rawOf, EndDecode.inputOf, Decode.InputW.toInput] using sortedFirsts_lt _ _ hk
  have hoS : ∀ k ∈ rs.rawOrder, k < i.sphincs.length := fun k hk => by
    rw [hordS] at hk
    simpa [rawOf, EndDecode.inputOf, Decode.InputW.toInput] using sortedFirsts_lt _ _ hk
  have hsig := hsig_of (sigPs := node.witness.xmssSignatures.map (fun c => xmssHints c.1.1 c.1.2 c.2) ++
      node.witness.sphincsSignatures.map (fun c => sphincsHints c.1.1 c.1.2 c.2)) ht.wsEq hsigl
    (fun j hj hs hw => by
      have e := PX_of P.wit hdl.xmss L.hexX hoX hj hw
      rw [List.getD_append _ _ _ _ (by omega), hX']
      exact e)
    (fun j hj hs hw => by
      have e := PS_of P.wit hdl.sphincs L.hexS hoS hj hw
      rw [List.getD_append_right _ _ _ _ (by omega), hS']
      rw [show rx.rawOrder.length + j - (node.witness.xmssSignatures.map
        (fun c => xmssHints c.1.1 c.1.2 c.2)).length = j by omega]
      exact e)
  -- the children's streams
  have hwsl : ws.length = I.children.length + rx.rawOrder.length + rs.rawOrder.length := by
    have := (mapM_forall₂ ht.wsEq).length_eq
    simpa using this.symm
  have hv : ∀ k, strmE (((ws.take I.children.length).map (·.2)).getD k []) =
      pushStrm ((node.witness.children.map (LeanVM.Guest.Prover.childHints table.toList)).getD k []) := by
    intro k
    by_cases hk : k < chs.length
    · have hkn : k < I.children.length := by omega
      have e := (witF k hk).2.2
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_take]; omega),
        List.getD_eq_getElem _ _ (by simp [hwc, hk]), List.getElem_map, List.getElem_take]
      simp only [hwc, List.getElem_map]
      rw [List.getD_eq_getElem _ _ (by omega)] at e
      exact e
    · rw [List.getD_eq_default _ _ (by simp only [List.length_map, List.length_take]; omega),
        List.getD_eq_default _ _ (by simp [hwc]; omega)]
      rfl
  have hb : strmE bh =
      pushStrm (if node.witness.children = [] then [] else batchPushes node.witness.batchingHints) := by
    by_cases hn : node.witness.children = []
    · have hn' : I.children = [] := by
        have hc0 : chs = [] := by
          rw [hwc] at hn
          exact List.map_eq_nil_iff.mp hn
        have h2 := congrArg List.length hc0
        simp only [List.length_nil] at h2
        exact List.length_eq_zero_iff.mp (by omega)
      rw [(ht.leaf hn').2]
      simp [hn]
      rfl
    · have hne : I.children ≠ [] := fun h => hn (by
        have h2 := congrArg List.length h
        simp only [List.length_nil] at h2
        have hc0 : chs = [] := List.length_eq_zero_iff.mp (by omega)
        rw [hwc, hc0]
        rfl)
      obtain ⟨fsums, fresh, hfs, hfr, hbat1⟩ := ht.batch hne
      have hchne : chs ≠ [] := fun h => hne (List.length_eq_zero_iff.mp (by simp [h] at hlc1 hlc2; omega))
      have hwl : chs.length ≤ ws.length := by omega
      obtain ⟨hfsl, hfrl, hf', hs'⟩ := fresh_facts P.sums hItab R
        (fun k hk => ⟨(witF k hk).1, (witF k hk).2.1⟩) (by omega) hwl hfs hfr
      have hpl : pis.length = chs.length := by
        have := (mapM_forall₂ ht.pisEq).length_eq
        simp only [List.length_zip] at this
        omega
      have hco : ∀ k (hk : k < chs.length), childOf table.toList table seed
          ((EndDecode.inputOf i).toInput.children[k]'(by omega)) = .ok chs[k] := fun k hk => by
        have := (List.forall₂_iff_get.mp R.fa).2 k (by omega) hk
        simpa using this
      have hcc : ∀ k (hk : k < chs.length), (carried.getD k ([], 0)).1.map vE =
            chs[k].1.statement.deferredClaim.bytecodePoint ∧
          vE (carried.getD k ([], 0)).2 = chs[k].1.statement.deferredClaim.bytecodeValue := fun k hk => by
        have hkI : k < I.children.length := by omega
        obtain ⟨v, hc1, -, hv⟩ := hcf k hkI
        obtain ⟨-, -, -, -, -, hdc, -⟩ := childOf_ok (hco k hk)
        have ept := getElem_map_eq R.pt (by omega : k < (EndDecode.inputOf i).toInput.children.length) hkI
        rw [hc1, hdc]
        refine ⟨?_, ?_⟩
        · show List.map vE I.children[k].point = _
          exact ept.symm
        · rw [hv]
          show _ = (Batch.claimFromSums _ _).bytecodeValue
          rw [ept]
      have hcs'' : ∀ k (hk : k < chs.length), (csums.getD k []).map vE = chs[k].2.2.toList := fun k hk => by
        have hkI : k < I.children.length := by omega
        obtain ⟨v, -, hs1, -⟩ := hcf k hkI
        obtain ⟨-, -, -, -, hss, -, -⟩ := childOf_ok (hco k hk)
        have ept := getElem_map_eq R.pt (by omega : k < (EndDecode.inputOf i).toInput.children.length) hkI
        rw [hs1, hss, ept]
      have shape := batch_shape (seed := seed) hpl hpisF hfrl (by omega) hf' hcc hfsl (by omega) hs' hcs''
      have dims := Pin.batch_dims_chs (seed := seed) hdim hchne (by have := ht.nChildren; omega)
        (fun k hk => ⟨_, hco k hk⟩) hfrl (by omega) hfsl (by omega) (fun k hk => ⟨_, (witF k hk).1, (witF k hk).2.1⟩)
        (fun k hk => (hf' k hk).1) (fun k hk => (hcc k hk).1) hs' hcs''
      rw [hItab] at hbat1
      obtain ⟨hA, -, -⟩ := batch_of P.batch shape dims hbat1 (hbat hchne)
      rw [ite_neg' _ _ hn]
      exact hA
  exact allHints_honest hm hsig hv hb

/-- **A successful `run` proves with `guestStreams`**: if the node model's `run` returns `o` on the input read from `i`
and `formal/`'s `aggregate` returns `node` on it, then `run` applied `F.prove` to some hints and statement digest
(`run_hints`) whose hints, read as `E`, are `formal/`'s witness streams on `node`'s statement and witness. -/
theorem run_streams {hHost : XHost} {F : Fns} {G : X86.Pilot.NodeAggModel.Guest} {c : X86.Pilot.FvPModel.CompiledV}
    {i : X86.Pilot.FvPModel.InputW} {table : Array K} {seed : Digest} {node : Node}
    {o : X86.Pilot.NodeAggModel.Out}
    (hiv : (progOf c).iv = digestBytes seed) (htab : (progOf c).table = table.toList.map (·.toBitVec))
    (hnT : (progOf c).nTable = table.size) (h0 : 0 < table.size) (hdim : TableDims table)
    (hdl : Decode.DecLens (EndDecode.inputOf i))
    (hagg : aggregate table.toList table seed (EndDecode.inputOf i).toInput = .ok node)
    (P : NodePins hHost F table seed (progOf c).nTable (progOf c).iv (kbc (nodeIn (progOf c) i)))
    (L : NodeLimits (hHost := hHost) i (EndDecode.inputOf i).toInput node.statement node.witness)
    (h : X86.Pilot.NodeAggModel.run F G (nodeIn (progOf c) i) = some o) :
    ∃ (hints : List X86.Pilot.ADCallees.Strm) (pi : List X86.Model.V),
      F.prove G hints pi (nodeIn (progOf c) i).rate = some o.proof ∧
      strmE hints = (LeanVM.Guest.guestStreams table.toList seed node.statement node.witness).map
        fun p => (X86.Pilot.NewCall0XModel.nm p.1, p.2) := by
  obtain ⟨rx, rs, csums, carried, pis, ws, das, bh, pick', defer, pi, ht, hp, -⟩ := run_hints h
  exact ⟨_, pi, hp, hints_honest hiv htab hnT h0 hdim hdl hagg P L ht⟩

end X86Bridge.Wit

end
