module

public import X86Bridge.WitRelAggOf

/-!
# `run` returning gives `aggregate` returning

`agg_of_trace`: given a trace of the node model's values with its checks, and that the children are accepted by
`formal/`'s `childOf` (`ChildrenVerified`), `aggregate` returns a node: the model's
checks are `aggregate`'s (`sorted_children_iff`, the plan's signers), the signer tasks that returned built their hints
(`builds_x`, `builds_s`), and the batching that returned has the shape, so `formal/`'s returns too.
-/

@[expose] public section

namespace X86Bridge.Wit

open X86 LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.FvEntry LeanVM.Node
open LeanVM.Protocol.Verifier LeanVM.Guest.Prover
open X86.Pilot.NodeAggModel (Fns In Region Defer ChildV item kbc cSums cClaims cPis leafOf)
open X86.Pilot.FvPModel (nodeIn xElem sElem progOf proofV)
open X86Bridge.BatchAD (vE vE_zero)

/-- **The raw leanXMSS signers that returned built their hints.** -/
theorem builds_x {hHost : XHost} {F : Fns} {c : X86.Pilot.FvPModel.CompiledV} {i : X86.Pilot.FvPModel.InputW}
    (hp : WitPin hHost F) (hdl : Decode.DecLens (EndDecode.inputOf i))
    (hex : ∀ s ∈ i.xmss, ∃ p : MachineData × BitVec 64, X86.Code.ImageLoaded p.1 ∧ Mapped p.1.dmem p.2 2468 ∧
      X86.Pilot.ADCallees.bytesAt p.1.dmem p.2 2468 = xElem s)
    {rx rs : Region} {pis : List (List X86.Model.V)}
    {ws : List (List X86.Model.V × List X86.Pilot.ADCallees.Strm)}
    (hws : (List.range ((nodeIn (progOf c) i).children.length + rx.rawOrder.length + rs.rawOrder.length)).mapM
      (item F (nodeIn (progOf c) i) rx rs pis) = some ws)
    (hord : rx.rawOrder = sortedFirsts xmssKey (rawOf (EndDecode.inputOf i).toInput.xmss)) :
    (pick (EndDecode.inputOf i).toInput.xmss
      (sortedFirsts xmssKey (rawOf (EndDecode.inputOf i).toInput.xmss))).all xmssHintsBuild = true := by
  rw [List.all_eq_true]
  intro x hx
  unfold pick at hx
  obtain ⟨j, hj, hjx⟩ := List.mem_filterMap.mp hx
  rw [← hord] at hj
  obtain ⟨idx, hidx, hjd⟩ := List.mem_iff_getElem.mp hj
  have h2 := mapM_forall₂ hws
  have hlen := h2.length_eq
  simp only [List.length_range] at hlen
  have a := (List.forall₂_iff_get.mp h2).2 ((nodeIn (progOf c) i).children.length + idx)
    (by simp only [List.length_range]; omega) (by omega)
  simp only [List.get_eq_getElem, List.getElem_range] at a
  unfold item at a
  have hc1 : ¬ (nodeIn (progOf c) i).children.length + idx < (nodeIn (progOf c) i).children.length := by omega
  have hc2 : (nodeIn (progOf c) i).children.length + idx <
      (nodeIn (progOf c) i).children.length + rx.rawOrder.length := by omega
  simp only [hc1, hc2, ↓reduceIte, Nat.add_sub_cancel_left, Option.map_eq_some_iff] at a
  obtain ⟨hs, hw, -⟩ := a
  rw [List.getD_eq_getElem _ _ hidx, hjd] at hw
  have hjl : j < i.xmss.length := by
    have := sortedFirsts_lt xmssKey (rawOf (EndDecode.inputOf i).toInput.xmss) (hord ▸ hj)
    simpa [rawOf, EndDecode.inputOf, Decode.InputW.toInput] using this
  have hel : (nodeIn (progOf c) i).xmssEl.getD j [] = xElem (i.xmss.getD j ([], [], [])) :=
    getD_map_lt i.xmss xElem [] ([], [], []) hjl
  rw [hel] at hw
  have hs0 : i.xmss.getD j ([], [], []) ∈ i.xmss := by
    rw [List.getD_eq_getElem _ _ hjl]
    exact List.getElem_mem _
  obtain ⟨h1, h2', h3⟩ := hdl.xmss _ hs0
  have hb := (sigX_of hp h1 h2' h3 (hex _ hs0) hw).1
  have hjx' : (i.xmss.map Decode.toXmss)[j]? = some x := hjx
  rw [List.getElem?_map, List.getElem?_eq_getElem hjl] at hjx'
  have hxe : x = xSigner (i.xmss.getD j ([], [], [])) := by
    rw [List.getD_eq_getElem _ _ hjl]
    exact (Option.some.inj hjx').symm
  rw [hxe]
  exact hb

/-- **The raw leanSPHINCS signers that returned built their hints.** -/
theorem builds_s {hHost : XHost} {F : Fns} {c : X86.Pilot.FvPModel.CompiledV} {i : X86.Pilot.FvPModel.InputW}
    (hp : WitPin hHost F) (hdl : Decode.DecLens (EndDecode.inputOf i))
    (hex : ∀ s ∈ i.sphincs, ∃ p : MachineData × BitVec 64, X86.Code.ImageLoaded p.1 ∧ Mapped p.1.dmem p.2 7804 ∧
      X86.Pilot.ADCallees.bytesAt p.1.dmem p.2 7804 = sElem s)
    {rx rs : Region} {pis : List (List X86.Model.V)}
    {ws : List (List X86.Model.V × List X86.Pilot.ADCallees.Strm)}
    (hws : (List.range ((nodeIn (progOf c) i).children.length + rx.rawOrder.length + rs.rawOrder.length)).mapM
      (item F (nodeIn (progOf c) i) rx rs pis) = some ws)
    (hord : rs.rawOrder = sortedFirsts sphincsKey (rawOf (EndDecode.inputOf i).toInput.sphincs)) :
    (pick (EndDecode.inputOf i).toInput.sphincs
      (sortedFirsts sphincsKey (rawOf (EndDecode.inputOf i).toInput.sphincs))).all sphincsHintsBuild = true := by
  rw [List.all_eq_true]
  intro x hx
  unfold pick at hx
  obtain ⟨j, hj, hjx⟩ := List.mem_filterMap.mp hx
  rw [← hord] at hj
  obtain ⟨idx, hidx, hjd⟩ := List.mem_iff_getElem.mp hj
  have h2 := mapM_forall₂ hws
  have hlen := h2.length_eq
  simp only [List.length_range] at hlen
  have a := (List.forall₂_iff_get.mp h2).2
    ((nodeIn (progOf c) i).children.length + rx.rawOrder.length + idx)
    (by simp only [List.length_range]; omega) (by omega)
  simp only [List.get_eq_getElem, List.getElem_range] at a
  unfold item at a
  have hc1 : ¬ (nodeIn (progOf c) i).children.length + rx.rawOrder.length + idx <
      (nodeIn (progOf c) i).children.length := by omega
  have hc2 : ¬ (nodeIn (progOf c) i).children.length + rx.rawOrder.length + idx <
      (nodeIn (progOf c) i).children.length + rx.rawOrder.length := by omega
  simp only [hc1, hc2, ↓reduceIte, Option.map_eq_some_iff] at a
  obtain ⟨hs, hw, -⟩ := a
  rw [show (nodeIn (progOf c) i).children.length + rx.rawOrder.length + idx -
    (nodeIn (progOf c) i).children.length - rx.rawOrder.length = idx by omega,
    List.getD_eq_getElem _ _ hidx, hjd] at hw
  have hjl : j < i.sphincs.length := by
    have := sortedFirsts_lt sphincsKey (rawOf (EndDecode.inputOf i).toInput.sphincs) (hord ▸ hj)
    simpa [rawOf, EndDecode.inputOf, Decode.InputW.toInput] using this
  have hel : (nodeIn (progOf c) i).sphincsEl.getD j [] = sElem (i.sphincs.getD j ([], [], [])) :=
    getD_map_lt i.sphincs sElem [] ([], [], []) hjl
  rw [hel] at hw
  have hs0 : i.sphincs.getD j ([], [], []) ∈ i.sphincs := by
    rw [List.getD_eq_getElem _ _ hjl]
    exact List.getElem_mem _
  obtain ⟨h1, h2', h3⟩ := hdl.sphincs _ hs0
  have hb := (sigS_of hp h1 h2' h3 (hex _ hs0) hw).1
  have hjx' : (i.sphincs.map Decode.toSphincs)[j]? = some x := hjx
  rw [List.getElem?_map, List.getElem?_eq_getElem hjl] at hjx'
  have hxe : x = sSigner (i.sphincs.getD j ([], [], [])) := by
    rw [List.getD_eq_getElem _ _ hjl]
    exact (Option.some.inj hjx').symm
  rw [hxe]
  exact hb

/-- **The input's limits that need no node**: the plan's claim lists fit `u64`, and a memory with the image holds each
signer's element. -/
structure InputLimits {hHost : XHost} (i : X86.Pilot.FvPModel.InputW) (d : Input) : Prop where
  nX : (X86.Pilot.PBModel.allOf ((rawOf d.xmss).map xmssKey)
    ((d.children.map (·.1.leanXmss)).map (List.map xmssKey))).length < X86.Pilot.PBModel.umax
  nS : (X86.Pilot.PBModel.allOf ((rawOf d.sphincs).map sphincsKey)
    ((d.children.map (·.1.leanSphincs)).map (List.map sphincsKey))).length < X86.Pilot.PBModel.umax
  hexX : ∀ s ∈ i.xmss, ∃ p : MachineData × BitVec 64, X86.Code.ImageLoaded p.1 ∧ Mapped p.1.dmem p.2 2468 ∧
    X86.Pilot.ADCallees.bytesAt p.1.dmem p.2 2468 = xElem s
  hexS : ∀ s ∈ i.sphincs, ∃ p : MachineData × BitVec 64, X86.Code.ImageLoaded p.1 ∧ Mapped p.1.dmem p.2 7804 ∧
    X86.Pilot.ADCallees.bytesAt p.1.dmem p.2 7804 = sElem s

/-- **`aggregate` returns where `run` does** (the children being accepted): the model's checks are `aggregate`'s. -/
theorem agg_of_trace {hHost : XHost} {F : Fns} {c : X86.Pilot.FvPModel.CompiledV} {i : X86.Pilot.FvPModel.InputW}
    {table : Array K} {seed : Digest} (gf : GFacts c table seed)
    (hdl : Decode.DecLens (EndDecode.inputOf i))
    (P : NodePins hHost F table seed (progOf c).nTable (progOf c).iv (kbc (nodeIn (progOf c) i)))
    (L : InputLimits (hHost := hHost) i (EndDecode.inputOf i).toInput)
    {chs : List (Child × Array E × Array E)}
    (hchs : firstError ((EndDecode.inputOf i).toInput.children.map (childOf table.toList table seed)) = .ok chs)
    {rx rs : Region} {csums : List (List X86.Model.V)} {carried : List Defer} {pis : List (List X86.Model.V)}
    {ws : List (List X86.Model.V × List X86.Pilot.ADCallees.Strm)} {das : List (List UInt8)}
    {bh : List X86.Pilot.ADCallees.Strm} {pick' : ℕ} {defer : Defer} {pi : List X86.Model.V}
    (ht : RunTrace F (nodeIn (progOf c) i) rx rs csums carried pis ws das bh pick' defer pi)
    (hg : RunGuards (nodeIn (progOf c) i) rx rs pick') :
    ∃ node, aggregate table.toList table seed (EndDecode.inputOf i).toInput = .ok node := by
  have hfa := firstError_forall₂ hchs
  have R := chRel_of (c := c) hdl hfa
  set I := nodeIn (progOf c) i with hI
  have hItab : I.table = table.toList.map (·.toBitVec) := gf.tab
  obtain ⟨hlc1, hlc2⟩ := chs_length R
  have hpts := pts_of_chRel R
  have hrX' : F.plan ((rawOf (EndDecode.inputOf i).toInput.xmss).map xmssKey)
      (((EndDecode.inputOf i).toInput.children.map (·.1.leanXmss)).map (List.map xmssKey)) =
      some rx := by
    have := ht.planX
    rwa [hI, nodeIn_xmss hdl.xmss, nodeIn_childX fun ch hch p hp =>
      hdl.childX (EndDecode.childOf ch) (List.mem_map_of_mem hch) p hp] at this
  have hrS' : F.plan ((rawOf (EndDecode.inputOf i).toInput.sphincs).map sphincsKey)
      (((EndDecode.inputOf i).toInput.children.map (·.1.leanSphincs)).map (List.map sphincsKey)) =
      some rs := by
    have := ht.planS
    rwa [hI, nodeIn_sphincs hdl.sphincs, nodeIn_childS fun ch hch p hp =>
      hdl.childS (EndDecode.childOf ch) (List.mem_map_of_mem hch) p hp] at this
  have hordX := rawOrder_eq P.plan xmssKey X86Bridge.Plan.xmssKey_injective L.nX hrX'
  have hordS := rawOrder_eq P.plan sphincsKey X86Bridge.Plan.sphincsKey_injective L.nS hrS'
  have sx := signers_eq P.plan xmssKey X86Bridge.Plan.xmssKey_injective L.nX hrX'
  have ss := signers_eq P.plan sphincsKey X86Bridge.Plan.sphincsKey_injective L.nS hrS'
  have hpk := ht.pickEq
  subst hpk
  refine aggregate_of (chs := chs) ⟨ht.rate.1, ht.rate.2⟩ (by rw [← hlc2]; exact ht.nChildren)
    ((sorted_children_iff R).mp ht.sortedCh) ?_ hchs ?_ ?_
  · intro h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    apply hg.publishes
    refine ⟨?_, ?_, ?_⟩
    · rw [sx, List.isEmpty_map]
      exact h1
    · rw [ss, List.isEmpty_map]
      exact h2
    · have h3' := h3
      rw [← daRoot_formal R] at h3'
      show (daRootOf I).isNone = true
      cases hr : daRootOf I with
      | none => rfl
      | some r => rw [hr] at h3'; simp at h3'
  · simp only [Bool.and_eq_true]
    exact ⟨builds_x P.wit hdl L.hexX ht.wsEq hordX, builds_s P.wit hdl L.hexS ht.wsEq hordS⟩
  · intro hchne
    have hne : I.children ≠ [] := fun h => hchne (List.length_eq_zero_iff.mp (by rw [hlc1, ← hlc2, h]; rfl))
    obtain ⟨fsums, fresh, hfs, hfr, hb⟩ := ht.batch hne
    obtain ⟨shape, dims⟩ := shape_core gf P R hpts ht.csumsEq ht.carriedEq ht.pisEq ht.wsEq hfs hfr hchne
      ht.nChildren
    rw [hItab] at hb
    exact batch_agg_some P.batch shape dims hb

end X86Bridge.Wit

end
