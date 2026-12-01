module

public import X86Bridge.WitRelE1

/-!
# Existence of the node's values from `aggregate`'s success

The pieces of `trace_of_agg`: the children's points, each child's statement digest, and the pool's results for the
children and the raw signers.
-/

@[expose] public section

namespace X86Bridge.Wit

open X86 LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.FvEntry LeanVM.Node
open LeanVM.Protocol.Verifier LeanVM.Guest.Prover
open X86.Pilot.NodeAggModel (Fns In Region Defer ChildV item kbc cSums cClaims cPis leafOf)
open X86.Pilot.FvPModel (nodeIn xElem sElem progOf proofV)
open X86Bridge.BatchAD (vE vE_zero)

/-- **The children's points** are the table's number of variables. -/
theorem pts_of_chRel {I : In} {d : Input} {table : Array K} {seed : Digest}
    {chs : List (Child × Array E × Array E)} (R : ChRel I d table seed chs) :
    ∀ c' ∈ I.children, c'.point.length = Nat.log2 table.size := by
  intro c' hc'
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc'
  obtain ⟨hl1, hl2⟩ := chs_length R
  have e := getElem_map_eq R.pt (by omega : k < d.children.length) hk
  have hco := (List.forall₂_iff_get.mp R.fa).2 k (by omega) (by omega : k < chs.length)
  simp only [List.get_eq_getElem] at hco
  have := (childOf_ok hco).1
  rw [e, List.length_map] at this
  exact this

/-- **A child's statement digest** is defined: the model's `statement_digest` of its claims, DA root and carried claim
is `formal/`'s digest of its statement, as elements. -/
theorem digest_child {hHost : XHost} {F : Fns} {c : X86.Pilot.FvPModel.CompiledV} {i : X86.Pilot.FvPModel.InputW}
    {table : Array K} {seed : Digest} (gf : GFacts c table seed)
    (P : NodePins hHost F table seed (progOf c).nTable (progOf c).iv (kbc (nodeIn (progOf c) i)))
    {chs : List (Child × Array E × Array E)}
    (R : ChRel (nodeIn (progOf c) i) (EndDecode.inputOf i).toInput table seed chs) {carried : List Defer}
    (hcar : ∀ k (hk : k < (nodeIn (progOf c) i).children.length), ∃ v,
      carried.getD k ([], 0) = ((nodeIn (progOf c) i).children[k].point, v) ∧
      vE v = (Batch.claimFromSums ((nodeIn (progOf c) i).children[k].point.map vE)
        (Batch.bytecodeSums table ((nodeIn (progOf c) i).children[k].point.map vE))).bytecodeValue)
    {k : ℕ} (hk : k < chs.length) (hkI : k < (nodeIn (progOf c) i).children.length) :
    F.digest (nodeIn (progOf c) i).iv ((nodeIn (progOf c) i).children[k]'hkI).xmss
      ((nodeIn (progOf c) i).children[k]'hkI).sphincs ((nodeIn (progOf c) i).children[k]'hkI).da
      (carried.getD k ([], 0)) =
      some (X86.Pilot.NodeAggModel.h2s (digestBytes (statementDigest seed chs[k].1.statement))) := by
  set I := nodeIn (progOf c) i with hI
  have hIiv : I.iv = digestBytes seed := gf.iv
  obtain ⟨hl1, hl2⟩ := chs_length R
  have hkd : k < (EndDecode.inputOf i).toInput.children.length := by omega
  have hco := (List.forall₂_iff_get.mp R.fa).2 k hkd hk
  simp only [List.get_eq_getElem] at hco
  obtain ⟨-, hx, hs, hdd, -, hdc, -⟩ := childOf_ok hco
  obtain ⟨v, hc, hv⟩ := hcar k hkI
  have exm := getElem_map_eq (l2 := (EndDecode.inputOf i).toInput.children)
    (g := fun c => c.1.leanXmss.map xmssKey) (by rw [R.xmss, List.map_map]; rfl) hkI hkd
  have esp := getElem_map_eq (l2 := (EndDecode.inputOf i).toInput.children)
    (g := fun c => c.1.leanSphincs.map sphincsKey) (by rw [R.sph, List.map_map]; rfl) hkI hkd
  have eda := getElem_map_eq R.da hkd hkI
  have ept := getElem_map_eq R.pt hkd hkI
  have hdaM : F.daDigest I.children[k].da =
      some (digestBytes (daDigest ((EndDecode.inputOf i).toInput.children[k].1.daCommitment))) := by
    rw [P.da, eda]
    rfl
  have key := X86Bridge.Digest.sdV_eq (daD := F.daDigest) seed chs[k].1.statement (da := I.children[k].da)
    (defer := (I.children[k].point, v)) (by rw [hdaM, hdd])
    (by
      rw [hdc, ept]
      simp only [DeferredBytecodeClaim.cells, Batch.claimFromSums, List.map_append, List.map_singleton] at hv ⊢
      rw [hv])
  rw [hx, hs] at key
  rw [P.digest, hc, hIiv, exm, esp]
  exact key

/-- **A child's pool task is defined**: `witC` returns on a child `aggregate` accepts, given its digest. -/
theorem item_child {hHost : XHost} {F : Fns} {c : X86.Pilot.FvPModel.CompiledV} {i : X86.Pilot.FvPModel.InputW}
    {table : Array K} {seed : Digest}
    (P : NodePins hHost F table seed (progOf c).nTable (progOf c).iv (kbc (nodeIn (progOf c) i)))
    {chs : List (Child × Array E × Array E)}
    (R : ChRel (nodeIn (progOf c) i) (EndDecode.inputOf i).toInput table seed chs)
    {rx rs : Region} {pis : List (List X86.Model.V)} {k : ℕ} (hk : k < chs.length)
    (hp : eV (pis.getD k []) = digestCells (statementDigest seed chs[k].1.statement)) :
    (item F (nodeIn (progOf c) i) rx rs pis k).isSome := by
  obtain ⟨hl1, hl2⟩ := chs_length R
  have hkI : k < (nodeIn (progOf c) i).children.length := by omega
  have hki : k < i.children.length := by simpa [nodeIn] using hkI
  have hco := (List.forall₂_iff_get.mp R.fa).2 k (by omega) hk
  simp only [List.get_eq_getElem] at hco
  have hd : (EndDecode.inputOf i).toInput.children[k]'(by omega) =
      ((EndDecode.claimsOf i.children[k].1).toClaims, (EndDecode.proofOf i.children[k].2).toProof) := by
    simp [EndDecode.inputOf, Decode.InputW.toInput, Decode.toChild, EndDecode.childOf]
  rw [hd] at hco
  unfold item
  simp only [hkI, ↓reduceIte]
  have hpr : (nodeIn (progOf c) i).proofs.getD k ⟨[], []⟩ = proofV i.children[k].2 := by
    simp [nodeIn, List.getD_eq_getElem?_getD, hki]
  rw [hpr]
  have hsb : SibsW (proofV i.children[k].2) := hpr ▸ R.sibs k
  obtain ⟨pt, hs, hw, -, -, -⟩ := P.witC.ret _ _ _ _ hsb hco hp
  show (F.witC (progOf c).nTable (progOf c).iv (kbc (nodeIn (progOf c) i)) (pis.getD k [])
    (proofV i.children[k].2)).isSome = true
  rw [hw]
  rfl

theorem all_pick {α : Type} (P : α → Bool) (xs : List α) (order : List ℕ) (h : (pick xs order).all P = true)
    {j : ℕ} (hj : j ∈ order) (hjl : j < xs.length) : P xs[j] = true := by
  have hm : xs[j] ∈ pick xs order := by
    unfold pick
    exact List.mem_filterMap.mpr ⟨j, hj, by simp [hjl]⟩
  exact List.all_eq_true.mp h _ hm

/-- **A raw leanXMSS signer's pool task is defined** where `aggregate` built its hints. -/
theorem item_x {hHost : XHost} {F : Fns} {c : X86.Pilot.FvPModel.CompiledV} {i : X86.Pilot.FvPModel.InputW}
    (hp : WitPin hHost F)
    (hdl : Decode.DecLens (EndDecode.inputOf i))
    (hb : (pick (EndDecode.inputOf i).toInput.xmss
      (sortedFirsts xmssKey (rawOf (EndDecode.inputOf i).toInput.xmss))).all xmssHintsBuild = true)
    (hex : ∀ s ∈ i.xmss, ∃ p : MachineData × BitVec 64, X86.Code.ImageLoaded p.1 ∧ Mapped p.1.dmem p.2 2468 ∧
      X86.Pilot.ADCallees.bytesAt p.1.dmem p.2 2468 = xElem s)
    {rx rs : Region} {pis : List (List X86.Model.V)}
    (hord : rx.rawOrder = sortedFirsts xmssKey (rawOf (EndDecode.inputOf i).toInput.xmss)) {k : ℕ}
    (hk1 : (nodeIn (progOf c) i).children.length ≤ k)
    (hk2 : k < (nodeIn (progOf c) i).children.length + rx.rawOrder.length) :
    (item F (nodeIn (progOf c) i) rx rs pis k).isSome := by
  have hc1 : ¬ k < (nodeIn (progOf c) i).children.length := by omega
  unfold item
  simp only [hc1, hk2, ↓reduceIte]
  have hjm : rx.rawOrder.getD (k - (nodeIn (progOf c) i).children.length) 0 ∈ rx.rawOrder := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  set j := rx.rawOrder.getD (k - (nodeIn (progOf c) i).children.length) 0 with hjdef
  have hjl : j < i.xmss.length := by
    have := sortedFirsts_lt xmssKey (rawOf (EndDecode.inputOf i).toInput.xmss) (hord ▸ hjm)
    simpa [rawOf, EndDecode.inputOf, Decode.InputW.toInput] using this
  have hs0 : i.xmss.getD j ([], [], []) ∈ i.xmss := by
    rw [List.getD_eq_getElem _ _ hjl]
    exact List.getElem_mem _
  obtain ⟨h1, h2, h3⟩ := hdl.xmss _ hs0
  have hbj := all_pick _ _ _ hb (hord ▸ hjm) (by simpa [EndDecode.inputOf, Decode.InputW.toInput] using hjl)
  have hbs : xmssHintsBuild (xSigner (i.xmss.getD j ([], [], []))) = true := by
    rw [List.getD_eq_getElem _ _ hjl]
    simpa [EndDecode.inputOf, Decode.InputW.toInput, xSigner, Decode.toXmss] using hbj
  have hel : (nodeIn (progOf c) i).xmssEl.getD j [] = xElem (i.xmss.getD j ([], [], [])) :=
    getD_map_lt i.xmss xElem [] ([], [], []) hjl
  obtain ⟨hs, hw⟩ := witX_some hp h1 h2 h3 (hex _ hs0) hbs
  rw [hel, hw]
  rfl

/-- **A raw leanSPHINCS signer's pool task is defined** where `aggregate` built its hints. -/
theorem item_s {hHost : XHost} {F : Fns} {c : X86.Pilot.FvPModel.CompiledV} {i : X86.Pilot.FvPModel.InputW}
    (hp : WitPin hHost F)
    (hdl : Decode.DecLens (EndDecode.inputOf i))
    (hb : (pick (EndDecode.inputOf i).toInput.sphincs
      (sortedFirsts sphincsKey (rawOf (EndDecode.inputOf i).toInput.sphincs))).all sphincsHintsBuild = true)
    (hex : ∀ s ∈ i.sphincs, ∃ p : MachineData × BitVec 64, X86.Code.ImageLoaded p.1 ∧ Mapped p.1.dmem p.2 7804 ∧
      X86.Pilot.ADCallees.bytesAt p.1.dmem p.2 7804 = sElem s)
    {rx rs : Region} {pis : List (List X86.Model.V)}
    (hord : rs.rawOrder = sortedFirsts sphincsKey (rawOf (EndDecode.inputOf i).toInput.sphincs)) {k : ℕ}
    (hk1 : (nodeIn (progOf c) i).children.length + rx.rawOrder.length ≤ k)
    (hk2 : k < (nodeIn (progOf c) i).children.length + rx.rawOrder.length + rs.rawOrder.length) :
    (item F (nodeIn (progOf c) i) rx rs pis k).isSome := by
  have hc1 : ¬ k < (nodeIn (progOf c) i).children.length := by omega
  have hc2 : ¬ k < (nodeIn (progOf c) i).children.length + rx.rawOrder.length := by omega
  unfold item
  simp only [hc1, hc2, ↓reduceIte]
  have hjm : rs.rawOrder.getD (k - (nodeIn (progOf c) i).children.length - rx.rawOrder.length) 0 ∈ rs.rawOrder := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  set j := rs.rawOrder.getD (k - (nodeIn (progOf c) i).children.length - rx.rawOrder.length) 0 with hjdef
  have hjl : j < i.sphincs.length := by
    have := sortedFirsts_lt sphincsKey (rawOf (EndDecode.inputOf i).toInput.sphincs) (hord ▸ hjm)
    simpa [rawOf, EndDecode.inputOf, Decode.InputW.toInput] using this
  have hs0 : i.sphincs.getD j ([], [], []) ∈ i.sphincs := by
    rw [List.getD_eq_getElem _ _ hjl]
    exact List.getElem_mem _
  obtain ⟨h1, h2, h3⟩ := hdl.sphincs _ hs0
  have hbj := all_pick _ _ _ hb (hord ▸ hjm) (by simpa [EndDecode.inputOf, Decode.InputW.toInput] using hjl)
  have hbs : sphincsHintsBuild (sSigner (i.sphincs.getD j ([], [], []))) = true := by
    rw [List.getD_eq_getElem _ _ hjl]
    simpa [EndDecode.inputOf, Decode.InputW.toInput, sSigner, Decode.toSphincs] using hbj
  have hel : (nodeIn (progOf c) i).sphincsEl.getD j [] = sElem (i.sphincs.getD j ([], [], [])) :=
    getD_map_lt i.sphincs sElem [] ([], [], []) hjl
  obtain ⟨hs, hw⟩ := witS_some hp h1 h2 h3 (hex _ hs0) hbs
  rw [hel, hw]
  rfl

end X86Bridge.Wit

end
