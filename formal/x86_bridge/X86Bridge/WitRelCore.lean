module

public import X86Bridge.WitRelParts
public import X86Bridge.PinBatchDims

/-!
# The batching's shape from the node's values

`GFacts`: what the deployed guest gives (`GuestTable.progOf_guest`): its IV is the seed's, its table the stacked
bytecode, of `2^23` words (`TableDims`). `shape_core`: from the values `run` computes for the children (the carried sums
and claims, their digests, the pool's results, the fresh sums and claims) and `aggregate`'s accepted children `chs`, the
batching's arguments have `BatchShape` and `BatchDims`, so under `BatchPin` the model's batching and `formal/`'s
agree.
-/

@[expose] public section

namespace X86Bridge.Wit

open X86 LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.FvEntry LeanVM.Node
open LeanVM.Protocol.Verifier LeanVM.Guest.Prover
open X86.Pilot.NodeAggModel (Fns In Region Defer item kbc cSums cClaims cPis)
open X86.Pilot.FvPModel (nodeIn xElem sElem progOf)
open X86Bridge.BatchAD (vE)

/-- **The guest's values**: its IV is the seed's, its table the stacked bytecode, the table is not empty. -/
structure GFacts (c : X86.Pilot.FvPModel.CompiledV) (table : Array K) (seed : Digest) : Prop where
  iv : (progOf c).iv = digestBytes seed
  tab : (progOf c).table = table.toList.map (·.toBitVec)
  nT : (progOf c).nTable = table.size
  pos : 0 < table.size
  dims : TableDims table

/-- **`BatchShape` and `BatchDims` of the batching's arguments**, from the values `run` computed for the children. -/
theorem shape_core {hHost : XHost} {F : Fns} {c : X86.Pilot.FvPModel.CompiledV} {i : X86.Pilot.FvPModel.InputW}
    {table : Array K} {seed : Digest} (gf : GFacts c table seed)
    (P : NodePins hHost F table seed (progOf c).nTable (progOf c).iv (kbc (nodeIn (progOf c) i)))
    {chs : List (Child × Array E × Array E)}
    (R : ChRel (nodeIn (progOf c) i) (EndDecode.inputOf i).toInput table seed chs)
    {rx rs : Region} {csums : List (List X86.Model.V)} {carried : List Defer} {pis : List (List X86.Model.V)}
    {ws : List (List X86.Model.V × List X86.Pilot.ADCallees.Strm)}
    (hpts : ∀ c' ∈ (nodeIn (progOf c) i).children, c'.point.length = Nat.log2 table.size)
    (hcs : cSums F (nodeIn (progOf c) i) = some csums)
    (hcl : cClaims F (nodeIn (progOf c) i) csums = some carried)
    (hpi : cPis F (nodeIn (progOf c) i) carried = some pis)
    (hws : (List.range ((nodeIn (progOf c) i).children.length + rx.rawOrder.length + rs.rawOrder.length)).mapM
      (item F (nodeIn (progOf c) i) rx rs pis) = some ws)
    {fsums : List (List X86.Model.V)} {fresh : List Defer}
    (hfs : ((ws.take (nodeIn (progOf c) i).children.length).mapM fun w =>
      F.sums (nodeIn (progOf c) i).table w.1) = some fsums)
    (hfr : (((ws.take (nodeIn (progOf c) i).children.length).zip fsums).mapM fun (w, s) =>
      (F.value w.1 s).map fun v => (w.1, v)) = some fresh)
    (hne : chs ≠ []) (h16 : (nodeIn (progOf c) i).children.length ≤ 16) :
    BatchShape (chs.map fun x => ⟨statementDigest seed x.1.statement, x.1.freshClaim, x.1.statement.deferredClaim⟩)
      (chs.flatMap fun x => [x.2.1, x.2.2]) pis ((fresh.zip carried).flatMap fun (f, c) => [f, c])
      ((fsums.zip csums).flatMap fun (f, c) => f ++ c) ∧
    BatchDims table ((fresh.zip carried).flatMap fun (f, c) => [f, c])
      ((fsums.zip csums).flatMap fun (f, c) => f ++ c) := by
  set I := nodeIn (progOf c) i with hI
  have hItab : I.table = table.toList.map (·.toBitVec) := gf.tab
  have hIiv : I.iv = digestBytes seed := gf.iv
  obtain ⟨hlc1, hlc2⟩ := chs_length R
  obtain ⟨hl1, hl2, hcf⟩ := carried_facts P.sums hItab hpts hcs hcl
  have hcar : ∀ k (hk : k < I.children.length), ∃ v, carried.getD k ([], 0) = (I.children[k].point, v) ∧
      vE v = (Batch.claimFromSums (I.children[k].point.map vE)
        (Batch.bytecodeSums table (I.children[k].point.map vE))).bytecodeValue := fun k hk => by
    obtain ⟨v, a, -, b⟩ := hcf k hk
    exact ⟨v, a, b⟩
  have hpisF := pis_fields P.digest P.da R hIiv hpi hcar hl2
  have witF := witc_fields (c := c) (i := i) P.witC R hws hpisF
  have hwsl : ws.length = I.children.length + rx.rawOrder.length + rs.rawOrder.length := by
    have := (mapM_forall₂ hws).length_eq
    simpa using this.symm
  have hwl : chs.length ≤ ws.length := by omega
  obtain ⟨hfsl, hfrl, hf', hs'⟩ := fresh_facts P.sums hItab R
    (fun k hk => ⟨(witF k hk).1, (witF k hk).2.1⟩) (by omega) hwl hfs hfr
  have hpl : pis.length = chs.length := by
    have := (mapM_forall₂ hpi).length_eq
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
  refine ⟨batch_shape (seed := seed) hpl hpisF hfrl (by omega) hf' hcc hfsl (by omega) hs' hcs'', ?_⟩
  exact Pin.batch_dims_chs (seed := seed) gf.dims hne (by omega) (fun k hk => ⟨_, hco k hk⟩) hfrl (by omega) hfsl
    (by omega) (fun k hk => ⟨_, (witF k hk).1, (witF k hk).2.1⟩) (fun k hk => (hf' k hk).1) (fun k hk => (hcc k hk).1)
    hs' hcs''

end X86Bridge.Wit

end
