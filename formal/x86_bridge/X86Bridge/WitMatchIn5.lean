module

public import X86Bridge.WitMatchIn4

/-!
# The raw signers' task results, signer by signer

`rawOrder_eq`: the plan's raw order is `sortedFirsts`. `PX_of`, `PS_of`: where the signer tasks are the `New_call`
arms' models (`WitPin`), the task of the `j`-th raw signer, on the element of its bytes, gives the streams of
`xmssHints` / `sphincsHints` of the `j`-th picked signer.
-/

@[expose] public section

namespace X86Bridge.Wit

open X86 LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.FvEntry LeanVM.Node
open LeanVM.Protocol.Verifier LeanVM.Guest.Prover
open X86.Pilot.NodeAggModel (Fns In Region)
open X86.Pilot.FvPModel (xElem sElem)

theorem sortedFirsts_lt {α : Type} (key : α → List UInt8) (raw : List α) {x : ℕ} (hx : x ∈ sortedFirsts key raw) :
    x < raw.length := by
  rw [← X86Bridge.Plan.firsts_eq] at hx
  simpa using X86.Pilot.PBModel.firsts_lt _ hx

/-- **The plan's raw order** is `sortedFirsts`. -/
theorem rawOrder_eq {F : Fns} (hF : X86Bridge.Plan.PlanOk F) {α : Type} [BEq α] [LawfulBEq α] (key : α → List UInt8)
    (hk : Function.Injective key) {raw : List α} {children : List (List α)}
    (hN : (X86.Pilot.PBModel.allOf (raw.map key) (children.map (List.map key))).length < X86.Pilot.PBModel.umax)
    {r : Region} (hr : F.plan (raw.map key) (children.map (List.map key)) = some r) :
    r.rawOrder = sortedFirsts key raw := by
  obtain ⟨r', hr', h1, -⟩ := X86Bridge.Plan.planOk_eq hF key hk raw children hN
  rw [hr] at hr'
  cases hr'
  exact h1

theorem pick_getD {α : Type} (l : List α) (d : α) :
    ∀ (order : List ℕ), (∀ i ∈ order, i < l.length) → ∀ j, j < order.length →
      (pick l order).getD j d = l.getD (order.getD j 0) d
  | [], _, j, hj => by simp at hj
  | o :: order, h, j, hj => by
    have ho := h o List.mem_cons_self
    cases j with
    | zero => simp [pick, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ho]
    | succ j =>
      have := pick_getD l d order (fun i hi => h i (List.mem_cons_of_mem _ hi)) j (by simpa using hj)
      simp only [pick, List.filterMap_cons, List.getElem?_eq_getElem ho] at this ⊢
      simpa [List.getD_eq_getElem?_getD] using this

theorem getD_map_lt {α β : Type} (L : List α) (g : α → β) (z : β) (d : α) {j : ℕ} (hj : j < L.length) :
    (L.map g).getD j z = g (L.getD j d) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ hj, List.getElem_map]

/-- **A raw leanXMSS signer's task result**: with the tasks pinned, the `j`-th raw signer's streams are `xmssHints`'
of the `j`-th picked signer. -/
theorem PX_of {hHost : XHost} {F : Fns} (hp : WitPin hHost F) {xs : List (List UInt8 × List UInt8 × List UInt8)}
    (hl : ∀ s ∈ xs, Decode.SigLens 2404 s)
    (hex : ∀ s ∈ xs, ∃ p : MachineData × BitVec 64, X86.Code.ImageLoaded p.1 ∧ Mapped p.1.dmem p.2 2468 ∧
      X86.Pilot.ADCallees.bytesAt p.1.dmem p.2 2468 = xElem s)
    {order : List ℕ} (ho : ∀ i ∈ order, i < xs.length) {j : ℕ} (hj : j < order.length)
    {hs : List X86.Pilot.ADCallees.Strm} (hw : F.witX ((xs.map xElem).getD (order.getD j 0) []) = some hs) :
    strmE hs = pushStrm (((pick (xs.map Decode.toXmss) order).map fun x => xmssHints x.1 x.2.1 x.2.2).getD j []) := by
  have hi : order.getD j 0 < xs.length := by
    rw [List.getD_eq_getElem _ _ hj]
    exact ho _ (List.getElem_mem hj)
  have hs' : xs.getD (order.getD j 0) ([], [], []) ∈ xs := by
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  rw [getD_map_lt xs xElem [] ([], [], []) hi] at hw
  obtain ⟨h1, h2, h3⟩ := hl _ hs'
  obtain ⟨-, e⟩ := sigX_of hp h1 h2 h3 (hex _ hs') hw
  rw [e]
  have hlen : (pick (xs.map Decode.toXmss) order).length = order.length := pick_length _ _ (by simpa using ho)
  rw [getD_map_lt _ _ [] (Decode.toXmss ([], [], [])) (by omega),
    pick_getD _ _ order (by simpa using ho) j hj, getD_map_lt xs Decode.toXmss _ ([], [], []) hi]
  rfl

/-- **A raw leanSPHINCS signer's task result**: with the tasks pinned, the `j`-th raw signer's streams are
`sphincsHints`' of the `j`-th picked signer. -/
theorem PS_of {hHost : XHost} {F : Fns} (hp : WitPin hHost F) {xs : List (List UInt8 × List UInt8 × List UInt8)}
    (hl : ∀ s ∈ xs, Decode.SigLens 7740 s)
    (hex : ∀ s ∈ xs, ∃ p : MachineData × BitVec 64, X86.Code.ImageLoaded p.1 ∧ Mapped p.1.dmem p.2 7804 ∧
      X86.Pilot.ADCallees.bytesAt p.1.dmem p.2 7804 = sElem s)
    {order : List ℕ} (ho : ∀ i ∈ order, i < xs.length) {j : ℕ} (hj : j < order.length)
    {hs : List X86.Pilot.ADCallees.Strm} (hw : F.witS ((xs.map sElem).getD (order.getD j 0) []) = some hs) :
    strmE hs =
      pushStrm (((pick (xs.map Decode.toSphincs) order).map fun x => sphincsHints x.1 x.2.1 x.2.2).getD j []) := by
  have hi : order.getD j 0 < xs.length := by
    rw [List.getD_eq_getElem _ _ hj]
    exact ho _ (List.getElem_mem hj)
  have hs' : xs.getD (order.getD j 0) ([], [], []) ∈ xs := by
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  rw [getD_map_lt xs sElem [] ([], [], []) hi] at hw
  obtain ⟨h1, h2, h3⟩ := hl _ hs'
  obtain ⟨-, e⟩ := sigS_of hp h1 h2 h3 (hex _ hs') hw
  rw [e]
  have hlen : (pick (xs.map Decode.toSphincs) order).length = order.length := pick_length _ _ (by simpa using ho)
  rw [getD_map_lt _ _ [] (Decode.toSphincs ([], [], [])) (by omega),
    pick_getD _ _ order (by simpa using ho) j hj, getD_map_lt xs Decode.toSphincs _ ([], [], []) hi]
  rfl

end X86Bridge.Wit

end
