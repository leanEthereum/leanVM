module

public import X86Bridge.WitHonestAll
public import X86Bridge.PlanBridge
public import X86Bridge.WitDa
public import X86Bridge.FieldGPow
public import X86Bridge.PlanKeys
public import X86Bridge.WitSMem

/-!
# `Match`'s fields from the bridge's lemmas and the model's pins

* `countLt_of`: `count` is the image's `g_pow` (`EndSpec.CountOk`'s body) gives `CountLt`.
* `iv_of`: the guest's IV bytes are the seed's (`GuestTable.progOf_guest`) gives the seed's cells.
* `region_of`: where `Fns.plan` is the model's (`PlanOk`), a region of typed claims' bytes has `coveragePlan`'s
  declared claims' cells, duplicates' cells, raw count and slots (`PlanBridge.plan_eq`, `eV_cells`).
* `dcells_of`: under `DcellsPin` (`DeferredBytecodeClaim::cells` is the point, then the value), a carried claim's
  cells.
* `das_of`: under `DaPin`, the children's DA digests are `formal/`'s `daDigest` of their roots.
* `leaf_of`: a leaf's value is `leafClaim`'s on the guest's table.
-/

@[expose] public section

namespace X86Bridge.Wit

open X86 LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Guest.Prover
open LeanVM.FvEntry LeanVM.Semantics LeanVM.Protocol.KeccakHash
open X86.Pilot.NodeAggModel (Fns In Region Defer ChildV cells h2s pack16 leafOf)
open X86Bridge.BatchAD (vE)

/-! ## `count` and the leaf -/

/-- A field word as a register is its element. -/
theorem vE_ofW (k : K) : vE (X86.Pilot.ADModel.ofW k.toBitVec) = ofK k := by
  show vE (X86.Model.pair 0 k.toBitVec) = _
  rw [BatchAD.vE_pair]
  unfold X86Bridge.Hash.eOf
  rw [LeanVM.Parameters.ofLimbs_eq, show BF64.ofBitVec (0 : BitVec 64) = (0 : K) from rfl, ofK_zero, zero_mul,
    add_zero]
  rfl

/-- **`count` is `formal/`'s** where it is the image's `g_pow` (`EndSpec.CountOk`). -/
theorem countLt_of {F : Fns} (hC : ∀ n < 2 ^ 32, F.count n = X86.Pilot.ADModel.ofW (addressOfIndex n).toBitVec) :
    CountLt F := fun n hn => by
  rw [hC n hn, vE_ofW, X86Bridge.Field.ofK_addressOfIndex]
  rfl

/-- **A leaf's value** is `leafClaim`'s on the guest's table. -/
theorem leaf_of {I : In} {table : Array K} (ht : I.table = table.toList.map (·.toBitVec)) (h0 : 0 < table.size)
    (v : ℕ) : vE (leafOf I).2 = (LeanVM.FvEntry.Batch.leafClaim table v).bytecodeValue := by
  have e : I.table.getD 0 0 = (table.getD 0 0).toBitVec := by
    rw [ht]
    rcases table with ⟨_ | ⟨k, l⟩⟩
    · exact absurd h0 (by simp)
    · rfl
  show vE (X86.Pilot.ADModel.ofW (I.table.getD 0 0)) = ofK (table.getD 0 0)
  rw [e, vE_ofW]

/-! ## Cells -/

/-- **The guest's IV's cells** are the seed's. -/
theorem iv_of {I : In} {seed : Digest} (h : I.iv = digestBytes seed) : eV (h2s I.iv) = digestCells seed := by
  rw [h]
  exact X86Bridge.Digest.h2s_digestBytes seed

theorem foldl_congr {β γ : Type} (f g : β → γ → β) :
    ∀ (L : List γ), (∀ acc k, k ∈ L → f acc k = g acc k) → ∀ acc, L.foldl f acc = L.foldl g acc
  | [], _, _ => rfl
  | k :: L, h, acc => by
    rw [List.foldl_cons, List.foldl_cons, h acc k List.mem_cons_self]
    exact foldl_congr f g L (fun a c hc => h a c (List.mem_cons_of_mem _ hc)) _

theorem lane_take (b : List UInt8) (i : ℕ) (hi : i < 2) : littleEndianLane (b.take 16) i = littleEndianLane b i := by
  unfold littleEndianLane
  refine foldl_congr _ _ _ (fun acc k hk => ?_) 0
  have hk' := List.mem_range.mp hk
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, show 8 * i + k < 16 by omega, ↓reduceIte]

theorem cellOfBytes_take (b : List UInt8) : cellOfBytes (b.take 16) = cellOfBytes b := by
  unfold cellOfBytes
  rw [lane_take b 0 (by omega), lane_take b 1 (by omega)]

/-- **A 16-byte cell** of at least 16 bytes is `formal/`'s. -/
theorem vE_pack16 {b : List UInt8} (hb : 16 ≤ b.length) : vE (pack16 b) = cellOfBytes b := by
  have e : pack16 b = X86.Pilot.NewCall0SModel.v16 (b.take 16) := by
    rw [X86Bridge.Digest.pack16_eq]
    unfold X86.Pilot.NewCall0SModel.v16
    rw [← X86Bridge.Decode.leNat_eq]
    rfl
  rw [e, vE_v16 (by simp; omega), cellOfBytes_take]

/-- **A claim's cells**: its 64 bytes' four 16-byte cells. -/
theorem eV_cells {b : List UInt8} (hb : b.length = 64) : eV (cells b) = cellsOfBytes b := by
  unfold cells cellsOfBytes
  simp only [eV, List.map_map, hb]
  refine List.map_congr_left fun t ht => ?_
  have := List.mem_range.mp ht
  exact vE_pack16 (by simp; omega)

theorem xmssKey_length (c : LeanXmssClaim) : (xmssKey c).length = 64 := by
  simp only [xmssKey, claimBytes, xmssPublicKeyBytes, List.length_append, X86Bridge.Plan.le_length 16 c.1.root,
    X86Bridge.Plan.le_length 16 c.1.parameter, X86Bridge.Plan.le_length 32 c.2]

theorem sphincsKey_length (c : LeanSphincsClaim) : (sphincsKey c).length = 64 := by
  simp only [sphincsKey, claimBytes_sphincs, claimBytesOf, List.length_append,
    X86Bridge.Plan.le_length 16 c.1.publicSeed, X86Bridge.Plan.le_length 16 c.1.root,
    X86Bridge.Plan.le_length 32 c.2]

theorem xCells_eq (c : LeanXmssClaim) : eV (cells (xmssKey c)) = xCellsF c := eV_cells (xmssKey_length c)

theorem sCells_eq (c : LeanSphincsClaim) : eV (cells (sphincsKey c)) = sCellsF c := eV_cells (sphincsKey_length c)

/-! ## The regions -/

section
variable {α : Type} [BEq α] (D : List α)

theorem takeSlots_same : ∀ (cs : List α) (st : List Bool × List α),
    LeanVM.Guest.Coverage.takeSlots D st cs = takeSlots D st cs
  | [], _ => rfl
  | c :: cs, st => by
    simp only [LeanVM.Guest.Coverage.takeSlots, takeSlots]
    rw [show LeanVM.Guest.Coverage.takeSlot D st c = takeSlot D st c from rfl, takeSlots_same cs]

theorem takeSlotsAll_same : ∀ (css : List (List α)) (st : List Bool × List α),
    LeanVM.Guest.Coverage.takeSlotsAll D st css = takeSlotsAll D st css
  | [], _ => rfl
  | cs :: css, st => by
    simp only [LeanVM.Guest.Coverage.takeSlotsAll, takeSlotsAll]
    rw [takeSlots_same D cs st, takeSlotsAll_same css]

/-- `lean_vm`'s coverage plan is `Statement`'s, field by field. -/
theorem plan_same (raw : List α) (ch : List (List α)) :
    (LeanVM.Guest.Coverage.coveragePlan D raw ch).duplicates = (coveragePlan D raw ch).duplicates ∧
      (LeanVM.Guest.Coverage.coveragePlan D raw ch).directSlots = (coveragePlan D raw ch).directSlots ∧
      (LeanVM.Guest.Coverage.coveragePlan D raw ch).childSlots = (coveragePlan D raw ch).childSlots := by
  simp only [LeanVM.Guest.Coverage.coveragePlan, coveragePlan, takeSlots_same, takeSlotsAll_same, and_self]

end

theorem pick_length {α : Type} (l : List α) (order : List ℕ) (h : ∀ i ∈ order, i < l.length) :
    (pick l order).length = order.length := by
  have e := congrArg List.length (X86Bridge.Plan.pick_map (fun _ => ([] : List UInt8)) l order h)
  simpa using e

/-- **A region of typed claims' bytes**, where `Fns.plan` is the model's: its declared claims', duplicates' cells,
raw count and slots are `coveragePlan`'s. -/
theorem region_of {F : Fns} (hF : X86Bridge.Plan.PlanOk F) {α : Type} [BEq α] [LawfulBEq α]
    (key : α → List UInt8) (hk : Function.Injective key) (cf : α → Entry) (hcf : ∀ c, eV (cells (key c)) = cf c)
    {raw : List α} {children : List (List α)}
    (hN : (X86.Pilot.PBModel.allOf (raw.map key) (children.map (List.map key))).length < X86.Pilot.PBModel.umax)
    {r : Region} (hr : F.plan (raw.map key) (children.map (List.map key)) = some r) :
    r.signers.map (fun c => eV (cells c)) = (declaredClaims key raw children).map cf ∧
      r.dups.map (fun c => eV (cells c)) =
        (coveragePlan (declaredClaims key raw children) (pick raw (sortedFirsts key raw)) children).duplicates.map
          cf ∧
      r.rawOrder.length = (pick raw (sortedFirsts key raw)).length ∧
      r.slots = (coveragePlan (declaredClaims key raw children) (pick raw (sortedFirsts key raw)) children).directSlots
        ++ (coveragePlan (declaredClaims key raw children) (pick raw (sortedFirsts key raw))
          children).childSlots.flatten
      := by
  obtain ⟨r', hr', h1, h2, h3, h4⟩ := X86Bridge.Plan.planOk_eq hF key hk raw children hN
  rw [hr] at hr'
  cases hr'
  have hlt : ∀ i ∈ sortedFirsts key raw, i < raw.length := fun i hi => by
    rw [← X86Bridge.Plan.firsts_eq] at hi
    simpa using X86.Pilot.PBModel.firsts_lt _ hi
  have hs := plan_same (declaredClaims key raw children) (pick raw (sortedFirsts key raw)) children
  refine ⟨?_, ?_, ?_, by rw [h4, hs.2.1, hs.2.2]⟩
  · rw [h2, List.map_map]
    exact List.map_congr_left fun c _ => hcf c
  · rw [h3, hs.1, List.map_map]
    exact List.map_congr_left fun c _ => hcf c
  · rw [h1, pick_length raw _ hlt]

/-! ## The children's carried claims and DA digests -/

/-- **`DeferredBytecodeClaim::cells` pinned**: the point, then the value. A choice of the model (`SweepNProgram`'s
`deferredCells` computes it). -/
def DcellsPin (F : Fns) : Prop := ∀ d : Defer, F.dcells d = d.1 ++ [d.2]

/-- **A carried claim's cells** under `DcellsPin`: its point's and value's elements. -/
theorem dcells_of {F : Fns} (hp : DcellsPin F) (d : Defer) (claim : DeferredBytecodeClaim)
    (hpt : d.1.map vE = claim.bytecodePoint) (hv : vE d.2 = claim.bytecodeValue) :
    eV (F.dcells d) = claim.cells := by
  rw [hp, DeferredBytecodeClaim.cells]
  show (d.1 ++ [d.2]).map vE = _
  rw [List.map_append, hpt, List.map_singleton, hv]

theorem mapM_some {α β : Type} (f : α → β) : ∀ l : List α, l.mapM (fun a => some (f a)) = some (l.map f)
  | [] => rfl
  | a :: l => by simp [List.mapM_cons, mapM_some f l]

/-- **The children's DA digests** under `DaPin`: `formal/`'s `daDigest` of each child's root. -/
theorem das_of {F : Fns} (hp : X86Bridge.Digest.DaPin F) {I : In} {das : List (List UInt8)}
    (hd : I.children.mapM (fun c => F.daDigest c.da) = some das) {i : ℕ} (hi : i < I.children.length) :
    eV (h2s (das.getD i [])) = digestCells (daDigest ((I.children[i]).da.map digestOfBytes)) := by
  have e : das = I.children.map fun c => digestBytes (daDigest (c.da.map digestOfBytes)) := by
    rw [X86Bridge.Digest.DaPin] at hp
    rw [hp] at hd
    unfold X86Bridge.Digest.daDigestM at hd
    rw [mapM_some] at hd
    exact (Option.some.inj hd).symm
  rw [e, getD_lt _ _ (by simpa using hi), List.getElem_map]
  exact X86Bridge.Digest.h2s_digestBytes _

end X86Bridge.Wit

end
