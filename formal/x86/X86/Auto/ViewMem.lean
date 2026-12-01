module

public import X86.Auto.ViewSpec
public import X86.Auto.LinkDefs

/-!
# The `Mem` as views

A `Mem` (`execute.rs`'s, at `M`) owned through `&mut`: its 144-byte header an owned cell, its blocks (pages, links,
chains, edges, unread: `memBlocks`) cells that move with the memory (`memCells d M`, those holding bytes). `MemV d own
ro M mw`: the owned cells, the `Mem`'s cells and the read-only cells separated, the `Mem` decoding to `mw`, its
invariant. Its callees (`Mem::at`, `get_or_insert`, `grow_one`, `Mem::put`) state a `MemEff`; one rule moves the
views across any of them (`MemV.call`: the `Mem`'s new cells were its old ones or not data memory, so they stay apart
from every other cell, and every cell the callee does not write keeps its bytes); their shared precondition
`MemCallAt` is `MemV.callAt` (the window an owned cell).
-/

namespace X86.Auto.V

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
  X86.Pilot.ExecScalarsCuts

@[expose] public section

section
variable [AllocModel] {d d' : DataMem} {M : BitVec 64} {own ro F : List Rng} {I : List Nat}

/-- The `Mem`'s blocks at `d` that hold bytes. -/
def memCells (d : DataMem) (M : BitVec 64) : List Rng := (memBlocks d M).filter fun b => b.2 != 0

omit [AllocModel] in
theorem mem_memCells {c : Rng} : c ∈ memCells d M ↔ c ∈ memBlocks d M ∧ c.2 ≠ 0 := by
  simp [memCells]

omit [AllocModel] in
theorem inMem_cells {q : BitVec 64} (h : InMem d M q) : ∃ c ∈ memCells d M, In c q := by
  obtain ⟨b, hb, hq⟩ := h
  refine ⟨b, mem_memCells.mpr ⟨hb, fun h0 => ?_⟩, hq⟩
  unfold InRange at hq
  omega

/-- **The `Mem` at `M` as views**: the owned cells (its header among them), its cells and the read-only cells
separated; its decoding; its invariant. -/
structure MemV (d : DataMem) (own ro : List Rng) (M : BitVec 64) (mw : MemW) : Prop where
  sep : Sep d (own ++ memCells d M) ro
  dec : memOf d M = mw
  inv : MemInv d M

/-- A byte of a cell outside the `Mem`'s cells is in none of them, and is data memory. -/
theorem notMem (hS : Sep d (own ++ memCells d M) ro) {j : Nat} {c : Rng}
    (hc : (own ++ memCells d M ++ ro)[j]? = some c) (hjm : j < own.length ∨ own.length + (memCells d M).length ≤ j)
    {a : BitVec 64} (ha : In c a) : ¬ InMem d M a ∧ (d.get? a).isSome := by
  have hm := List.mem_of_getElem? hc
  have hcn := hS.nw c hm
  refine ⟨fun h => ?_, mapped_at (hS.map c hm) hcn ha⟩
  obtain ⟨b, hb, hq⟩ := inMem_cells h
  obtain ⟨k, hk, e⟩ := List.getElem_of_mem hb
  have hbi : (own ++ memCells d M)[own.length + k]? = some b := by
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_eq_getElem hk, e]
  have hbn := hS.nw b (List.mem_append_left _ (List.mem_append_right _ hb))
  exact not_in_ap (hS.ap_idx hbi hc fun e' => by omega) hbn hcn hq ha

/-- A byte of a cell at an index outside `I` is in none of the cells of `I`'s matching. -/
theorem notF (hS : Sep d (own ++ memCells d M) ro) {G : List Rng} (hF : All2 (WIn own) I G) {j : Nat} {c : Rng}
    (hc : (own ++ memCells d M ++ ro)[j]? = some c) (hj : j ∉ I) {a : BitVec 64} (ha : In c a) :
    ∀ f ∈ G, ¬ In f a := fun f hf h => by
  have hm := List.mem_of_getElem? hc
  obtain ⟨i, hi, X, hX, hw⟩ := forall₂_mem hF hf
  have hX' : (own ++ memCells d M)[i]? = some X :=
    (List.getElem?_append_left (List.getElem?_eq_some_iff.mp hX).1).trans hX
  have hXn := hS.nw X (List.mem_append_left _ (List.mem_of_getElem? hX'))
  exact not_in_ap (hS.ap_idx hX' hc fun e => hj (e ▸ hi)) hXn (hS.nw c hm) (in_wi hw hXn h) ha

/-- A cell whose bytes are data memory outside the `Mem`'s cells is apart from the `Mem`'s cells after a `Mem`
callee. -/
theorem apNew {X : BitVec 64 → Prop} {mw : MemW} (he : MemEff d d' M X mw) {c : Rng} (hcn : NoWrap c.1 c.2)
    (hc : ∀ a, In c a → ¬ InMem d M a ∧ (d.get? a).isSome) {b : Rng} (hb : b ∈ memCells d' M) : Ap c b := by
  obtain ⟨hb, hb0⟩ := mem_memCells.mp hb
  by_cases h0 : c.2 = 0
  · exact .inl h0
  refine .inr (.inr (apart_of_out hcn (by omega) (by omega) fun i hi h => ?_))
  rcases he.new b hb i hi with h' | h'
  · exact (hc _ h).1 h'
  · have := (hc _ h).2
    rw [h'] at this
    cases this

/-- **Across a `Mem` callee** (`Mem::at`, `get_or_insert`, `grow_one`, `Mem::put`: each states a `MemEff`), writing
the header and `X` inside the owned cells `I`: the views at the new memory, every other owned cell and every
read-only cell unchanged. -/
theorem MemV.call {mw mw' : MemW} (hV : MemV d own ro M mw) {X : BitVec 64 → Prop} (he : MemEff d d' M X mw')
    (hX : ∀ q, X q → ∃ c ∈ F, In c q) (hF : All2 (WIn own) I ((M, 144) :: F)) :
    MemV d' own ro M mw' ∧ (∀ i c, own[i]? = some c → i ∉ I → SameOn d d' c) ∧ ∀ c ∈ ro, SameOn d d' c := by
  have hS := hV.sep
  -- every owned or read-only cell: outside the `Mem`'s cells, data memory
  have hout : ∀ c ∈ own ++ ro, ∀ a, In c a → ¬ InMem d M a ∧ (d.get? a).isSome := fun c hc a ha => by
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨j, hj, e⟩ := List.getElem_of_mem hc
      exact notMem hS (j := j) (by rw [List.append_assoc, List.getElem?_append_left hj, List.getElem?_eq_getElem hj,
        e]) (.inl hj) ha
    · obtain ⟨j, hj, e⟩ := List.getElem_of_mem hc
      exact notMem hS (j := own.length + (memCells d M).length + j) (by
        rw [List.getElem?_append_right (by simp), List.length_append, Nat.add_sub_cancel_left,
          List.getElem?_eq_getElem hj, e]) (.inr (by omega)) ha
  have hsame : ∀ j c, (own ++ memCells d M ++ ro)[j]? = some c → j ∉ I →
      (j < own.length ∨ own.length + (memCells d M).length ≤ j) → SameOn d d' c := fun j c hc hj hjm a ha => by
    have hm := List.mem_of_getElem? hc
    obtain ⟨h1, h2⟩ := notMem hS hc hjm ha
    have h3 := notF hS hF hc hj ha
    refine he.same a fun h => ?_
    rcases h with h | h | h | h | h
    · exact h3 _ (List.mem_cons_self ..) h
    · exact h1 h
    · obtain ⟨f, hf, h'⟩ := hX a h
      exact h3 f (List.mem_cons_of_mem _ hf) h'
    · rw [h] at h2
      cases h2
    · exact not_in_apart (hS.nw c hm) base_nw (hS.reg c hm) ha h
  have hown : ∀ c ∈ own ++ ro, c ∈ own ++ memCells d M ++ ro := fun c hc => by
    simp only [List.mem_append] at hc ⊢
    rcases hc with h | h
    · exact .inl (.inl h)
    · exact .inr h
  have hnw : ∀ c ∈ own ++ ro, NoWrap c.1 c.2 := fun c hc => hS.nw c (hown c hc)
  have hap : ∀ c ∈ own ++ ro, ∀ b ∈ memCells d' M, Ap c b := fun c hc b hb =>
    apNew he (hnw c hc) (hout c hc) hb
  have hmem : ∀ b ∈ memCells d' M, Mapped d' b.1 b.2 ∧ NoWrap b.1 b.2 ∧ Apart b.1 b.2 base size := fun b hb => by
    obtain ⟨hb, hb0⟩ := mem_memCells.mp hb
    exact ⟨(he.inv.own b hb hb0).1, (he.inv.own b hb hb0).2, he.inv.gh b hb hb0⟩
  have hpw := hS.pw
  rw [List.pairwise_append] at hpw
  refine ⟨⟨⟨fun c hc => ?_, fun c hc => ?_, fun c hc => ?_, List.pairwise_append.mpr ⟨hpw.1, ?_,
    fun c hc b hb => hap c (List.mem_append_left _ hc) b hb⟩, fun x hx y hy => ?_⟩, he.dec, he.inv⟩,
    fun i c hc hi => hsame i c (by rw [List.append_assoc, List.getElem?_append_left (List.getElem?_eq_some_iff.mp
      hc).1, hc]) hi (.inl (List.getElem?_eq_some_iff.mp hc).1), fun c hc => ?_⟩
  · simp only [List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · exact fun i hi => he.kept _ (hout c (List.mem_append_left _ hc) _ (DispatchKit.inRange_self
        (hnw c (List.mem_append_left _ hc)) hi)).1 (hS.map c (hown c (List.mem_append_left _ hc)) i hi)
    · exact (hmem c hc).1
    · exact fun i hi => he.kept _ (hout c (List.mem_append_right _ hc) _ (DispatchKit.inRange_self
        (hnw c (List.mem_append_right _ hc)) hi)).1 (hS.map c (hown c (List.mem_append_right _ hc)) i hi)
  · simp only [List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · exact hnw c (List.mem_append_left _ hc)
    · exact (hmem c hc).2.1
    · exact hnw c (List.mem_append_right _ hc)
  · simp only [List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · exact hS.reg c (hown c (List.mem_append_left _ hc))
    · exact (hmem c hc).2.2
    · exact hS.reg c (hown c (List.mem_append_right _ hc))
  · refine (he.inv.apart.filter _).imp_of_mem fun ha hb h => ?_
    have ha' := (mem_memCells.mp ha).2
    have hb' := (mem_memCells.mp hb).2
    exact .inr (.inr (h ha' hb'))
  · rcases List.mem_append.mp hx with hx | hx
    · exact hS.ro x (List.mem_append_left _ hx) y hy
    · exact ap_symm (hap y (List.mem_append_right _ hy) x hx)
  · obtain ⟨j, hj, e⟩ := List.getElem_of_mem hc
    refine hsame (own.length + (memCells d M).length + j) c (by
      rw [List.getElem?_append_right (by simp), List.length_append, Nat.add_sub_cancel_left,
        List.getElem?_eq_getElem hj, e]) (fun hI => ?_) (.inr (by omega))
    obtain ⟨_, _, ⟨X, hX, _⟩⟩ := forall₂_mem_left hF hI
    have := (List.getElem?_eq_some_iff.mp hX).1
    omega

/-- **A `Mem` callee's precondition** (`MemCallAt`, shared by `Mem::at`, `get_or_insert`, `grow_one`) from the views:
the header at owned index `iM`, the callee's window (`stack + cStk` bytes from `W (cStk - 8) d`) inside owned index
`iW`. -/
theorem MemV.callAt {m : MachineData} {mw : MemW} (hV : MemV m.dmem own ro M mw) {iM iW : Nat}
    (hM : own[iM]? = some (M, 144)) {c : Rng} (hW : own[iW]? = some c)
    (hw : Wi (W (cStk - 8) m, stack + cStk) c) (hne : iM ≠ iW) (hsp : stack + (cStk - 8) ≤ (rspOf m).toNat)
    (hdf : m.df = false) (hal : (rspOf m).toNat % 16 = 8) : MemCallAt m M := by
  have hS := hV.sep
  have hM' : (own ++ memCells m.dmem M)[iM]? = some (M, 144) :=
    (List.getElem?_append_left (List.getElem?_eq_some_iff.mp hM).1).trans hM
  have hW' : (own ++ memCells m.dmem M)[iW]? = some c :=
    (List.getElem?_append_left (List.getElem?_eq_some_iff.mp hW).1).trans hW
  have hcm := hS.wIn (j := iW) ⟨c, (List.getElem?_append_left (List.getElem?_eq_some_iff.mp hW').1).trans hW', hw⟩
  have hMm := hS.cell (List.mem_append_left _ (List.mem_of_getElem? hM'))
  have hcn := hS.nw c (List.mem_append_left _ (List.mem_of_getElem? hW'))
  have hwin : Ap (W (cStk - 8) m, stack + cStk) (M, 144) :=
    ap_wi hw (wi_refl _) (hS.ap_own hW' hM' (Ne.symm hne))
  have hblk : ∀ b ∈ memBlocks m.dmem M, b.2 ≠ 0 → ∀ (x : Rng), (∃ i : Nat, own[i]? = some x) → Ap x b := by
    intro b hb hb0 x ⟨i, hx⟩
    have hbm : b ∈ memCells m.dmem M := mem_memCells.mpr ⟨hb, hb0⟩
    obtain ⟨k, hk, e⟩ := List.getElem_of_mem hbm
    have hx' : (own ++ memCells m.dmem M)[i]? = some x :=
      (List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1).trans hx
    have hlt := (List.getElem?_eq_some_iff.mp hx).1
    exact hS.ap_own hx' (j := own.length + k) (by
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_eq_getElem hk, e])
      (by omega)
  have e : stack + (cStk - 8) + 8 = stack + cStk := by have : cStk = 4096 := rfl; omega
  refine ⟨⟨hsp, by rw [e]; exact hcm.1, by rw [e]; exact hcm.2.1, by rw [e]; exact hcm.2.2, hdf⟩, hV.inv, hMm.1,
    hMm.2.1, (ap_symm hwin).apart (by dsimp only; omega) (by dsimp only; omega), hMm.2.2, fun b hb hb0 => ?_,
    fun b hb hb0 => ?_, hal⟩
  · exact (ap_symm (ap_wi hw (wi_refl _) (hblk b hb hb0 c ⟨iW, hW⟩))).apart (by omega) (by dsimp only; omega)
  · exact (ap_symm (hblk b hb hb0 _ ⟨iM, hM⟩)).apart (by omega) (by dsimp only; omega)

/-- **`Mem::link`'s `Mem` as views** at its entry: the window (its callees', its frame, the return address) and the
header owned. -/
theorem memV_link {m : MachineData} (h : Link.LinkAt m M) :
    MemV m.dmem [(W Link.lStk m, stack + Link.lStk + 8), (M, 144)] [] M (memOf m.dmem M) := by
  have hcell : ∀ c ∈ [(W Link.lStk m, stack + Link.lStk + 8), (M, 144)] ++ memCells m.dmem M ++ [],
      Mapped m.dmem c.1 c.2 ∧ NoWrap c.1 c.2 ∧ Apart c.1 c.2 base size := fun c hc => by
    simp only [List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with (rfl | rfl) | hc
    · exact ⟨h.stk.wMap, h.stk.wNw, h.stk.wG⟩
    · exact ⟨h.hMap, h.hNw, h.hG⟩
    · obtain ⟨hb, hb0⟩ := mem_memCells.mp hc
      exact ⟨(h.inv.own c hb hb0).1, (h.inv.own c hb hb0).2, h.inv.gh c hb hb0⟩
  refine ⟨⟨fun c hc => (hcell c hc).1, fun c hc => (hcell c hc).2.1, fun c hc => (hcell c hc).2.2,
    List.pairwise_append.mpr ⟨List.pairwise_pair.mpr (.inr (.inr h.hW.symm)), (h.inv.apart.filter _).imp_of_mem
      fun ha hb h' => .inr (.inr (h' (mem_memCells.mp ha).2 (mem_memCells.mp hb).2)), fun x hx b hb => ?_⟩,
    fun _ _ _ h' => nomatch h'⟩, rfl, h.inv⟩
  obtain ⟨hb, hb0⟩ := mem_memCells.mp hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact .inr (.inr (h.win b hb hb0).symm)
  · exact .inr (.inr (h.hdr b hb hb0).symm)

end

end

end X86.Auto.V
