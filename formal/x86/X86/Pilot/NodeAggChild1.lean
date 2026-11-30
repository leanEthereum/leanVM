module

public import X86.Pilot.NodeAggPlan14
public import X86.Pilot.NodeAggWalksPlan2
public import X86.Code.F.Node_aggregate_with_457a6d33
public import X86.Sym
public import X86.Pilot.NodeAggChildDefs
public import X86.Pilot.NodeAggChildModel

/-!
# `Node::__aggregate_with`: the children's loop, a kit for blocks new since the entry

`FreshOut m d X`: a change `X` misses every byte data memory in `d`, new since the entry and outside the registry (a
`SafeG` change does, `freshOut_safeG`). Through such a change a block new since the entry is kept (`blk_missX`), and
so is a vector whose block is (`vec_missX`, `newvec_keepX`, `vecV_keepX`), given its header kept (`hdr_eqX`).
-/

namespace X86.Pilot.NodeAggChild

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggRaw X86.Pilot.NodeAggPlan

@[expose] public section

/-- An offset inside a range. -/
theorem inR {p : BitVec 64} {N a : Nat} (hnw : NoWrap p N) (h : a < N) : InRange p N (p + BitVec.ofNat 64 a) := by
  unfold NoWrap at hnw
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact h

theorem add3 (p : BitVec 64) (a b : Nat) : p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

variable [AllocModel] {m : MachineData}

/-- **A change missing the bytes new since the entry**: data memory in `d`, not at the entry, outside the registry. -/
def FreshOut (m : MachineData) (d : DataMem) (X : BitVec 64 → Prop) : Prop :=
  ∀ q, X q → (d.get? q).isSome → m.dmem.get? q = none → InRange base size q

theorem freshOut_safeG {B : Nat → Prop} {d : DataMem} {X : BitVec 64 → Prop} (hS : SafeG B m d X) :
    FreshOut m d X := fun q hx hd hm => by
  rcases hS q hx with ⟨h, -⟩ | h | h
  · rw [hm] at h; exact absurd h (by decide)
  · exact h
  · rw [h] at hd; exact absurd hd (by decide)

omit [AllocModel] in
theorem newBlk_fr {r : BitVec 64 × Nat} (h : NewBlk m.dmem 0 0 r) :
    ∀ i < r.2, m.dmem.get? (r.1 + BitVec.ofNat 64 i) = none :=
  fun i hi => h i hi (by unfold InRange; omega)

/-- A block new since the entry misses a `FreshOut` change. -/
theorem blk_missX {d : DataMem} {X : BitVec 64 → Prop} (hF : FreshOut m d X) {p : BitVec 64} {n : Nat}
    (hmap : Mapped d p n) (hfr : ∀ i < n, m.dmem.get? (p + BitVec.ofNat 64 i) = none) (hag : Apart p n base size)
    (hnw : NoWrap p n) {q : BitVec 64} (hq : InRange p n q) : ¬X q := fun hx =>
  ap_out hag hnw AllocModel.base_nw hq
    (hF q hx (in_blk (P := fun q => (d.get? q).isSome) hmap hq) (in_blk (P := fun q => m.dmem.get? q = none) hfr hq))

theorem blk_missB {d : DataMem} {X : BitVec 64 → Prop} (hF : FreshOut m d X) {p : BitVec 64} {n : Nat}
    (hb : Blk m d p n) {q : BitVec 64} (hq : InRange p n q) : ¬X q :=
  blk_missX hF hb.map hb.fr hb.ag hb.nw hq

/-- A vector's block new since the entry misses a `FreshOut` change. -/
theorem vec_missX {d : DataMem} {X : BitVec 64 → Prop} (hF : FreshOut m d X) {o : BitVec 64} {e : Nat}
    (hv : VecAt d o e) (hn : NewBlk m.dmem 0 0 (blkR d o e)) {q : BitVec 64}
    (hq : InRange (ptrAt d o) (blkAt d o e) q) : ¬X q := by
  by_cases h0 : capAt d o = 0
  · unfold blkAt at hq; rw [ite_eq_left h0] at hq; unfold InRange at hq; omega
  · have hs : blkAt d o e = capAt d o * e := by unfold blkAt; rw [ite_eq_right h0]
    obtain ⟨-, -, o3, o4, o5, -⟩ := hv.own h0
    rw [hs] at hq
    have hfr := newBlk_fr hn
    simp only [blkR, hs] at hfr
    exact blk_missX hF o3 hfr o5 o4 hq

omit [AllocModel] in
/-- A header whose bytes a change misses is kept. -/
theorem hdr_eqX {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {o : BitVec 64}
    (h : ∀ j < 24, ¬X (o + BitVec.ofNat 64 j)) : HdrEq d o d' o := by
  have w : ∀ a, a + 8 ≤ 24 → word d' (o + BitVec.ofNat 64 a) = word d (o + BitVec.ofNat 64 a) := fun a ha =>
    hf.word fun j hj => by rw [add3]; exact h _ (by omega)
  have w0 := w 0 (by omega)
  rw [BitVec.add_zero] at w0
  exact ⟨w0, w 8 (by omega), by unfold lenAt; rw [w 16 (by omega)]⟩

/-- A vector's elements through a change missing its header and block. -/
theorem vecV_keepX {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {o : BitVec 64}
    (hv : VecAt d o 16) (hh : HdrEq d o d' o) (hb : ∀ q, InRange (ptrAt d o) (blkAt d o 16) q → ¬X q) :
    vecV d' o = vecV d o := by
  unfold vecV elV
  rw [hh.2.1, hh.2.2]
  refine List.map_congr_left fun t ht => ?_
  rw [List.mem_range] at ht
  have hle := hv.le
  have h0 : capAt d o ≠ 0 := by omega
  obtain ⟨-, -, -, o4, -, -⟩ := hv.own h0
  have hs : blkAt d o 16 = capAt d o * 16 := by unfold blkAt; rw [ite_eq_right h0]
  exact hf.word128 fun b hb' => hb _ (by rw [hs, add3]; exact inR o4 (by omega))

/-- **A vector new since the entry through a `FreshOut` change** missing its header: kept, its block's range too. -/
theorem newvec_keepX {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hk : Kept d d') (hlv : ∀ q, (d.get? q).isSome → live d' q = live d q) {o : BitVec 64} {e : Nat}
    (h : NewVec m d o e) (he : 0 < e) (hh : ∀ j < 24, ¬X (o + BitVec.ofNat 64 j)) :
    NewVec m d' o e ∧ blkR d' o e = blkR d o e := by
  have hH := hdr_eqX hf hh
  refine ⟨⟨vec_move h.1 hH hk (fun h0 => hlv _ ?_) (fun h0 => (h.1.own h0).2.2.2.2.2), ?_⟩, blkR_move hH⟩
  · obtain ⟨-, -, o3, -⟩ := h.1.own h0
    have := o3 0 (Nat.pos_of_ne_zero (Nat.mul_ne_zero h0 (by omega)))
    rwa [BitVec.add_zero] at this
  · rw [blkR_move hH]; exact h.2

end

end X86.Pilot.NodeAggChild
