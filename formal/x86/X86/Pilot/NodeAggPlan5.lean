module

public import X86.Pilot.NodeAggPlan3
public import X86.Pilot.NodeAggWalksPlan
public import X86.Code.F.Node_aggregate_with_457a6d33
public import X86.Sym

/-!
# `Node::__aggregate_with`: the second `Region::plan` (398 to 474), the frame it may change

From 398 to 474 the walks write the leanXMSS region's words (40, 64, 112, 168, 216 to 240, 560, 616 to 640), the
cover array (648 to 664, 704 to 896) and the return address, the second `Region::plan` its slot at 384 (96 bytes),
its stack below `G` and blocks not data memory before. `SafeQ` names those bytes; `m362_keepQ` carries `M362`
through them.
-/

namespace X86.Pilot.NodeAggPlan

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggRaw

@[expose] public section

/-- The frame offsets the second plan's step writes. -/
def BadQ (o : Nat) : Prop :=
  (40 ≤ o ∧ o < 48) ∨ (64 ≤ o ∧ o < 72) ∨ (112 ≤ o ∧ o < 120) ∨ (168 ≤ o ∧ o < 176) ∨ (216 ≤ o ∧ o < 240) ∨
    (384 ≤ o ∧ o < 480) ∨ (560 ≤ o ∧ o < 568) ∨ (616 ≤ o ∧ o < 640) ∨ (648 ≤ o ∧ o < 664) ∨ (704 ≤ o ∧ o < 896)

instance (o : Nat) : Decidable (BadQ o) := by unfold BadQ; infer_instance

variable [XHostV] [AllocModel] {F : Fns} {K Kc : Nat} {m : MachineData}

/-- The frame bytes the second plan's step may write: below `G`, or at a `BadQ` offset. -/
def OkQ (m : MachineData) (q : BitVec 64) : Prop :=
  q.toNat < (G m).toNat ∨ ((G m).toNat ≤ q.toNat ∧ BadQ (q.toNat - (G m).toNat))

/-- **A change's bytes**: data memory at the entry and `OkQ`, the registry's, or not data memory in `d`. -/
def SafeQ (m : MachineData) (d : DataMem) (X : BitVec 64 → Prop) : Prop :=
  ∀ q, X q → ((m.dmem.get? q).isSome ∧ OkQ m q) ∨ InRange base size q ∨ d.get? q = none

omit [XHostV] in
theorem safeQ0 {d : DataMem} {X : BitVec 64 → Prop} (h : SafeQ m d X) : Safe0 m d X :=
  fun q hx => (h q hx).imp_left And.left

theorem fbyteQ (hpre : Pre K Kc F m) {d : DataMem} (hk : Kept m.dmem d) {X : BitVec 64 → Prop} (hS : SafeQ m d X)
    {o : Nat} (ho : o < 1376) (hok : ¬BadQ o) : ¬X (fa m o) := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hq := fa_nat hpre (o := o) (by omega)
  intro hx
  rcases hS (fa m o) hx with ⟨-, h⟩ | h | h
  · unfold OkQ at h
    rw [hq] at h
    rcases h with h | ⟨-, h⟩
    · omega
    · rw [show (G m).toNat + o - (G m).toNat = o by omega] at h; exact hok h
  · obtain ⟨i, hi, e⟩ := base_q h
    exact win_reg hpre (q := fa m o) (by rw [hq]; omega) (by rw [hq]; omega) i hi e
  · have := fr_some hpre hk ho; rw [h] at this; exact absurd this (by decide)

theorem fwordQ (hpre : Pre K Kc F m) {d d' : DataMem} (hk : Kept m.dmem d) {X : BitVec 64 → Prop} (hS : SafeQ m d X)
    (hf : SameOutside d d' X) {o : Nat} (ho : o + 8 ≤ 1376) (hok : ∀ i < 8, ¬BadQ (o + i)) :
    word d' (fa m o) = word d (fa m o) :=
  hf.word fun i hi => by rw [fa_add]; exact fbyteQ hpre hk hS (by omega) (hok i hi)

/-- **`M362` through a change `SafeQ` allows.** -/
theorem m362_keepQ (hpre : Pre K Kc F m) {d d' : DataMem} {P : BitVec 64} (hM : M362 m d P) (hk0 : Kept m.dmem d)
    {X : BitVec 64 → Prop} (hS : SafeQ m d X) (hf : SameOutside d d' X) (hk : Kept d d')
    (hlv : ∀ q, (d.get? q).isSome → live d' q = live d q) : M362 m d' P := by
  have h0 := safeQ0 hS
  have hL : word d' (fa m 312) = word d (fa m 312) := fwordQ hpre hk0 hS hf (by omega) (by decide)
  have hP : ptrAt d' (fa m 928) = ptrAt d (fa m 928) := by
    unfold ptrAt; rw [fa_add]; exact fwordQ hpre hk0 hS hf (by omega) (by decide)
  have hlb : lBlks d' (word d (fa m 312)) (nCh m) = lBlks d (word d (fa m 312)) (nCh m) :=
    lBlks_keep (Nat.le_refl _) (l_nw hM.blk) hf fun q hx => l_out0 h0 hM.blk hx
  refine ⟨?_, fun h => blk_keep (hM.xblk h) hk (hlv _ (blk_some (hM.xblk h) (by omega))),
    raw_keep0 h0 hf hM.xblk hM.xraw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hL, hP]
    intro p hp
    have ho : p.1 + 8 ≤ 1376 ∧ ∀ i < 8, ¬BadQ (p.1 + i) := by
      simp only [ws66, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl <;> (dsimp only; exact ⟨by decide, by decide⟩)
    exact (fwordQ hpre hk0 hS hf ho.1 ho.2).trans (hM.ws p hp)
  · unfold capAt; rw [fwordQ hpre hk0 hS hf (by omega) (by decide)]; exact hM.cap
  · have := hM.len
    unfold lenAt at this ⊢
    rw [fa_add] at this ⊢
    rw [fwordQ hpre hk0 hS hf (by omega) (by decide)]
    exact this
  · rw [hP]; exact fun h => blk_keep (hM.vblk h) hk (hlv _ (blk_some (hM.vblk h) (by omega)))
  · rw [hP, hL, hlb]; exact hM.vsep
  · rw [hf _ (fbyteQ hpre hk0 hS (by omega) (by decide))]; exact hM.ne
  · rw [daFr_keep hf fun o ho => fbyteQ hpre hk0 hS (by omega) (by unfold BadQ; omega)]; exact hM.da
  · rw [hL]; exact ls_keep0 h0 hf hk hlv hM.ls hM.blk
  · rw [hL]; exact fun h => blk_keep (hM.blk h) hk (hlv _ (blk_some (hM.blk h) (by omega)))

/-- **`MP` through a change `SafeQ` allows.** -/
theorem mp_keepQ (hpre : Pre K Kc F m) {d d' : DataMem} {P : BitVec 64} (hM : MP m d P) (hk0 : Kept m.dmem d)
    {X : BitVec 64 → Prop} (hS : SafeQ m d X) (hf : SameOutside d d' X) (hk : Kept d d')
    (hlv : ∀ q, (d.get? q).isSome → live d' q = live d q) : MP m d' P := by
  have hP : ptrAt d' (fa m 928) = ptrAt d (fa m 928) := by
    unfold ptrAt; rw [fa_add]; exact fwordQ hpre hk0 hS hf (by omega) (by decide)
  refine ⟨m362_keepQ hpre hM.mem hk0 hS hf hk hlv, ?_, (fwordQ hpre hk0 hS hf (by omega) (by decide)).trans hM.w72,
    (fwordQ hpre hk0 hS hf (by omega) (by decide)).trans hM.w160⟩
  rw [hP]
  exact raw_keep0 (safeQ0 hS) hf hM.mem.vblk hM.raw

end

end X86.Pilot.NodeAggPlan
