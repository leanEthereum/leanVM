module

public import X86.Pilot.NodeAggXDone2
public import X86.Pilot.NodeAggWalks
public import X86.Sym.Copy
public import X86.Code.F.Node_aggregate_with_457a6d33
public import X86.Sym
public import X86.Pilot.NodeAggPlanDefs

/-!
# `Node::__aggregate_with`: the first `Region::plan` (383 to 398), the frame it may change

From 383 to 398 the walk writes the frame words at 72 and 160 (the leanSPHINCS claims' length and capacity) and the
return address, `Region::plan` its result at 384 (96 bytes), its stack below `G` and blocks not data memory before.
`SafeP` names those bytes; `m362_keepP` carries `M362` through them.
-/

namespace X86.Pilot.NodeAggPlan

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggRaw

@[expose] public section

variable [XHostV] [AllocModel] {F : Fns} {K Kc : Nat} {m : MachineData}

/-- The frame bytes the first plan's step may write: below `G`, 72 to 80, 160 to 168, 384 to 480. -/
def OkP (m : MachineData) (q : BitVec 64) : Prop :=
  q.toNat < (G m).toNat ∨ ((G m).toNat + 72 ≤ q.toNat ∧ q.toNat < (G m).toNat + 80) ∨
    ((G m).toNat + 160 ≤ q.toNat ∧ q.toNat < (G m).toNat + 168) ∨
    ((G m).toNat + 384 ≤ q.toNat ∧ q.toNat < (G m).toNat + 480)

/-- **A change's bytes**: data memory at the entry and `OkP`, the registry's, or not data memory in `d`. -/
def SafeP (m : MachineData) (d : DataMem) (X : BitVec 64 → Prop) : Prop :=
  ∀ q, X q → ((m.dmem.get? q).isSome ∧ OkP m q) ∨ InRange base size q ∨ d.get? q = none

omit [XHostV] in
theorem safeP0 {d : DataMem} {X : BitVec 64 → Prop} (h : SafeP m d X) : Safe0 m d X :=
  fun q hx => (h q hx).imp_left And.left

theorem fbyteP (hpre : Pre K Kc F m) {d : DataMem} (hk : Kept m.dmem d) {X : BitVec 64 → Prop} (hS : SafeP m d X)
    {o : Nat} (ho : o < 1376) (hok : o < 72 ∨ (80 ≤ o ∧ o < 160) ∨ (168 ≤ o ∧ o < 384) ∨ 480 ≤ o) :
    ¬X (fa m o) := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hq := fa_nat hpre (o := o) (by omega)
  intro hx
  rcases hS (fa m o) hx with ⟨-, h⟩ | h | h
  · unfold OkP at h; rw [hq] at h; omega
  · obtain ⟨i, hi, e⟩ := base_q h
    exact win_reg hpre (q := fa m o) (by rw [hq]; omega) (by rw [hq]; omega) i hi e
  · have := fr_some hpre hk ho; rw [h] at this; exact absurd this (by decide)

theorem fwordP (hpre : Pre K Kc F m) {d d' : DataMem} (hk : Kept m.dmem d) {X : BitVec 64 → Prop} (hS : SafeP m d X)
    (hf : SameOutside d d' X) {o : Nat} (ho : o + 8 ≤ 1376)
    (hok : o + 8 ≤ 72 ∨ (80 ≤ o ∧ o + 8 ≤ 160) ∨ (168 ≤ o ∧ o + 8 ≤ 384) ∨ 480 ≤ o) :
    word d' (fa m o) = word d (fa m o) :=
  hf.word fun i hi => by rw [fa_add]; exact fbyteP hpre hk hS (by omega) (by omega)

/-- **`M362` through a change `SafeP` allows.** -/
theorem m362_keepP (hpre : Pre K Kc F m) {d d' : DataMem} {P : BitVec 64} (hM : M362 m d P) (hk0 : Kept m.dmem d)
    {X : BitVec 64 → Prop} (hS : SafeP m d X) (hf : SameOutside d d' X) (hk : Kept d d')
    (hlv : ∀ q, (d.get? q).isSome → live d' q = live d q) : M362 m d' P := by
  have h0 := safeP0 hS
  have hL : word d' (fa m 312) = word d (fa m 312) := fwordP hpre hk0 hS hf (by omega) (by omega)
  have hP : ptrAt d' (fa m 928) = ptrAt d (fa m 928) := by
    unfold ptrAt; rw [fa_add]; exact fwordP hpre hk0 hS hf (by omega) (by omega)
  have hlb : lBlks d' (word d (fa m 312)) (nCh m) = lBlks d (word d (fa m 312)) (nCh m) :=
    lBlks_keep (Nat.le_refl _) (l_nw hM.blk) hf fun q hx => l_out0 h0 hM.blk hx
  refine ⟨?_, fun h => blk_keep (hM.xblk h) hk (hlv _ (blk_some (hM.xblk h) (by omega))),
    raw_keep0 h0 hf hM.xblk hM.xraw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hL, hP]
    intro p hp
    have ho : p.1 + 8 ≤ 1376 ∧
        (p.1 + 8 ≤ 72 ∨ (80 ≤ p.1 ∧ p.1 + 8 ≤ 160) ∨ (168 ≤ p.1 ∧ p.1 + 8 ≤ 384) ∨ 480 ≤ p.1) := by
      simp only [ws66, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl <;> (dsimp only; omega)
    exact (fwordP hpre hk0 hS hf ho.1 ho.2).trans (hM.ws p hp)
  · unfold capAt; rw [fwordP hpre hk0 hS hf (by omega) (by omega)]; exact hM.cap
  · have := hM.len
    unfold lenAt at this ⊢
    rw [fa_add] at this ⊢
    rw [fwordP hpre hk0 hS hf (by omega) (by omega)]
    exact this
  · rw [hP]; exact fun h => blk_keep (hM.vblk h) hk (hlv _ (blk_some (hM.vblk h) (by omega)))
  · rw [hP, hL, hlb]; exact hM.vsep
  · rw [hf _ (fbyteP hpre hk0 hS (by omega) (by omega))]; exact hM.ne
  · rw [daFr_keep hf fun o ho => fbyteP hpre hk0 hS (by omega) (by omega)]; exact hM.da
  · rw [hL]; exact ls_keep0 h0 hf hk hlv hM.ls hM.blk
  · rw [hL]; exact fun h => blk_keep (hM.blk h) hk (hlv _ (blk_some (hM.blk h) (by omega)))

/-- **The leanSPHINCS claims through a change `SafeP` allows.** -/
theorem rawS_keepP (hpre : Pre K Kc F m) {d d' : DataMem} {P : BitVec 64} (hM : M362 m d P) (hk0 : Kept m.dmem d)
    {X : BitVec 64 → Prop} (hS : SafeP m d X) (hf : SameOutside d d' X)
    (h : RawAt m d (ptrAt d (fa m 928)) (ptrAt m.dmem (rsH m)) 7804 (nRs m)) :
    RawAt m d' (ptrAt d' (fa m 928)) (ptrAt m.dmem (rsH m)) 7804 (nRs m) := by
  have hP : ptrAt d' (fa m 928) = ptrAt d (fa m 928) := by
    unfold ptrAt; rw [fa_add]; exact fwordP hpre hk0 hS hf (by omega) (by omega)
  rw [hP]
  exact raw_keep0 (safeP0 hS) hf hM.vblk h

end

end X86.Pilot.NodeAggPlan
