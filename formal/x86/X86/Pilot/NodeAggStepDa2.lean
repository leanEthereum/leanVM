module

public import X86.Pilot.NodeAggKit2
public import X86.Pilot.NodeAggWalks
import all X86.Pilot.NodeAggWalks
public meta import X86.Code.F.Node_aggregate_with_457a6d33
public meta import X86.Sym

/-!
# `Node::__aggregate_with`: the lists' vector (`__rust_alloc` at 126, then 127 to 141)

From the call to `__rust_alloc(48 n, 8)` (either end of the root's search): the block fresh (`Blk`), `Body` through
the walk and the call (`body_frame`), walk `w127`: the vector's header at 384, the non-empty flag, child 0 next, to
141 (`after_call`). The root in the frame is kept (`daFr_keep`).
-/

namespace X86.Pilot.NodeAggStepDa

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggWalks X86.Code.F.Node_aggregate_with_457a6d33

@[expose] public section

/-- The root in the frame, through writes that miss its bytes. -/
theorem daFr_keep {m : MachineData} {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ o, (o = 7 ∨ (152 ≤ o ∧ o < 159) ∨ o = 176 ∨ (568 ≤ o ∧ o < 592)) → ¬X (fa m o)) :
    daFr m d' = daFr m d := by
  have hb : ∀ o, (o = 7 ∨ (152 ≤ o ∧ o < 159) ∨ o = 176 ∨ (568 ≤ o ∧ o < 592)) →
      d'.get? (fa m o) = d.get? (fa m o) := fun o h => hf _ (hX o h)
  have l : ((List.range 32).map fun j => (d'.get? (fa m (rootOff j))).getD 0) =
      (List.range 32).map fun j => (d.get? (fa m (rootOff j))).getD 0 := List.map_congr_left fun j hj => by
    rw [List.mem_range] at hj
    rw [hb (rootOff j) (by unfold rootOff; split <;> (try split) <;> omega)]
  unfold daFr
  rw [hb 176 (by omega), l]

variable [XHostV] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

/-- A frame byte (from `G` to the return address) after `__rust_alloc` called at `G - 8`: not in its frame. -/
theorem notAlloc (hpre : Pre K Kc F m) {d1 : MachineData} (hsp1 : rspOf d1 = R0 m + BitVec.ofNat 64 24)
    (hk : Kept m.dmem d1.dmem) {p : BitVec 64} {n : Nat} (hfr : ∀ i < n, d1.dmem.get? (p + BitVec.ofNat 64 i) = none)
    {o : Nat} (ho : o < 1376) :
    ¬(InRange p n (G m + BitVec.ofNat 64 o) ∨ InRange base size (G m + BitVec.ofNat 64 o) ∨
      InRange (RustAlloc.W d1) (stack + 32) (G m + BitVec.ofNat 64 o)) := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hq : (G m + BitVec.ofNat 64 o).toNat = (R0 m).toNat + 32 + o := by
    rw [toNat_add_ofNat _ _ (by omega), hg, hr]; omega
  have hmap : (d1.dmem.get? (G m + BitVec.ofNat 64 o)).isSome := by
    have := (r0_map hpre hk).1 (o + 32) (by omega)
    rwa [r0_fa] at this
  rintro (h | h | h)
  · rw [in_blk (P := fun q => d1.dmem.get? q = none) hfr h] at hmap; exact absurd hmap (by decide)
  · exact win_reg hpre (q := G m + BitVec.ofNat 64 o) (by rw [hq]; omega) (by rw [hq]; omega) _
      (by unfold InRange at h; exact h) (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm,
        BitVec.sub_add_cancel])
  · have hW : (RustAlloc.W d1).toNat = (R0 m).toNat + 24 - (stack + 32) := by
      unfold RustAlloc.W; rw [toNat_below (by rw [hsp1, toNat_add_ofNat _ _ (by omega)]; omega), hsp1,
        toNat_add_ofNat _ _ (by omega)]
    rw [inRange_iff (by rw [hW]; omega), hW, hq] at h
    omega

end

end X86.Pilot.NodeAggStepDa
