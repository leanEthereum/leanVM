module

public import X86.Pilot.ADX2
public import X86.Pilot.STHLvKit

/-!
# `aggregate_deferred_claims`'s exit: the result

`hBlksOf_congr`, `hints_mv`: the hints read at a copy of their header; `out_keep`: the result (`OutAt`) through writes
that keep its slot and its blocks.
-/

namespace X86.Pilot.ADX

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.SampleVecModel
open X86.Pilot.ADKit X86.Pilot.ADCallPre X86.Pilot.ADGrind X86.Pilot.ADLow X86.Pilot.ADHigh X86.Pilot.STHPush

@[expose] public section

/-- The result's streams. -/
def hOut (nm ns : List UInt8) (r : Out) : List Strm := hPush (hPush [] nm r.msgs) ns [r.value]

theorem hBlksOf_congr {d : DataMem} {v v' : BitVec 64} (hc : word d v' = word d v) (hp : ptrAt d v' = ptrAt d v)
    (hs : List Strm) : hBlksOf d v' hs = hBlksOf d v hs := by
  unfold hBlksOf hBlks sEnt hEnt
  rw [blkR_eq hc hp, hp]

section
variable [AllocModel]

/-- **The hints at a copy of their header.** -/
theorem hints_mv {d : DataMem} {v v' : BitVec 64} {hs : List Strm} (h : HintsAt d v hs)
    (hc : word d v' = word d v) (hp : ptrAt d v' = ptrAt d v) (hl : lenAt d v' = lenAt d v)
    (ha : capAt d v ≠ 0 → Apart (ptrAt d v) (capAt d v * 48) v' 24) : HintsAt d v' hs := by
  obtain ⟨hV, hn, he⟩ := hintsAt_iff.mp h
  refine hintsAt_iff.mpr ⟨vec_move hV hc hp hl (fun h0 => ⟨(hV.own h0).2.2.1, rfl⟩) ha, by rw [hl, hn],
    fun i hi => ?_⟩
  have e : hEnt d v' i = hEnt d v i := by unfold hEnt; rw [hp]
  rw [e]
  exact he i hi

/-- **A vector at a copy of its header.** -/
theorem vec_mv {d : DataMem} {v v' : BitVec 64} (h : VecAt d v 16) (hc : word d v' = word d v)
    (hp : ptrAt d v' = ptrAt d v) (hl : lenAt d v' = lenAt d v)
    (ha : capAt d v ≠ 0 → Apart (ptrAt d v) (capAt d v * 16) v' 24) :
    VecAt d v' 16 ∧ vecV d v' = vecV d v ∧ blkR d v' 16 = blkR d v 16 := by
  refine ⟨vec_move h hc hp hl (fun h0 => ⟨(h.own h0).2.2.1, rfl⟩) ha, ?_, blkR_eq hc hp 16⟩
  unfold vecV
  rw [hp, hl]

/-- **The result through writes** that keep its slot, its blocks and their entries. -/
theorem out_keep {d d' : DataMem} {o : BitVec 64} {nm ns : List UInt8} {r : Out} (h : OutAt d o nm ns r)
    (hsep : ADCallees.Sep (hBlksOf d o (hOut nm ns r))) (hk : KB d d' o 64)
    (hb : ∀ x ∈ hBlksOf d o (hOut nm ns r), BK d d' x) (hc : BK d d' (blkR d (o + 24#64) 16)) :
    OutAt d' o nm ns r ∧ hBlksOf d' o (hOut nm ns r) = hBlksOf d o (hOut nm ns r) ∧
      blkR d' (o + 24#64) 16 = blkR d (o + 24#64) 16 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨k1, k2⟩ := hints_keep h1 hsep (fun i hi => hk i (by omega)) hb
  have k24 : KB d d' (o + 24#64) 24 := fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hk _ (by omega)
  obtain ⟨c1, p1, l1⟩ := hdr_at (x := o + 24#64) (x' := o + 24#64) k24 (Nat.le_refl _)
  refine ⟨⟨k1, STHPush.vec_keep h2 (by decide) k24 hc, ?_, ?_⟩, k2, blkR_eq c1 p1 16⟩
  · unfold vecV at h3 ⊢
    rw [p1, l1, ← h3]
    refine elV_keep fun i hi => ?_
    have hle := h2.le
    have h0 : capAt d (o + 24#64) ≠ 0 := by omega
    rw [blk_of h0] at hc
    exact (hc (Nat.mul_ne_zero h0 (by decide))).1 i (by omega)
  · rw [← h4]
    refine word128_congr fun j hj => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hk _ (by omega)

end

end

end X86.Pilot.ADX
