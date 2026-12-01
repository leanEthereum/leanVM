module

public import X86.Pilot.DRdKit

/-!
# `round`'s geometry: the frame, the stack and the entry's layout

`geo`: the frame `B m` (152 below the return address) and the stack window `W K m` as numbers. `lay0`: the entry's
layout (`Lay`) with the four blocks. `Lay.ap`: two ranges of a layout.
-/

namespace X86.Pilot.DRd

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees
open X86.Pilot.ADCallees.RoundAD (selfOf msOf csOf uOf mOf hdrs blks)

@[expose] public section

variable [AllocModel] {K : Nat} {m : MachineData}

theorem lay_len (ps : List (BitVec 64 × Nat)) : (Fx K m ++ (base, size) :: ps).length = 7 + ps.length := by
  simp only [Fx, List.length_append, List.length_cons, List.length_nil]
  omega

/-- Two ranges of a layout. -/
theorem Lay.ap {d : DataMem} {ps : List (BitVec 64 × Nat)} (h : Lay K m d ps) {i j : Nat} (hij : i < j)
    (hj : j < 7 + ps.length) :
    SepR ((Fx K m ++ (base, size) :: ps)[i]'(by rw [lay_len]; omega))
      ((Fx K m ++ (base, size) :: ps)[j]'(by rw [lay_len]; omega)) :=
  List.pairwise_iff_getElem.mp h.sep i j (by rw [lay_len]; omega) (by rw [lay_len]; omega) hij

/-- A vector's block: data memory, not wrapping, live at its size. -/
theorem blk_ok {d : DataMem} {v : BitVec 64} (hv : VecAt d v 16) :
    Mapped d (blkR d v 16).1 (blkR d v 16).2 ∧ NoWrap (blkR d v 16).1 (blkR d v 16).2 ∧
      ((blkR d v 16).2 ≠ 0 → live d (blkR d v 16).1 = some (blkR d v 16).2) := by
  unfold blkR blkAt
  dsimp only
  split
  · exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), by unfold NoWrap; have := (ptrAt d v).isLt; omega,
      fun h => absurd rfl h⟩
  · next h0 =>
    obtain ⟨-, o2, o3, o4, -, -⟩ := hv.own h0
    exact ⟨o3, o4, fun _ => o2⟩

variable [XHostV]

/-- **The frame and the stack as numbers.** -/
theorem geo (hpre : Pre K m) :
    (B m).toNat + 152 = (rspOf m).toNat ∧ (W K m).toNat + stack + K = (rspOf m).toNat ∧
      (rspOf m).toNat + 8 ≤ 2 ^ 64 ∧ 784 ≤ K ∧ stack + K ≤ (rspOf m).toNat := by
  have h1 := hpre.rd.stk.sp
  have h2 := hpre.rd.stk.wNw
  have hk := hpre.kLo
  unfold NoWrap at h2
  obtain ⟨hw, -⟩ := hpre.rd.stk.nat
  refine ⟨?_, by omega, by omega, hk, h1⟩
  unfold B
  rw [toNat_below (by omega)]
  omega

/-- The frame is data memory. -/
theorem frameB (hpre : Pre K m) : Mapped m.dmem (B m) 160 ∧ NoWrap (B m) 160 := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  exact part_ok hpre.rd.stk.wMap hpre.rd.stk.wNw (Kept.refl _) (by omega) (by omega)

/-- **The entry's layout.** -/
theorem lay0 (hpre : Pre K m) : Lay K m m.dmem (blks m) := by
  have hs : Sep (L0 K m) := sep0 hpre
  have hv := hpre.rd.vec
  have hb : ∀ r ∈ blks m, ∃ v ∈ hdrs m, r = blkR m.dmem v 16 := fun r hr => by
    simp only [blks, List.mem_map] at hr
    obtain ⟨v, hv, rfl⟩ := hr
    exact ⟨v, hv, rfl⟩
  have hh := hpre.rd.hMap
  have hst := hpre.rd.stk
  refine ⟨sep_perm hs ?_, ?_, ?_, ?_, ?_, fun _ _ _ => rfl⟩
  · show List.Perm ([(selfOf m, 232), (msOf m, 24), (csOf m, 24), (uOf m, 24), (mOf m, 24)] ++
      ([blkR m.dmem (msOf m) 16, blkR m.dmem (csOf m) 16, blkR m.dmem (uOf m) 16, blkR m.dmem (mOf m) 16] ++
        [(W K m, stack + K + 8), (base, size)]))
      ([(selfOf m, 232), (msOf m, 24), (csOf m, 24), (uOf m, 24), (mOf m, 24)] ++
        ([(W K m, stack + K + 8), (base, size)] ++
          [blkR m.dmem (msOf m) 16, blkR m.dmem (csOf m) 16, blkR m.dmem (uOf m) 16, blkR m.dmem (mOf m) 16]))
    exact List.Perm.append_left _ List.perm_append_comm
  · intro r hr
    simp only [Fx, List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hpre.rd.sMap, hpre.rd.sNw⟩
    · exact hh _ (by simp [hdrs])
    · exact hh _ (by simp [hdrs])
    · exact hh _ (by simp [hdrs])
    · exact hh _ (by simp [hdrs])
    · exact ⟨hst.wMap, hst.wNw⟩
  · intro r hr
    obtain ⟨v, hvm, rfl⟩ := hb r hr
    exact ⟨(blk_ok (hv v hvm)).1, (blk_ok (hv v hvm)).2.1⟩
  · intro r hr i hi
    exact .inl ⟨r, hr, by
      unfold InRange
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      obtain ⟨v, hvm, rfl⟩ := hb r hr
      have hn := (blk_ok (hv v hvm)).2.1
      unfold NoWrap at hn
      omega⟩
  · intro r hr
    obtain ⟨v, hvm, rfl⟩ := hb r hr
    exact (blk_ok (hv v hvm)).2.2

end

end X86.Pilot.DRd
