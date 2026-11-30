module

public import X86.Pilot.FvPHC8

/-!
# `leanvm_fv_prove`'s guest: `grow_one` on the groups' vector, its precondition and frame

`cN_eval`, `cF_eval`: `w274`'s conditions. `gG`: `grow_one`'s precondition's facts at `w274`'s call (the header in the
frame, the groups' buffer not data memory at the entry). `gxG`: what it writes; `gxG_fresh`, `gxG_wr`, `gxG_data`.
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees
open X86.Pilot.DropCoord (bufB szOf capOf ptrOf lenOf mem_buf SameB)
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.FvPG (w1_nat win_q2)
open X86.Pilot.FvPHCWalks

@[expose] public section

theorem cN_eval [Labels] (env : Sym.Env) : cN.eval env = (env.regs .rax == 0#64) := by
  show (low .W64 (BinOp.apply .and .W64 (env.regs .rax) (env.regs .rax)) == low .W64 (BitVec.ofNat 64 0)) = _
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]

theorem cF_eval [Labels] (env : Sym.Env) : cF.eval env = !(env.regs .rbp == env.load 0 6400 8) := by
  show (!(low .W64 (env.regs .rbp) == low .W64 (env.load 0 6400 8))) = _
  simp only [low_W64]

section
variable [XHost] [AllocModel] {K Kn : Nat} {M : Ms} {m : MachineData}

/-- **`grow_one`'s writes** on the groups' vector. -/
def gxG (m : MachineData) (d1 d2 : MachineData) (q : BitVec 64) : Prop :=
  InRange (fa m 6384) 16 q ∨ InRange (ptrAt d1.dmem (fa m 6384)) (blkAt d1.dmem (fa m 6384) 32) q ∨
    InRange (ptrAt d2.dmem (fa m 6384)) (ncap 32 (capAt d1.dmem (fa m 6384)) * 32) q ∨
    InRange base size q ∨ InRange (GrowOne.W d1) (stack + 216) q

/-- **`grow_one`'s precondition's facts** on the groups' vector. -/
theorem gG (hpre : Pre K Kn M m) {d1 : MachineData} {F : List (BitVec 64 × Nat)} {hs : List (Nat × List HintV)}
    (hS : HS m d1.dmem F) (hh : HintsAt d1.dmem (fa m 6384) hs) (hk1 : Kept m.dmem d1.dmem)
    (hsp1 : rspOf d1 = G m - 8#64) (hc32 : capAt d1.dmem (fa m 6384) < 2 ^ 32) :
    ncap 32 (capAt d1.dmem (fa m 6384)) * 32 ≤ 2 ^ 63 - 8 ∧ stack + 216 ≤ (rspOf d1).toNat ∧
      (rspOf d1).toNat % 16 = 8 ∧ Mapped d1.dmem (GrowOne.W d1) (stack + 224) ∧
      NoWrap (GrowOne.W d1) (stack + 224) ∧ Apart (GrowOne.W d1) (stack + 224) base size ∧
      Mapped d1.dmem (fa m 6384) 24 ∧ NoWrap (fa m 6384) 24 ∧ Apart (fa m 6384) 24 base size ∧
      Apart (fa m 6384) 24 (GrowOne.W d1) (stack + 224) ∧
      (capAt d1.dmem (fa m 6384) ≠ 0 →
        Apart (ptrAt d1.dmem (fa m 6384)) (capAt d1.dmem (fa m 6384) * 32) (GrowOne.W d1) (stack + 224)) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, -⟩ := nums hpre
  have hkl := hpre.kLo
  have hkn := hpre.kN
  unfold frame at hkl
  have g8 := FvPNode.g8_nat hpre
  have hw1 := w1_nat hpre hsp1
  have hal := hpre.al
  have f := FvPNode.fa_nat hpre (o := 6384) (by omega)
  have s := FvPPg.sub_win hpre hk1 (w := GrowOne.W d1) (k := stack + 224) (by rw [hw1, n4]; omega)
    (by rw [hw1]; omega)
  have s0 := FvPPg.sub_win hpre (Kept.refl _) (w := GrowOne.W d1) (k := stack + 224) (by rw [hw1, n4]; omega)
    (by rw [hw1]; omega)
  have hsp' : (rspOf d1).toNat = (rspOf m).toNat - 19664 := by rw [hsp1, g8]
  refine ⟨?_, by rw [hsp']; omega, by rw [hsp']; omega, s.1, s.2.1, s.2.2, ?_, by unfold NoWrap; rw [f]; omega,
    by unfold Apart; rw [f]; rw [n4] at n9; omega, by unfold Apart; rw [f, hw1]; omega, fun h0 => ?_⟩
  · unfold ncap GrowAmortized.minNZ
    simp only [show (32 : Nat) ≠ 1 from by decide, show (32 : Nat) < 1025 from by decide, ite_false, ite_true]
    omega
  · have := (reg0 hpre hk1).1.shift (o := 6384 + 16) (n' := 24) (by decide)
    rwa [FvPOut.fa_ptr] at this
  · obtain ⟨-, hQ⟩ := hints_own hS hh h0
    exact ByteVecKit.fresh_apart (fun i hi => hQ.2.2.2.2.2.2 i hi) hQ.2.2.2.1 s0.1
      (Nat.mul_pos (Nat.pos_of_ne_zero h0) (by decide)) (by omega)

omit [XHost] in
/-- **The two buffers**: not data memory at the entry. -/
theorem gxG_fresh {d1 d2 : MachineData} {F : List (BitVec 64 × Nat)} {hs : List (Nat × List HintV)}
    (hS : HS m d1.dmem F) (hh : HintsAt d1.dmem (fa m 6384) hs) (hk1 : Kept m.dmem d1.dmem)
    (hMv : GrowKit.Moved d1.dmem d2.dmem (ptrAt d1.dmem (fa m 6384)) (blkAt d1.dmem (fa m 6384) 32)
      (ptrAt d2.dmem (fa m 6384)) (ncap 32 (capAt d1.dmem (fa m 6384)) * 32) 8)
    {q : BitVec 64} (h : InRange (ptrAt d1.dmem (fa m 6384)) (blkAt d1.dmem (fa m 6384) 32) q ∨
      InRange (ptrAt d2.dmem (fa m 6384)) (ncap 32 (capAt d1.dmem (fa m 6384)) * 32) q) :
    m.dmem.get? q = none := by
  have old : InRange (ptrAt d1.dmem (fa m 6384)) (blkAt d1.dmem (fa m 6384) 32) q → m.dmem.get? q = none :=
    fun h => by
      obtain ⟨j, hj, rfl⟩ := ByteVecKit.of_inRange h
      have h0 : capAt d1.dmem (fa m 6384) ≠ 0 := fun e => by
        unfold blkAt at hj; rw [ite_eq_left_of_eq_true _ _ (eq_true e)] at hj; omega
      exact (blk_old hS hh h0).2.2.2.2.2.2.2 j hj
  rcases h with h | h
  · exact old h
  · obtain ⟨j, hj, rfl⟩ := ByteVecKit.of_inRange h
    by_cases hin : InRange (ptrAt d1.dmem (fa m 6384)) (blkAt d1.dmem (fa m 6384) 32)
      (ptrAt d2.dmem (fa m 6384) + BitVec.ofNat 64 j)
    · exact old hin
    · exact ByteVecKit.none_of_kept hk1 (hMv.2.2.2.2.2.2.1 j hj hin)

/-- **`grow_one`'s writes**: writable or not data memory at the entry, off the caller's words. -/
theorem gxG_wr (hpre : Pre K Kn M m) {d1 d2 : MachineData} {F : List (BitVec 64 × Nat)}
    {hs : List (Nat × List HintV)} (hS : HS m d1.dmem F) (hh : HintsAt d1.dmem (fa m 6384) hs)
    (hk1 : Kept m.dmem d1.dmem) (hsp1 : rspOf d1 = G m - 8#64)
    (hMv : GrowKit.Moved d1.dmem d2.dmem (ptrAt d1.dmem (fa m 6384)) (blkAt d1.dmem (fa m 6384) 32)
      (ptrAt d2.dmem (fa m 6384)) (ncap 32 (capAt d1.dmem (fa m 6384)) * 32) 8)
    {q : BitVec 64} (h : gxG m d1 d2 q) :
    (InAny (wrL K m) q ∨ m.dmem.get? q = none) ∧ ∀ j < 56, q ≠ SA m + BitVec.ofNat 64 j := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, -⟩ := nums hpre
  have hkl := hpre.kLo
  unfold frame at hkl
  have hw1 := w1_nat hpre hsp1
  have hb := base_nw (self := ‹AllocModel›)
  rw [NoWrap] at hb
  have f := FvPNode.fa_nat hpre (o := 6384) (by omega)
  rcases h with h | h | h | h | h
  · rw [inRange_iff (by rw [f]; omega), f] at h
    exact FvPG.win_q hpre (by omega) (by omega)
  · exact FvPG.none_wr hpre (gxG_fresh hS hh hk1 hMv (.inl h))
  · exact FvPG.none_wr hpre (gxG_fresh hS hh hk1 hMv (.inr h))
  · refine ⟨.inl ⟨(base, size), by simp [wrL], h⟩, fun j hj e => ?_⟩
    have hsa : (SA m).toNat = (rspOf m).toNat - 48 := toNat_below (c := 48) (by omega)
    have : (SA m + BitVec.ofNat 64 j).toNat = (rspOf m).toNat - 48 + j :=
      (toNat_add_ofNat _ _ (by rw [hsa]; omega)).trans (by rw [hsa])
    rw [e, inRange_iff hb, this] at h
    rw [n4] at n9
    omega
  · rw [inRange_iff (by rw [hw1]; omega), hw1] at h
    exact win_q2 hpre (by rw [n4]; omega) (by omega)

/-- **The header and the window**: data memory at the entry. -/
theorem gxG_data (hpre : Pre K Kn M m) {d1 : MachineData} (hsp1 : rspOf d1 = G m - 8#64) {q : BitVec 64}
    (h : InRange (fa m 6384) 16 q ∨ InRange (GrowOne.W d1) (stack + 216) q) : (m.dmem.get? q).isSome := by
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  have hkl := hpre.kLo
  unfold frame at hkl
  have hw1 := w1_nat hpre hsp1
  have f := FvPNode.fa_nat hpre (o := 6384) (by omega)
  rcases h with h | h
  · rw [inRange_iff (by rw [f]; omega), f] at h
    exact win_data hpre ⟨by rw [n4]; omega, by omega⟩
  · rw [inRange_iff (by rw [hw1]; omega), hw1] at h
    exact win_data hpre ⟨by rw [n4]; omega, by omega⟩

end

end

end X86.Pilot.FvPH
