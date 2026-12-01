/-
  Rv64mcFaithful.ProofF.Alloc.Deallocate.Empty

  `deallocate` with no hole (label 34, program counter 68): the freed block, its header written, becomes the only
  hole, grown to the heap's end where `check_merge_top` says (`check_merge_bottom` keeps it where it is under
  `DeallocPreC`: at `bottom` the code rewrites the same header), and `first.next` points at it.

  ## Main results

  * `emptyT`
-/

import Rv64mcFaithful.ProofF.Alloc.Deallocate.Merge

namespace Rv64mc.ProofF.Alloc.Deallocate

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.AllocateFirstFit
open Rv64mc.GenF.LinkedListAllocator.Hole.HoleList.Deallocate (Link tmpl)

variable {env : EnvH} {l : HoleList} {regs : Reg → Word} {m : MachineState} {top Sw : Word}
variable {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {ret : Word} {Q : State rvIsa → Prop} {rest : List Frame}

set_option rv_sym.heap true in
-- `emptyT` measured 173k heartbeats (pilot P0, `pilot-costs.md`): one executor run with the header stores.
set_option maxHeartbeats 260000 in
/-- **No hole**: the freed block becomes the only hole. -/
theorem emptyT (hp : p[i]? = some (tmpl L))
    (hC : CtxD env l regs m top Sw (m.getMem (regs .x10 + 0x0000000000000018#64)))
    (hk : ∀ r' m', HoldsTH.post env (DeallocPost l) (DeallocW env l) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hnil : l.holes = []) {R : Reg → Word}
    (hR : AbiRegs (top + 18446744073709551536#64) regs R ∧ R .x1 = ret ∧ R .x10 = regs .x10 ∧ R .x11 = Sw ∧
      R .x12 = regs .x12 ∧ R .x14 = regs .x11) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 68, ret, top⟩ :: rest,
      R, (m.setMem (regs .x11) Sw).setMem (regs .x11 + 0x0000000000000008#64) 0x0000000000000000#64⟩ := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15⟩ := hC.nums
  obtain ⟨p1, p2, p3, p4, p5, -, p7, p8, -⟩ := hC.ptr
  have wb : (m.getMem (regs .x10 + 0x0000000000000010#64)).toNat = l.bottom := by
    rw [← memNat_word, show (regs .x10 + 0x0000000000000010#64).toNat = (regs .x10).toNat + 16 by
      rw [BitVec.toNat_add]; simp; omega, p5]
  have hres : l.deallocate (regs .x11).toNat (alignSize (regs .x13).toNat) =
      some ⟨[checkMergeTop ⟨(regs .x11).toNat, Sw.toNat⟩ l.top], l.bottom, l.top⟩ := by
    simp only [HoleList.deallocate, hnil, ← hC.size, checkMergeBottom_eq (h := ⟨(regs .x11).toNat, Sw.toNat⟩) p4]
  have he : (regs .x11 + Sw).toNat = (regs .x11).toNat + Sw.toNat := by rw [BitVec.toNat_add]; omega
  have ha : ((regs .x11 + Sw + 7#64 &&& 18446744073709551608#64) + 16#64).toNat =
      (regs .x11).toNat + Sw.toNat + 16 := by
    have := toNat_and_neg (regs .x11 + Sw + 7#64) 8#64 (by decide)
    rw [show (0#64 - 8#64 : Word) = 18446744073709551608#64 by decide] at this
    rw [BitVec.toNat_add, this, BitVec.toNat_add, he]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  have hal : alignUp ((regs .x11).toNat + Sw.toNat) 8 = (regs .x11).toNat + Sw.toNat := alignUp_eight (by omega)
  have hW : ∀ a : Word, (regs .x11).toNat ≤ a.toNat → a.toNat < (regs .x11).toNat + Sw.toNat →
      DeallocW env l regs m a := fun a h1 h2 => .inr (.inr (.inr (.inl ⟨h1, by
        simp only [freed, Hole.stop]; rw [← hC.size]; omega⟩)))
  have w1 : 0xa0000000 ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 32 ≤ 0xc0000000 ∧ (regs .x10).toNat % 8 = 0 := by
    omega
  have w2 : 0x10000000 ≤ (regs .x11).toNat ∧ (regs .x11).toNat + 16 ≤ 0x78000000 ∧ (regs .x11).toNat % 8 = 0 := by
    omega
  have w3 : 0x10000000 ≤ (m.getMem (regs .x10 + 0x0000000000000010#64)).toNat ∧
      (m.getMem (regs .x10 + 0x0000000000000010#64)).toNat + 16 ≤ 0x78000000 := by
    rw [wb]; omega
  have w4 : (m.getMem (regs .x10 + 0x0000000000000018#64)).toNat ≤ 0x78000000 := by omega
  rv_introT hR
  have he' : (m.getMem (regs .x10 + 0x0000000000000010#64) + (Sw + regs .x11 -
      m.getMem (regs .x10 + 0x0000000000000010#64))).toNat = (regs .x11).toNat + Sw.toNat := by
    rw [show ∀ a b c : Word, a + (b + c - a) = c + b from fun a b c => by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub]; omega, he]
  have ha' : ((m.getMem (regs .x10 + 0x0000000000000010#64) + (Sw + regs .x11 -
      m.getMem (regs .x10 + 0x0000000000000010#64)) + 7#64 &&& 18446744073709551608#64) + 16#64).toNat =
      (regs .x11).toNat + Sw.toNat + 16 := by
    rw [show ∀ a b c : Word, a + (b + c - a) = c + b from fun a b c => by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_sub]; omega, ha]
  rv_symT hp
  all_goals try first
    | exact noCodeH hC.win (by simp only [MachineState.code_setMem]) (inWindow_iff.2 (by aff_omega))
    | (simp only [MachineState.code_setMem]; done)
  -- not at `bottom`: past the heap's end, a header short of it, grown to it
  · show FrameW _ m _
    rv_frameW
    all_goals first | exact .inr (.inl rfl) | exact hW _ (by aff_omega) (by aff_omega)
  · rv_staticH
    all_goals first | exact hC.stat | aff_omega
  · rw [BitVec.le_def, he, n14] at hc
    rw [hres, checkMergeTop_eq (by simp only [Hole.stop, hal]; omega)]
    refine ⟨⟨?_, ?_, ?_⟩, rfl, hC.size⟩ <;> (try show memNat _ _ = 0) <;> mem_rd <;> rfl
  · show FrameW _ m _
    rv_frameW
    all_goals first | exact .inr (.inl rfl) | exact hW _ (by aff_omega) (by aff_omega)
  · rv_staticH
    all_goals first | exact hC.stat | aff_omega
  · rw [BitVec.le_def, ha, n14] at hc
    rw [hres, checkMergeTop_eq (by simp only [Hole.stop, hal]; omega)]
    refine ⟨⟨?_, ?_, ?_⟩, rfl, hC.size⟩ <;> (try show memNat _ _ = 0) <;> mem_rd <;> rfl
  · show FrameW _ m _
    rv_frameW
    all_goals first | exact .inr (.inl rfl) | exact hW _ (by aff_omega) (by aff_omega)
  · rv_staticH
    all_goals first | exact hC.stat | aff_omega
  · rw [BitVec.lt_def, he, n14] at hc_2
    rw [BitVec.lt_def, ha, n14] at hc
    rw [hres, checkMergeTop_grow (by simp only [Hole.stop]; omega) (by simp only [Hole.stop, hal]; omega)]
    refine ⟨⟨?_, ?_, ?_⟩, rfl, hC.size⟩ <;> (try show memNat _ _ = 0) <;> mem_rd
    · rfl
    · simp only [Hole.stop, BitVec.toNat_sub, BitVec.toNat_add, n14]; omega
    · rfl
  -- at `bottom`: the same header rewritten there
  all_goals
    have hpb : (regs .x11).toNat = l.bottom := by
      have h1 := hc_1
      rw [BitVec.lt_def, BitVec.toNat_add, wb] at h1
      simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h1
      omega
  · show FrameW _ m _
    rv_frameW
    all_goals first | exact .inr (.inl rfl) | exact hW _ (by aff_omega) (by aff_omega)
  · rv_staticH
    all_goals first | exact hC.stat | aff_omega
  · rw [BitVec.le_def, ha', n14] at hc
    rw [hres, checkMergeTop_eq (by simp only [Hole.stop, hal]; omega)]
    refine ⟨⟨?_, ?_, ?_⟩, rfl, hC.size⟩ <;> (try show memNat _ _ = 0) <;> mem_rd
    · dsimp only; omega
    · simp only [BitVec.toNat_sub, BitVec.toNat_add, wb]; omega
    · rfl
  · show FrameW _ m _
    rv_frameW
    all_goals first | exact .inr (.inl rfl) | exact hW _ (by aff_omega) (by aff_omega)
  · rv_staticH
    all_goals first | exact hC.stat | aff_omega
  · rw [BitVec.lt_def, he', n14] at hc_2
    rw [BitVec.lt_def, ha', n14] at hc
    rw [hres, checkMergeTop_grow (by simp only [Hole.stop]; omega) (by simp only [Hole.stop, hal]; omega)]
    refine ⟨⟨?_, ?_, ?_⟩, rfl, hC.size⟩ <;> (try show memNat _ _ = 0) <;> mem_rd
    · dsimp only; omega
    · rw [BitVec.toNat_sub, he', BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_add, wb, n14]
      simp only [Hole.stop]; omega
    · rfl
  · show FrameW _ m _
    rv_frameW
    all_goals first | exact .inr (.inl rfl) | exact hW _ (by aff_omega) (by aff_omega)
  · rv_staticH
    all_goals first | exact hC.stat | aff_omega
  · rw [BitVec.le_def, he', n14] at hc
    rw [hres, checkMergeTop_eq (by simp only [Hole.stop, hal]; omega)]
    refine ⟨⟨?_, ?_, ?_⟩, rfl, hC.size⟩ <;> (try show memNat _ _ = 0) <;> mem_rd
    · dsimp only; omega
    · simp only [BitVec.toNat_sub, BitVec.toNat_add, wb]; omega
    · rfl

end Rv64mc.ProofF.Alloc.Deallocate
