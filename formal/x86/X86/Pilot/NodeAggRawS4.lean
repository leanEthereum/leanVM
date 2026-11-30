module

public import X86.Pilot.NodeAggRawS3
import all X86.Pilot.NodeAggWalksRaw
public meta import X86.Code.F.Node_aggregate_with
public meta import X86.Sym

/-!
# `Node::__aggregate_with`: a raw leanSPHINCS claim's copy (362), `RawSOk`

RSI counts down from 0 to `-nS` (R13), R8 gets `nS` at the exit; the destination and the source step by 64 and 7804.
-/

namespace X86.Pilot.NodeAggRaw

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggWalks X86.Code.F.Node_aggregate_with

@[expose] public section

variable [XHost] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

/-- **A raw leanSPHINCS claim** (362 to 362, or past the last to 383). -/
theorem rawSOk : RawSOk F k K Kc D := by
  intro hp hc m hpre j st hA
  have hj := hA.inv.2.1
  have hL := hA.inv.2.2
  have hs := hA.inv.1
  have hns := nrs64 hpre
  have hwf := env362 hpre hA rfl
  have hm := match362 hpre hA rfl
  have h13 : (E362 k m st j (PushKit.ptrAt st.data.dmem (fa m 928))).regs .r13 = 0 - BitVec.ofNat 64 (nRs m) :=
    hL.r13
  have hsi : (E362 k m st j (PushKit.ptrAt st.data.dmem (fa m 928))).regs .rsi = 0 - BitVec.ofNat 64 j := hL.rsi
  ok_split wR362_ok with k0 ax0 cx0 dx0 si0 sp0 r150 ww0 cp0 rg0 k1 ax1 cx1 r81 dx1 si1 sp1 r151 ww1 cp1 rg1
  walk_open hp wR362 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · have hlt : j + 1 < nRs m := by
      have h := hc1.1
      simp only [SBool.eval, Sym.eval, h13, hsi, negS, cmpNeg (by omega : nRs m < 2 ^ 63)
        (by omega : j + 1 < 2 ^ 63), Bool.not_eq_true', decide_eq_false_iff_not] at h
      omega
    obtain ⟨hB1, hM1, hP1, hR1⟩ := turn362 hpre hA rfl hm1 ww0 cp0 sp0
    have hbp : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp := reg_all hm1 k0 (q := .rbp) (by simp)
    refine .done _ (.inl ⟨hpc1, hB1, hs, hlt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [hbp]; exact hM1,
      by rw [hP1]; exact hR1⟩)
    · rw [reg_of hm1 ax0]; exact (eval_ptr rfl 768).trans (r0_fa m 736)
    · rw [reg_of hm1 cx0]; exact (eval_ptr rfl 432).trans (r0_fa m 400)
    · rw [reg_of hm1 dx0, hP1]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 64) (st.data.regs.get64 .rdx) = _
      rw [hL.rdx]
      exact addL _ (by omega)
    · rw [reg_of hm1 si0]
      show BinOp.apply .sub .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 1) = _
      rw [hL.rsi, negS]
    · rw [hP1]; exact (reg_all hm1 k0 (q := .rdi) (by simp)).trans hL.rdi
    · exact (reg_all hm1 k0 (q := .r8) (by simp)).trans hL.r8
    · exact (reg_all hm1 k0 (q := .rbx) (by simp)).trans hL.rbx
    · exact (reg_all hm1 k0 (q := .r12) (by simp)).trans hL.r12
    · exact (reg_all hm1 k0 (q := .r13) (by simp)).trans hL.r13
    · exact (reg_all hm1 k0 (q := .r14) (by simp)).trans hL.r14
    · rw [reg_of hm1 r150]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 7804) (st.data.regs.get64 .r15) = _
      rw [hL.r15]
      exact addL _ (by omega)
  · have hlt : j + 1 = nRs m := by
      have h := hc1.1
      simp only [SBool.eval, Sym.eval, h13, hsi, negS, cmpNeg (by omega : nRs m < 2 ^ 63)
        (by omega : j + 1 < 2 ^ 63), Bool.not_eq_false', decide_eq_true_eq] at h
      omega
    obtain ⟨hB1, hM1, hP1, hR1⟩ := turn362 hpre hA rfl hm1 ww1 cp1 sp1
    have hbp : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp := reg_all hm1 k1 (q := .rbp) (by simp)
    refine .done _ (.inr ⟨hpc1, hB1, hs, (reg_all hm1 k1 (q := .rbx) (by simp)).trans hL.rbx, ?_,
      (reg_all hm1 k1 (q := .r12) (by simp)).trans hL.r12, by rw [hbp]; exact hM1, by rw [hP1, ← hlt]; exact hR1⟩)
    rw [reg_of hm1 r81]
    show BinOp.apply .sub .W64 (st.data.regs.get64 .r8)
      (BinOp.apply .sub .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 1)) = _
    rw [hL.r8, hL.rsi, negS, negN, hlt]

end

end X86.Pilot.NodeAggRaw
