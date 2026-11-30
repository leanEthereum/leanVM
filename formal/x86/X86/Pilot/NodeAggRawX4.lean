module

public import X86.Pilot.NodeAggRawX3
import all X86.Pilot.NodeAggWalksRaw
public meta import X86.Code.F.Node_aggregate_with
public meta import X86.Sym

/-!
# `Node::__aggregate_with`: a raw leanXMSS claim's copy (287), `RawXOk`

The counters: RSI counts down from 0 to `-nX` (RDI), RBX gets `nX` at the exit (`negS`, `negE`, `negN`); the
destination and the source step by 64 and 2468 (`addL`).
-/

namespace X86.Pilot.NodeAggRaw

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggWalks X86.Code.F.Node_aggregate_with

@[expose] public section

theorem negS (j : Nat) : BinOp.apply .sub .W64 (0 - BitVec.ofNat 64 j) (BitVec.ofNat 64 1) =
    0 - BitVec.ofNat 64 (j + 1) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.sub_sub, ← BitVec.ofNat_add]

theorem negE {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    (0 - BitVec.ofNat 64 a = 0 - BitVec.ofNat 64 b) ↔ a = b := by
  constructor
  · intro h
    have h' := congrArg BitVec.toNat h
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at h'
    omega
  · intro h; rw [h]

theorem negN {a : Nat} : BinOp.apply .sub .W64 0 (0 - BitVec.ofNat 64 a) = BitVec.ofNat 64 a := by
  simp only [BinOp.apply, low_W64, ext_W64]
  show 0#64 - (0#64 - BitVec.ofNat 64 a) = _
  rw [BitVec.zero_sub, BitVec.zero_sub, BitVec.neg_neg]

theorem cmpNeg {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    CmpOp.apply .eq .W64 (0 - BitVec.ofNat 64 a) (0 - BitVec.ofNat 64 b) = decide (a = b) := by
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  exact negE ha hb

theorem addL (P : BitVec 64) {a b c : Nat} (h : a + b = c) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 b) (P + BitVec.ofNat 64 a) = P + BitVec.ofNat 64 c := by
  subst h
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]

variable [XHost] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

/-- **A raw leanXMSS claim** (287 to 287, or past the last to 311). -/
theorem rawXOk : RawXOk F k K Kc D := by
  intro hp hc m hpre j st hA
  have hj := hA.inv.2.1
  have hL := hA.inv.2.2
  have hs := hA.inv.1
  have hnx := nrx_lt hpre
  have hwf := env287 hpre hA rfl
  have hm := match287 hpre hA rfl
  have hdi : (E287 k m st j (PushKit.ptrAt st.data.dmem (fa m 928))).regs .rdi = 0 - BitVec.ofNat 64 (nRx m) :=
    hL.rdi
  have hsi : (E287 k m st j (PushKit.ptrAt st.data.dmem (fa m 928))).regs .rsi = 0 - BitVec.ofNat 64 j := hL.rsi
  ok_split wR287_ok with k0 ax0 cx0 dx0 si0 sp0 r150 ww0 cp0 rg0 k1 ax1 cx1 bx1 dx1 si1 sp1 r151 ww1 cp1 rg1
  walk_open hp wR287 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · have hlt : j + 1 < nRx m := by
      have h := hc1.1
      simp only [SBool.eval, Sym.eval, hdi, hsi, negS, cmpNeg (by omega : nRx m < 2 ^ 63)
        (by omega : j + 1 < 2 ^ 63), Bool.not_eq_true', decide_eq_false_iff_not] at h
      omega
    obtain ⟨hB1, hM1, hP1, hR1⟩ := turn287 hpre hA rfl hm1 ww0 cp0 sp0
    refine .done _ (.inl ⟨hpc1, hB1, hs, hlt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hM1,
      by rw [hP1]; exact hR1⟩)
    · rw [reg_of hm1 ax0]; exact (eval_ptr rfl 768).trans (r0_fa m 736)
    · rw [reg_of hm1 cx0]; exact (eval_ptr rfl 432).trans (r0_fa m 400)
    · rw [reg_of hm1 dx0, hP1]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 64) (st.data.regs.get64 .rdx) = _
      rw [hL.rdx]
      exact addL _ (by omega)
    · exact (reg_all hm1 k0 (q := .rdi) (by simp)).trans hL.rdi
    · rw [reg_of hm1 si0]
      show BinOp.apply .sub .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 1) = _
      rw [hL.rsi, negS]
    · exact (reg_all hm1 k0 (q := .rbx) (by simp)).trans hL.rbx
    · rw [hP1]; exact (reg_all hm1 k0 (q := .rbp) (by simp)).trans hL.rbp
    · exact (reg_all hm1 k0 (q := .r8) (by simp)).trans hL.r8
    · exact (reg_all hm1 k0 (q := .r12) (by simp)).trans hL.r12
    · exact (reg_all hm1 k0 (q := .r13) (by simp)).trans hL.r13
    · rw [reg_of hm1 r150]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 2468) (st.data.regs.get64 .r15) = _
      rw [hL.r15]
      exact addL _ (by omega)
  · have hlt : j + 1 = nRx m := by
      have h := hc1.1
      simp only [SBool.eval, Sym.eval, hdi, hsi, negS, cmpNeg (by omega : nRx m < 2 ^ 63)
        (by omega : j + 1 < 2 ^ 63), Bool.not_eq_false', decide_eq_true_eq] at h
      omega
    obtain ⟨hB1, hM1, hP1, hR1⟩ := turn287 hpre hA rfl hm1 ww1 cp1 sp1
    refine .done _ (.inr ⟨hpc1, hB1, hs, ?_, ?_, ?_, ?_, ?_, hM1, by rw [hP1, ← hlt]; exact hR1⟩)
    · rw [reg_of hm1 bx1]
      show BinOp.apply .sub .W64 (st.data.regs.get64 .rbx)
        (BinOp.apply .sub .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 1)) = _
      rw [hL.rbx, hL.rsi, negS, negN, hlt]
    · rw [hP1]; exact (reg_all hm1 k1 (q := .rbp) (by simp)).trans hL.rbp
    · exact (reg_all hm1 k1 (q := .r8) (by simp)).trans hL.r8
    · exact (reg_all hm1 k1 (q := .r12) (by simp)).trans hL.r12
    · exact (reg_all hm1 k1 (q := .r13) (by simp)).trans hL.r13

end

end X86.Pilot.NodeAggRaw
