module

public import X86.Pilot.CoarsenAlloc

/-!
# `gkr::coarsen`: the head's environment and the divisions' values

`EH`: the frame, range `j`, `out`, the slot after the elements (`sl`); `EH_ok` its well-formedness and the head's
match. `cS_eval`, `eS_eval`: the walks' quotients as `div_ceil` and the floor division.
-/

namespace X86.Pilot.Coarsen

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Pilot.PushKit
  X86.Pilot.PushLoopKit
open X86.Pilot.CoarsenWalks X86.Code.F.Gkr_coarsen_2f593fe4

@[expose] public section

theorem cdiv_lt {s b : Nat} (hs : s < 2 ^ 64) (hb : b ≠ 0) : cdiv s b < 2 ^ 64 := by
  unfold cdiv
  split
  · have := Nat.div_le_self s b; omega
  · next h =>
    have h2 : 2 ≤ b := by
      rcases Nat.lt_or_ge b 2 with h' | h'
      · exfalso
        apply h
        rw [show b = 1 by omega, Nat.mod_one]
      · exact h'
    have : s / b ≤ s / 2 := Nat.div_le_div_left h2 (by decide)
    have : s / 2 < 2 ^ 63 := by omega
    omega

/-- **`div_ceil` as the walk computes it**. -/
theorem cS_eval [Labels] (E : Env) {s : BitVec 64} {b : Nat} (hb0 : b ≠ 0) (hb : (E.regs .r14).toNat = b)
    (hs : E.load 1 0 8 = s) : cS.eval E = BitVec.ofNat 64 (cdiv s.toNat b) := by
  have hl := cdiv_lt s.isLt hb0
  have hq : (BinOp.apply .udiv .W64 s (E.regs .r14)).toNat = s.toNat / b := by
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_udiv, hb]
  have hr : (BinOp.apply .umod .W64 s (E.regs .r14)).toNat = s.toNat % b := by
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_umod, hb]
  show BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (BinOp.apply .udiv .W64 (E.load 1 0 8) (E.regs .r14))
    (BitVec.ofNat 64 18446744073709551615)) (if CmpOp.apply .ult .W64 (BinOp.apply .umod .W64 (E.load 1 0 8)
      (E.regs .r14)) (BitVec.ofNat 64 1) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
  rw [hs, ultN, hr]
  generalize BinOp.apply .udiv .W64 s (E.regs .r14) = q at hq ⊢
  have hql : s.toNat / b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) s.isLt
  unfold cdiv at hl ⊢
  by_cases h0 : s.toNat % b = 0
  · simp only [h0, Nat.add_zero, show (0 : Nat) < (BitVec.ofNat 64 1).toNat by decide, decide_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub, BitVec.toNat_ofNat]
    rw [hq]
    omega
  · have hc : decide (s.toNat % b < (BitVec.ofNat 64 1).toNat) = false := by simp; omega
    simp only [hc, h0, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub, BitVec.toNat_ofNat]
    rw [hq]
    omega

theorem eS_eval [Labels] (E : Env) {e : BitVec 64} {b : Nat} (hb : (E.regs .r14).toNat = b)
    (he : E.load 1 8 8 = e) : eS.eval E = BitVec.ofNat 64 (e.toNat / b) := by
  show BinOp.apply .udiv .W64 (E.load 1 8 8) (E.regs .r14) = _
  rw [he]
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_udiv, hb, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) e.isLt)).symm

variable [AllocModel] [XHostV]

/-- The slot after the elements. -/
def sl (d : DataMem) (m : MachineData) : BitVec 64 := ptrAt d (hv m) + BitVec.ofNat 64 (16 * lenAt d (hv m))

/-- Range `j`. -/
def rj (m : MachineData) (j : Nat) : BitVec 64 := srcOf m + BitVec.ofNat 64 (16 * j)

/-- The head's environment: the frame, range `j`, `out`, the slot; `grow_one`'s return address. -/
abbrev EH (k : Nat) (m d : MachineData) (j : Nat) : Env :=
  Env.ofMachine d [(B m, 104), (rj m j, 16), (outOf m, 24), (sl d.dmem m, 16)] (fun _ => 0)
    (Host.addrOf (k + 47)).toBitVec

omit [XHostV] in
/-- The slot's facts. -/
theorem sl_ok {m : MachineData} {j : Nat} {d : DataMem} (h : CM m j d) (hj : j < nOf m) :
    Mapped d (sl d m) 16 ∧ NoWrap (sl d m) 16 ∧ (sl d m).toNat = (ptrAt d (hv m)).toNat + 16 * lenAt d (hv m) ∧
      (ptrAt d (hv m)).toNat + capAt d (hv m) * 16 ≤ 2 ^ 64 ∧ lenAt d (hv m) < capAt d (hv m) := by
  have hL := h.len_le
  have hr : lenAt d (hv m) < capAt d (hv m) := by rw [h.cap]; omega
  have hc : capAt d (hv m) ≠ 0 := by omega
  obtain ⟨-, -, o3, o4, -, -⟩ := h.vr.vec.own hc
  have o4' := o4
  unfold NoWrap at o4'
  have hs : (sl d m).toNat = (ptrAt d (hv m)).toNat + 16 * lenAt d (hv m) := by
    unfold sl; rw [toNat_add_ofNat _ _ (by omega)]
  refine ⟨fun i hi => ?_, by unfold NoWrap; omega, hs, o4', hr⟩
  have := o3 (16 * lenAt d (hv m) + i) (by omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  exact this

omit [XHostV] in
theorem rj_nat {m : MachineData} (hpre : Pre m) {j : Nat} (hj : j < nOf m) :
    (rj m j).toNat = (srcOf m).toNat + 16 * j := by
  have := hpre.sN
  unfold NoWrap at this
  unfold rj
  rw [toNat_add_ofNat _ _ (by omega)]

/-- **The head's environment**: well-formed, and the head's state matches. -/
theorem EH_ok {k : Nat} {m : MachineData} (hpre : Pre m) {j : Nat} {st : MachineState} (hH : H k m j st) :
    (EH k m st.data j).WF ∧ Match (EH k m st.data j) SH st.data := by
  have hM := hH.mem
  have hj := hH.lt
  have hn : nOf m ≠ 0 := by omega
  obtain ⟨hB, hW, h0, w0⟩ := geo hpre
  obtain ⟨hBm, hBn⟩ := B_ok hpre hM.kept
  obtain ⟨slM, slN, hs, hpN, hr⟩ := sl_ok hM hj
  have hc : capAt st.data.dmem (hv m) ≠ 0 := by omega
  have hcB := cur_apart hM hc (a := B m) (n := 104) (by decide) (mapped_sub (wMap hpre) (wNw hpre) (by omega)
    (by omega))
  have hcO := cur_apart hM hc (a := outOf m) (n := 24) (by decide) hpre.oM
  have hcS := cur_apart hM hc (a := srcOf m) (n := 16 * nOf m) (by omega) hpre.sM
  have hrj := rj_nat hpre hj
  have sN := hpre.sN
  have sW := hpre.sW hn
  have sO := hpre.sO hn
  have oW := hpre.oW
  unfold NoWrap at sN
  unfold Apart at hcB hcO hcS sW sO oW
  have rM : Mapped st.data.dmem (rj m j) 16 := (hpre.sM.shift (o := 16 * j) (n' := 16) (by omega)).of_kept hM.kept
  have a1 : Apart (B m) 104 (rj m j) 16 := by unfold Apart; rw [hrj]; omega
  have a2 : Apart (B m) 104 (outOf m) 24 := by unfold Apart; omega
  have a3 : Apart (B m) 104 (sl st.data.dmem m) 16 := by unfold Apart; rw [hs]; omega
  have a4 : Apart (rj m j) 16 (outOf m) 24 := by unfold Apart; rw [hrj]; omega
  have a5 : Apart (rj m j) 16 (sl st.data.dmem m) 16 := by unfold Apart; rw [hrj, hs]; omega
  have a6 : Apart (outOf m) 24 (sl st.data.dmem m) 16 := by unfold Apart; rw [hs]; omega
  refine ⟨Env.wf_of ⟨⟨hBm, hBn⟩, ⟨rM, by unfold NoWrap; rw [hrj]; omega⟩, ⟨hpre.oM.of_kept hM.kept, hpre.oN⟩,
    ⟨slM, slN⟩, trivial⟩ (by simp [a1, a2, a3, a4, a5, a6]), ?_⟩
  have hrsp := hH.rsp
  match_with using [SH, slotS, EH] [hrsp] []
  · show reg st.data .r15 = (EH k m st.data j).base 1 + BitVec.ofInt 64 0
    rw [hH.r15, Env.base_eq (r := 1) rfl, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
    rfl
  · show (EH k m st.data j).load 0 40 8 = (EH k m st.data j).base 2 + BitVec.ofInt 64 0
    rw [load_eq (r := 0) rfl hBm (by decide), Env.base_eq (r := 2) rfl, show BitVec.ofInt 64 0 = 0#64 by decide,
      BitVec.add_zero]
    exact hH.words (40, outOf m) (by simp [ws])
  · show BinOp.apply .add .W64 (reg st.data .rcx) (BinOp.apply .shl .W64 (reg st.data .r13) (BitVec.ofNat 64 4)) =
      (EH k m st.data j).base 3 + BitVec.ofInt 64 0
    rw [hH.rcx, hH.r13, PushSiteKit.shl4 (by omega), Env.base_eq (r := 3) rfl,
      show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl

end

end X86.Pilot.Coarsen
