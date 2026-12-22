module

public import NativeRustcVmArm.Program.BlockValue.Inner

/-!
# `block_value`'s positions of a value (AArch64)

`pos`: from `b7` (`PSt`), the value's positions left: `b7` the cursor against the words' end
(`none`, `b20`), `b8` the packed word, the cursor past it and the positions it holds, the word's
positions (`inner`), then `b11` the positions left: more, the next word (`b7`); none, the product
(`b12` to `b14`, `MSt`).
-/

namespace NativeRustcVmArm.Program.BlockValue

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Whir
open NativeRustcVmArm.Vm.ProgramBlockValue
open NativeRustcVm (Region wordOf ewOf WordAt EWAt)

@[expose] public section

/-- The value's product (`b14`): its positions' weights summed, the cursor past them. -/
structure MSt (m0 : MachineData) (cnt i a : Nat) (B : EW) (v : UInt64) (s : EW)
    (st : MachineData) : Prop where
  cm : Cm m0 cnt i a B st
  x19 : st.regs.X19 = v
  x8 : st.regs.X8 = s.c0
  x21 : st.regs.X21 = s.c1
  x20 : st.regs.X20 = s.c2

end

public section

variable [Host] {k : Nat} {m0 : MachineData}

/-- **A value's positions**, from `left` of them at the word `a`: to the product, or `none`. -/
theorem pos (hp : Placed code k) (h : ProgramBlockValuePre m0) {cnt i : Nat} {B : EW}
    {v : UInt64} :
    ∀ (left : Nat) {a : Nat} {s : EW} {st : MachineData}, PSt m0 cnt i a B v left s st →
      (∀ (a' : Nat) (s' : EW) (st' : MachineData),
        (prog m0).positionsSum (lowOf m0) left a s = some (s', a') → MSt m0 cnt i a' B v s' st' →
        Eventually (step1 Host.exe) (Goal m0) ⟨st', Host.addrOf (k + b14Offset)⟩) →
      ((prog m0).positionsSum (lowOf m0) left a s = none → res m0 = none) →
      Eventually (step1 Host.exe) (Goal m0) ⟨st, Host.addrOf (k + b7Offset)⟩ := by
  intro left
  induction left using Nat.strong_induction_on with
  | _ left ih =>
  intro a s st hP hM hnone
  have hc := hP.cm
  have hb := hc.base
  have hwN : wN m0 < 2 ^ 64 := m0.regs.X2.toNat_lt
  have hw61 : 8 * wN m0 ≤ 2 ^ 64 := by
    have := (pre_parts h).2.1.1.2; unfold NoWrap at this; omega
  -- `b7`: the cursor at the words' end
  refine exec_then (inf hp b7_in_code (by simp [b7])) run_b7 (Env.wf_nil _) (match_nil _)
    fun s1 hm1 hpc1 ↦ ?_
  have hk1 := after_eq run_b7 ▸ b7_keeps
  have hfr1 := hb.fr.of_regs (match_nil _) hm1 (Env.wf_nil _) rfl hk1.1 hk1.2
  have hd1 : s1.data.dmem = st.dmem := hm1.dmem_eq (Env.wf_nil _) hk1.2
  have e1 : ∀ r, s1.data.regs.getXReg r = st.regs.getXReg r := fun r ↦
    Match.reg_eq (match_nil _) hm1 (r := r) (v := .reg r) (by cases r <;> rfl) (by cases r <;> rfl)
  have hc' : (SBool.cmp .eq .W64 (.reg .X27) (.reg .X2)).eval (Env.ofMachine st []) =
      decide (a = wN m0) := by
    sym_simp
    rw [Env.ofMachine_regs, Env.ofMachine_regs, bv_beq_toNat]
    show decide (st.regs.X27.toNat = st.regs.X2.toNat) = _
    rw [hc.x27, show st.regs.X2 = m0.regs.X2 from hb.x2]
  simp only [PcOk] at hpc1
  rw [hc'] at hpc1
  have hP1 : PSt m0 cnt i a B v left s s1.data :=
    hP.keep hfr1 hd1 (fun r _ ↦ e1 r) ((e1 .X8).trans hP.x8)
      ((e1 .X21).trans hP.x21) ((e1 .X20).trans hP.x20)
  by_cases hend : a = wN m0
  · simp only [hend, decide_true, ↓reduceIte] at hpc1
    rw [hp.label (j := b20Offset) label_15_at] at hpc1
    refine goto hpc1 (exit_none hp h hP1.cm.base (hnone ?_))
    rw [positionsSum_succ _ _ hP.hl, getW]
    simp only [show ¬a < wN m0 by omega, ↓reduceIte, Option.bind_none]
  simp only [hend, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
  have haw : a < wN m0 := lt_of_le_of_ne hc.hat hend
  -- `b8`: the packed word, the cursor past it
  have hwf := wf_rd h hfr1 haw
  have hm : Match (Env.ofMachine s1.data [(cA m0, 8), (wA m0 + BitVec.ofNat 64 (8 * a), 8)])
      (rdS .X27) s1.data :=
    match_ofMachine ⟨rfl, fun h ↦ absurd h (by native_decide), rfl, fun h ↦ absurd h (by native_decide), trivial⟩
      rfl ⟨by
        show (s1.data.regs.getXReg .X3).toBitVec = cA m0 + BitVec.ofInt 64 0
        rw [show s1.data.regs.getXReg .X3 = m0.regs.X3 from hP1.cm.base.x3]; simp, trivial⟩
      trivial trivial
      ⟨by
        show (wIdx .X27).eval _ = wA m0 + BitVec.ofNat 64 (8 * a) + BitVec.ofInt 64 0
        rw [wIdx_eval (j := a) (by have := hc.hat; omega)
          (congrArg UInt64.toBitVec hP1.cm.base.x1)]
        · simp
        · apply BitVec.eq_of_toNat_eq
          rw [toNat_ofNat_lt (by omega)]
          exact hP1.cm.x27, trivial⟩
  refine exec_at (inf hp b8_in_code (by simp [b8])) run_b8 hwf hpc1 hm fun s2 hm2 hpc2 ↦ ?_
  have hk2 := after_eq run_b8 ▸ b8_keeps
  have hfr2 := Fr.of_cur h hfr1 hm hm2 hwf rfl hk2.1 rfl hk2.2
  have e2 : ∀ r ∈ [XReg.X0, .X1, .X2, .X3, .X4, .X5, .X6, .X23, .X28, .X26, .X25, .X29,
      .X22, .X19, .X9, .X8, .X21, .X20], s2.data.regs.getXReg r = s1.data.regs.getXReg r := by
    intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> exact Match.reg_eq hm hm2 rfl rfl
  have h25 : s2.data.regs.X27.toNat = a + 1 := by
    show (s2.data.regs.getXReg .X27).toBitVec.toNat = _
    rw [hm2.regs .X27 _ rfl]
    sym_simp
    exact add1_toNat hP1.cm.x27 (by omega)
  have hcur : WordAt s2.data.dmem (cA m0) (a + 1).toUInt64 := by
    have := Match.wordAt_write hm2 (r := 0) (o := 0) rfl (by native_decide)
      (v := .bin .add .W64 (.reg .X27) (.lit 1)) (by native_decide)
    rw [NativeRustcVm.addr_add_zero] at this
    convert this using 1
    rw [← hm2.regs .X27 _ rfl, UInt64.ofBitVec_toBitVec]
    apply UInt64.toNat_inj.mp
    show (a + 1).toUInt64.toNat = s2.data.regs.X27.toNat
    rw [h25, toUInt64_toNat (by omega)]
  have hn4 : (s2.data.regs.getXReg .X11).toBitVec.toNat = min left 4 ∧
      (s2.data.regs.getXReg .X12).toBitVec.toNat = min left 4 := by
    have h9 : (s1.data.regs.getXReg .X9).toBitVec.toNat = left := hP1.x9
    have h6 : (s1.data.regs.getXReg .X22).toBitVec.toNat = 4 := by
      rw [show s1.data.regs.getXReg .X22 = 4 from hP1.x22]; rfl
    constructor
    all_goals
      first
      | rw [hm2.regs .X11 _ rfl] | rw [hm2.regs .X12 _ rfl]
      simp only [Sym.eval, SBool.eval, CmpOp.apply, Sym.low_W64, Env.ofMachine_regs]
      rw [bv_ult_toNat, h9, toNat_ofNat_lt (by native_decide)]
      by_cases hl4 : left < 4
      · simp [hl4, h9]; omega
      · simp [hl4, h6]; omega
  have hW : WSt m0 cnt i (a + 1) B v left s (wd m0 a) (min left 4) (min left 4) s2.data := by
    refine ⟨⟨⟨hP1.cm.base.of_keep hfr2 fun r hr ↦ e2 r (by simp at hr ⊢; tauto), ?_, ?_, h25,
        hcur, ?_, ?_, ?_, ?_, hP1.cm.hi, by omega⟩, ?_, ?_, ?_, hP.hl, ?_, ?_, ?_⟩,
        ?_, hn4.1, hn4.2, rfl,
        by have := hP.hl; omega, le_rfl⟩
    · rw [show s2.data.regs.X6 = s1.data.regs.X6 from e2 .X6 (by simp)]; exact hP1.cm.x6
    · rw [show s2.data.regs.X23 = s1.data.regs.X23 from e2 .X23 (by simp)]; exact hP1.cm.x23
    · exact (e2 .X28 (by simp)).trans hP1.cm.x28
    · exact (e2 .X26 (by simp)).trans hP1.cm.x26
    · exact (e2 .X25 (by simp)).trans hP1.cm.x25
    · exact (e2 .X29 (by simp)).trans hP1.cm.x29
    · exact (e2 .X22 (by simp)).trans hP1.x22
    · exact (e2 .X19 (by simp)).trans hP1.x19
    · rw [show s2.data.regs.X9 = s1.data.regs.X9 from e2 .X9 (by simp)]; exact hP1.x9
    · exact (e2 .X8 (by simp)).trans hP1.x8
    · exact (e2 .X21 (by simp)).trans hP1.x21
    · exact (e2 .X20 (by simp)).trans hP1.x20
    · apply UInt64.toBitVec_inj.mp
      rw [show s2.data.regs.X10.toBitVec = _ from hm2.regs .X10 _ rfl]
      show (Env.ofMachine s1.data [(cA m0, 8), (wA m0 + BitVec.ofNat 64 (8 * a), 8)]).load 1 0 8 = _
      rw [load8_eq]
      show (wordOf s1.data.dmem (wA m0 + BitVec.ofNat 64 (8 * a) + BitVec.ofNat 64 0)).toBitVec = _
      rw [NativeRustcVm.addr_add_zero, rd_word h hfr1 haw]
  have hps : (prog m0).positionsSum (lowOf m0) left a s =
      (wordSum (lowOf m0) (wd m0 a) (min left 4) s).bind fun s' ↦
        (prog m0).positionsSum (lowOf m0) (left - min left 4) (a + 1) s' := by
    rw [positionsSum_succ _ _ hP.hl, getW]
    simp only [haw, ↓reduceIte, Option.bind_some]
  simp only [PcOk] at hpc2
  refine goto hpc2 (inner hp h _ hW (fun s' st' hws hP' h11 ↦ ?_) fun hn ↦ hnone (by
    rw [hps, hn, Option.bind_none]))
  -- `b11`: the positions left
  have hc3 := hP'.cm
  refine exec_then (inf hp b11_in_code (by simp [b11])) run_b11 (Env.wf_nil _) (match_nil _)
    fun s3 hm3 hpc3 ↦ ?_
  have hk3 := after_eq run_b11 ▸ b11_keeps
  have hfr3 := hc3.base.fr.of_regs (match_nil _) hm3 (Env.wf_nil _) rfl hk3.1 hk3.2
  have hd3 : s3.data.dmem = st'.dmem := hm3.dmem_eq (Env.wf_nil _) hk3.2
  have e3 : ∀ r, r ≠ .X9 → s3.data.regs.getXReg r = st'.regs.getXReg r := fun r hr ↦
    Match.reg_eq (match_nil _) hm3 (r := r) (v := .reg r) (by cases r <;> rfl)
      (by cases r <;> first | rfl | contradiction)
  have h9 : (st'.regs.getXReg .X9).toBitVec.toNat = left := hP'.x9
  have h11' : (st'.regs.getXReg .X11).toBitVec.toNat = min left 4 := h11
  have hc4 : (SBool.cmp .eq .W64 (.reg .X9) (.reg .X11)).not.eval (Env.ofMachine st' []) =
      decide (left ≠ min left 4) := by
    sym_simp
    rw [Env.ofMachine_regs, Env.ofMachine_regs, bv_beq_toNat, h9, h11']
    simp only [ne_eq, decide_not]
  simp only [PcOk] at hpc3
  rw [hc4] at hpc3
  have hc5 : Cm m0 cnt i (a + 1) B s3.data :=
    hc3.keep hfr3 hd3 fun r hr ↦ e3 r (by rintro rfl; simp at hr)
  by_cases hmore : left ≠ min left 4
  · simp only [show decide (left ≠ min left 4) = true from decide_eq_true hmore, ↓reduceIte] at hpc3
    rw [hp.label (j := b7Offset) label_7_at] at hpc3
    refine goto hpc3 (ih (left - min left 4) (by have := hP.hl; omega)
      ⟨hc5, (e3 .X22 (by native_decide)).trans hP'.x22, (e3 .X19 (by native_decide)).trans hP'.x19, ?_,
        by omega, (e3 .X8 (by native_decide)).trans hP'.x8, (e3 .X21 (by native_decide)).trans hP'.x21,
        (e3 .X20 (by native_decide)).trans hP'.x20⟩
      (fun a'' s'' st'' he hm ↦ hM a'' s'' st'' (by rw [hps, hws, Option.bind_some]; exact he) hm)
      (fun hn ↦ hnone (by rw [hps, hws, Option.bind_some]; exact hn)))
    show (s3.data.regs.getXReg .X9).toBitVec.toNat = _
    rw [hm3.regs .X9 _ rfl]
    sym_simp
    rw [Env.ofMachine_regs, Env.ofMachine_regs,
      BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h9, h11']; omega), h9, h11']
  · simp only [show decide (left ≠ min left 4) = false from decide_eq_false hmore,
      Bool.false_eq_true, ↓reduceIte] at hpc3
    -- `b12`: to the product
    refine goto hpc3 (exec_then (inf hp b12_in_code (by simp [b12])) run_b12 (Env.wf_nil _)
      (match_nil _) fun s4 hm4 hpc4 ↦ ?_)
    have hk4 := after_eq run_b12 ▸ b12_keeps
    have hfr4 := hfr3.of_regs (match_nil _) hm4 (Env.wf_nil _) rfl hk4.1 hk4.2
    have hd4 : s4.data.dmem = s3.data.dmem := hm4.dmem_eq (Env.wf_nil _) hk4.2
    have e4 : ∀ r, s4.data.regs.getXReg r = s3.data.regs.getXReg r := fun r ↦
      Match.reg_eq (match_nil _) hm4 (r := r) (v := .reg r) (by cases r <;> rfl)
        (by cases r <;> rfl)
    simp only [PcOk] at hpc4
    rw [hp.label (j := b14Offset) label_13_at] at hpc4
    have hl : left - min left 4 = 0 := by omega
    refine goto hpc4 (hM (a + 1) s' s4.data ?_ ⟨hc5.keep hfr4 hd4 fun r _ ↦ e4 r,
      (e4 .X19).trans ((e3 .X19 (by native_decide)).trans hP'.x19),
      (e4 .X8).trans ((e3 .X8 (by native_decide)).trans hP'.x8),
      (e4 .X21).trans ((e3 .X21 (by native_decide)).trans hP'.x21),
      (e4 .X20).trans ((e3 .X20 (by native_decide)).trans hP'.x20)⟩)
    rw [hps, hws, Option.bind_some, hl, positionsSum_zero]

end

end NativeRustcVmArm.Program.BlockValue
