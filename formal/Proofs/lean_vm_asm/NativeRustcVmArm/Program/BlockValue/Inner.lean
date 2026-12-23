module

public import NativeRustcVmArm.Program.BlockValue.Exit

/-!
# `block_value`'s positions of a word (AArch64)

`inner`: from `b9` (`WSt`), position `k` of the packed word: `b9` its index (`& 0xffff`) against
`low`'s length, past it `none` (`b19`); else `b10` adds `low`'s element to the sum, shifts the word
and counts down, to the next position (`b9`) or, the word done, to `b11`.
-/

namespace NativeRustcVmArm.Program.BlockValue

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Whir
open NativeRustcVmArm.Vm.ProgramBlockValue
open NativeRustcVm (Region wordOf ewOf WordAt EWAt)

public section

variable {m0 : MachineData}

/-- A state of the loops after a block keeping the values loop's registers and memory. -/
theorem Cm.keep {cnt i a : Nat} {B : EW} {st st' : MachineData} (hc : Cm m0 cnt i a B st)
    (hfr : Fr m0 st') (hd : st'.dmem = st.dmem)
    (hr : ∀ r ∈ [XReg.X0, .X1, .X2, .X3, .X4, .X5, .X6, .X23, .X27, .X28, .X26, .X25, .X29],
      st'.regs.getXReg r = st.regs.getXReg r) : Cm m0 cnt i a B st' where
  base := hc.base.of_keep hfr fun r hr' ↦ hr r (by simp at hr' ⊢; tauto)
  x6 := by rw [show st'.regs.X6 = st.regs.X6 from hr .X6 (by simp)]; exact hc.x6
  x23 := by rw [show st'.regs.X23 = st.regs.X23 from hr .X23 (by simp)]; exact hc.x23
  x27 := by rw [show st'.regs.X27 = st.regs.X27 from hr .X27 (by simp)]; exact hc.x27
  cur := hd ▸ hc.cur
  x28 := (hr .X28 (by simp)).trans hc.x28
  x26 := (hr .X26 (by simp)).trans hc.x26
  x25 := (hr .X25 (by simp)).trans hc.x25
  x29 := (hr .X29 (by simp)).trans hc.x29
  hi := hc.hi
  hat := hc.hat

/-- The positions' loop after a block keeping its registers but the sum. -/
theorem PSt.keep {cnt i a : Nat} {B : EW} {v : UInt64} {left : Nat} {s s' : EW}
    {st st' : MachineData} (hc : PSt m0 cnt i a B v left s st) (hfr : Fr m0 st')
    (hd : st'.dmem = st.dmem)
    (hr : ∀ r ∈ [XReg.X0, .X1, .X2, .X3, .X4, .X5, .X6, .X23, .X27, .X28, .X26, .X25, .X29, .X22, .X19, .X9],
      st'.regs.getXReg r = st.regs.getXReg r)
    (h8 : st'.regs.X8 = s'.c0) (h21 : st'.regs.X21 = s'.c1) (h20 : st'.regs.X20 = s'.c2) :
    PSt m0 cnt i a B v left s' st' where
  cm := hc.cm.keep hfr hd fun r hr' ↦ hr r (by simp at hr' ⊢; tauto)
  x22 := (hr .X22 (by simp)).trans hc.x22
  x19 := (hr .X19 (by simp)).trans hc.x19
  x9 := by rw [show st'.regs.X9 = st.regs.X9 from hr .X9 (by simp)]; exact hc.x9
  hl := hc.hl
  x8 := h8
  x21 := h21
  x20 := h20

theorem ew_add (s w : EW) : s + w = ⟨w.c0 ^^^ s.c0, w.c1 ^^^ s.c1, w.c2 ^^^ s.c2⟩ := by
  show (⟨s.c0 ^^^ w.c0, s.c1 ^^^ w.c1, s.c2 ^^^ w.c2⟩ : EW) = _
  rw [UInt64.xor_comm s.c0, UInt64.xor_comm s.c1, UInt64.xor_comm s.c2]

variable [Host] {k : Nat}

/-- **A word's positions**, from position `k`: to `b11` with their weights added, or `none`. -/
theorem inner (hp : Placed code k) (h : ProgramBlockValuePre m0) {cnt i a : Nat} {B : EW}
    {v : UInt64} {left n : Nat} :
    ∀ (kk : Nat) {P : UInt64} {s : EW} {st : MachineData}, WSt m0 cnt i a B v left s P n kk st →
      (∀ (s' : EW) (st' : MachineData), wordSum (lowOf m0) P kk s = some s' →
        PSt m0 cnt i a B v left s' st' → st'.regs.X11.toNat = n →
        Eventually (step1 Host.exe) (Goal m0) ⟨st', Host.addrOf (k + b11Offset)⟩) →
      (wordSum (lowOf m0) P kk s = none → res m0 = none) →
      Eventually (step1 Host.exe) (Goal m0) ⟨st, Host.addrOf (k + b9Offset)⟩ := by
  intro kk
  induction kk with
  | zero => intro P s st hW; exact absurd hW.hk.1 (by native_decide)
  | succ kk ih =>
    intro P s st hW hnext hnone
    have hb := hW.ps.cm.base
    -- `b9`: the position's index
    refine exec_then (inf hp b9_in_code (by simp [b9])) run_b9 (Env.wf_nil _) (match_nil _)
      fun s1 hm1 hpc1 ↦ ?_
    have hk1 := after_eq run_b9 ▸ b9_keeps
    have hfr1 := hb.fr.of_regs (match_nil _) hm1 (Env.wf_nil _) rfl hk1.1 hk1.2
    have hd1 : s1.data.dmem = st.dmem := hm1.dmem_eq (Env.wf_nil _) hk1.2
    have e1 : ∀ r, r ≠ .X13 → s1.data.regs.getXReg r = st.regs.getXReg r := fun r hr ↦
      Match.reg_eq (match_nil _) hm1 (r := r) (v := .reg r) (by cases r <;> rfl)
        (by cases r <;> first | rfl | contradiction)
    set idx := (P &&& 0xffff).toNat with hidx
    have hidx16 : idx < 2 ^ 16 := by
      rw [hidx, UInt64.toNat_and]
      exact lt_of_le_of_lt Nat.and_le_right (by native_decide)
    have hP : (st.regs.getXReg .X10).toBitVec = P.toBitVec := congrArg UInt64.toBitVec hW.x10
    have h13 : (s1.data.regs.getXReg .X13).toBitVec = BitVec.ofNat 64 idx := by
      rw [hm1.regs .X13 _ rfl]
      sym_simp
      rw [Env.ofMachine_regs, hP]
      apply BitVec.eq_of_toNat_eq
      rw [and_ffff, toNat_ofNat_lt (by omega)]
    have hc : (SBool.cmp .ult .W64 (.bin .and .W64 (.reg .X10) (.lit 65535)) (.reg .X5)).not.eval
        (Env.ofMachine st []) = decide (lN m0 ≤ idx) := by
      sym_simp
      rw [Env.ofMachine_regs, Env.ofMachine_regs, hP,
        show st.regs.getXReg .X5 = m0.regs.X5 from hb.x5, bv_ult_toNat, and_ffff, ← hidx]
      show (!decide (idx < m0.regs.X5.toNat)) = decide (m0.regs.X5.toNat ≤ idx)
      rw [Bool.eq_iff_iff]
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      omega
    simp only [PcOk] at hpc1
    rw [hc] at hpc1
    have hb1 : Base m0 s1.data := hb.of_keep hfr1 fun r hr ↦ e1 r (by simp at hr; rcases hr with
      rfl | rfl | rfl | rfl | rfl | rfl <;> native_decide)
    by_cases hbig : lN m0 ≤ idx
    · simp only [hbig, decide_true, ↓reduceIte] at hpc1
      rw [hp.label (j := b20Offset) label_15_at] at hpc1
      refine goto hpc1 (exit_none hp h hb1 (hnone ?_))
      simp only [wordSum, ← hidx, getL, show ¬idx < lN m0 by omega, ↓reduceIte, Option.bind_none]
    simp only [hbig, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
    have hil : idx < lN m0 := by omega
    -- `b10`: the weight, the next position
    have hwf := wf_low h hfr1 hil
    have hm : Match (Env.ofMachine s1.data [(lA m0 + BitVec.ofNat 64 (24 * idx), 24)]) lowS s1.data :=
      match_ofMachine ⟨rfl, fun h ↦ absurd h (by native_decide), trivial⟩ rfl trivial trivial trivial
        ⟨by
          show lIdx.eval _ = lA m0 + BitVec.ofNat 64 (24 * idx) + BitVec.ofInt 64 0
          rw [lIdx_eval (j := idx) (by omega) (congrArg UInt64.toBitVec hb1.x4) h13
            (by rw [Env.ofMachine_regs, e1 .X29 (by native_decide)]; exact congrArg UInt64.toBitVec hW.ps.cm.x29)]
          simp, trivial⟩
    refine exec_at (inf hp b10_in_code (by simp [b10])) run_b10 hwf hpc1 hm fun s2 hm2 hpc2 ↦ ?_
    have hk2 := after_eq run_b10 ▸ b10_keeps
    have hfr2 := hfr1.of_regs hm hm2 hwf rfl hk2.1 hk2.2
    have hd2 : s2.data.dmem = s1.data.dmem := hm2.dmem_eq hwf hk2.2
    have e2 : ∀ r ∈ [XReg.X0, .X1, .X2, .X3, .X4, .X5, .X6, .X23, .X27, .X28, .X26, .X25,
        .X29, .X22, .X19, .X9], s2.data.regs.getXReg r = st.regs.getXReg r := by
      intro r hr
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl <;> exact (Match.reg_eq hm hm2 rfl rfl).trans (e1 _ (by native_decide))
    have e11 : s2.data.regs.X11 = st.regs.X11 :=
      (Match.reg_eq (r := .X11) hm hm2 rfl rfl).trans (e1 _ (by native_decide))
    have hw := rd_low h hfr1 hil
    have l0 : (Env.ofMachine s1.data [(lA m0 + BitVec.ofNat 64 (24 * idx), 24)]).load 0 0 8 =
        (lw m0 idx).c0.toBitVec := by
      rw [load8_eq, ← hw]
      show (wordOf s1.data.dmem (lA m0 + BitVec.ofNat 64 (24 * idx) + BitVec.ofNat 64 0)).toBitVec = _
      rw [NativeRustcVm.addr_add_zero]; rfl
    have l8 : (Env.ofMachine s1.data [(lA m0 + BitVec.ofNat 64 (24 * idx), 24)]).load 0 8 8 =
        (lw m0 idx).c1.toBitVec := by
      rw [load8_eq, ← hw]; rfl
    have l16 : (Env.ofMachine s1.data [(lA m0 + BitVec.ofNat 64 (24 * idx), 24)]).load 0 16 8 =
        (lw m0 idx).c2.toBitVec := by
      rw [load8_eq, ← hw]; rfl
    have hsum : s + lw m0 idx = ⟨s2.data.regs.X8, s2.data.regs.X21, s2.data.regs.X20⟩ := by
      rw [ew_add]
      congr 1
      · apply UInt64.toBitVec_inj.mp
        rw [show s2.data.regs.X8.toBitVec = _ from hm2.regs .X8 _ rfl]
        sym_simp
        rw [l0, Env.ofMachine_regs, e1 .X8 (by native_decide),
          show st.regs.getXReg .X8 = s.c0 from hW.ps.x8]; rfl
      · apply UInt64.toBitVec_inj.mp
        rw [show s2.data.regs.X21.toBitVec = _ from hm2.regs .X21 _ rfl]
        sym_simp
        rw [l8, Env.ofMachine_regs, e1 .X21 (by native_decide),
          show st.regs.getXReg .X21 = s.c1 from hW.ps.x21]; rfl
      · apply UInt64.toBitVec_inj.mp
        rw [show s2.data.regs.X20.toBitVec = _ from hm2.regs .X20 _ rfl]
        sym_simp
        rw [l16, Env.ofMachine_regs, e1 .X20 (by native_decide),
          show st.regs.getXReg .X20 = s.c2 from hW.ps.x20]; rfl
    have hps : PSt m0 cnt i a B v left (s + lw m0 idx) s2.data :=
      hW.ps.keep hfr2 (hd2.trans hd1) e2
        (by rw [hsum]) (by rw [hsum]) (by rw [hsum])
    have hws : wordSum (lowOf m0) P (kk + 1) s =
        wordSum (lowOf m0) (P >>> 16) kk (s + lw m0 idx) := by
      simp only [wordSum, ← hidx, getL, hil, ↓reduceIte, Option.bind_some]
    have h12 : (s1.data.regs.getXReg .X12).toBitVec.toNat = kk + 1 := by
      rw [e1 .X12 (by native_decide)]; exact hW.x12
    have hc2 : (SBool.cmp .eq .W64 (.reg .X12) (.lit 1)).not.eval
        (Env.ofMachine s1.data [(lA m0 + BitVec.ofNat 64 (24 * idx), 24)]) = decide (kk ≠ 0) := by
      sym_simp
      rw [Env.ofMachine_regs, bv_beq_toNat, h12, toNat_ofNat_lt (by native_decide)]
      by_cases hh : kk = 0 <;> simp [hh]
    simp only [PcOk] at hpc2
    rw [hc2] at hpc2
    by_cases hk0 : kk = 0
    · subst hk0
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc2
      refine goto hpc2 (hnext _ _ (by rw [hws]; rfl) hps ?_)
      rw [e11]; exact hW.x11
    · simp only [ne_eq, hk0, not_false_eq_true, decide_true, ↓reduceIte] at hpc2
      rw [hp.label (j := b9Offset) label_9_at] at hpc2
      refine goto hpc2 (ih ⟨hps, ?_, ?_, ?_, hW.hn, by have := hW.hk; omega⟩
        (fun s' st' hs' ↦ hnext s' st' (by rw [hws]; exact hs'))
        (fun hn' ↦ hnone (by rw [hws]; exact hn')))
      · apply UInt64.toBitVec_inj.mp
        rw [show s2.data.regs.X10.toBitVec = _ from hm2.regs .X10 _ rfl]
        rw [show (Sym.un (.ubfm 16 63) .W64 (.reg .X10)).eval (Env.ofMachine s1.data
          [(lA m0 + BitVec.ofNat 64 (24 * idx), 24)]) = UnOp.apply (.ubfm 16 63) .W64
            (s1.data.regs.getXReg .X10).toBitVec from rfl, e1 .X10 (by native_decide),
          show st.regs.getXReg .X10 = P from hW.x10, lsr16]
      · rw [e11]; exact hW.x11
      · show (s2.data.regs.getXReg .X12).toBitVec.toNat = kk
        rw [hm2.regs .X12 _ rfl]
        sym_simp
        rw [Env.ofMachine_regs, toNat_sub_ofNat (by rw [h12]; omega), h12]
        omega

end

end NativeRustcVmArm.Program.BlockValue
