module

public import NativeRustcVmX64.KeccakGkr.SlotWeights.Arith
public import NativeRustcVmX64.KeccakGkr.SlotWeights.Zero

/-! A lane's factor, from its one or two terms. -/

namespace NativeRustcVmX64.KeccakGkr.SlotWeights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Arrays NativeVm.Model
open NativeRustcVmX64.Vm.SlotWeights
open NativeRustcVm.KeccakGkr (slotLaneFactor_one slotLaneFactor_two)
open NativeRustcVm.Transcript (off off_off)

public section

variable [Host] {k : Nat} {m0 : MachineData} {segment weights slots : Array EW}

private theorem gate (hp : Placed code k) (h : PreOk m0 segment weights slots) {lane : Nat}
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b3Offset))
    (hI : LaneHead m0 segment weights slots lane st.data) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + b6Offset) ∧
      LaneHead m0 segment weights slots lane s.data) st := by
  have hwf := wf_frame h hI.ctx.frame.kept (ret := 0)
  refine exec_at (infix_of b3_in_code (by simp [b3]) hp) exit_b3 hwf nofun hpc
    (match_body hI.ctx.frame) fun st' hm hpc' ↦ ?_
  obtain ⟨hmid, hmem, hregs⟩ := ok_b3
  have hr (r : Reg64) (hr : bodyS.reg r = some (.reg r)) : reg st'.data r = reg st.data r := by
    have hs : (NativeRustcVmX64.Transcript.after b3 bodyS).reg r = some (.reg r) := by
      unfold SState.reg at hr ⊢
      rw [hregs]
      exact hr
    exact matchedReg hm hs
  have hc : ((SBool.cmp .ult .W64 (.load 0 112 8) (.lit 25)).not).eval
      (frameEnv m0 st.data frameBytes []) = true := by
    simp only [SBool.eval, CmpOp.apply, low_W64, eval_load, eval_lit, fw_read (hI.loc .count)]
    rcases h.slotSize with hs | hs <;> rw [hs] <;> decide
  have hd : st'.data.dmem = st.data.dmem := hm.dmem_eq hwf hmem
  simp only [PcOk, hc, ite_true] at hpc'
  exact .done _ ⟨hpc'.trans (label_of_infix hp b6_in_code rfl),
    ⟨hI.ctx.of_pure hwf hm hmid hmem, Loc.of_dmem_eq hI.loc hd, hI.lane_lt,
      (hr _ rfl).trans hI.rowReg, (hr _ rfl).trans hI.weightReg, (hr _ rfl).trans hI.laneReg,
      (hr _ rfl).trans hI.leftReg, by simpa only [ElemsAt, hd] using hI.row⟩⟩

private theorem second_term (hp : Placed code k) (h : PreOk m0 segment weights slots)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hs : slots.size = 50) {lane : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b8Offset)) (hI : LaneHead m0 segment weights slots lane st.data)
    (hr13 : reg st.data .r13 = BitVec.ofNat 64 (16 * lane))
    (hlo : reg st.data .r14 = (ew0 segment * slots.getD lane 0).c0.toBitVec)
    (hhi : reg st.data .rsi = (ew0 segment * slots.getD lane 0).c1.toBitVec) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + b10Offset) ∧
      LaneFactor m0 segment weights slots lane s.data) st := by
  let O := 16 * (25 + lane)
  let A := off (slA m0) O
  let ret := (Host.addrOf (k + b8Offset + b8.length)).toBitVec
  let env := frameEnv m0 st.data frameBytes [(A, 16)] (fun _ ↦ 0) ret
  have hl := hI.lane_lt
  have hwf : env.WF := wf_elem h hI.ctx.frame.kept h.slotsOk h.slotStack (by dsimp [O]; omega)
  have halias : slot1S.eval env = env.base 1 + BitVec.ofInt 64 0 := by
    rw [slot1S, eval_add, eval_load, eval_reg, fw_read (hI.loc .slots1)]
    change off (slA m0) 400 + reg st.data .r13 = A + 0#64
    rw [hr13, BitVec.add_zero, NativeRustcVm.Transcript.off_add]
    congr 1
    dsimp [O]
    omega
  have hm : Match env slot1State st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hI.ctx.frame.rsp_eval, trivial⟩ trivial trivial ⟨halias, trivial⟩
  refine exec_at (infix_of b8_in_code (by simp [b8]) hp) exit_b8 hwf (fun _ _ ↦ rfl) hpc hm
    fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hmid1, hw1, hsave, hrdx, hrcx, hrdi, hrsi, hrbx, hrbp, hr12, hr14, hr15⟩ := ok_b8
  have hc1 := hI.ctx.of_block h hwf hm1 hmid1 fun w hw ↦
    ⟨(hw1 w hw).1, (hw1 w hw).2.trans (show 16 ≤ frameBytes by decide)⟩
  have hslots := keep_read h rfl h.slotsOk.2 h.rowSlot h.slotStack h.slotsAt hI.ctx
  have hx := ewsAt_getD hslots (i := 25 + lane) (by omega)
  have harg0 : ewArg (reg st1.data .rdi) (reg st1.data .rsi) = ew1 segment := by
    rw [matchedReg hm1 hrdi, matchedReg hm1 hrsi, eval_load, eval_load,
      fw_read (hI.loc .seg1lo), fw_read (hI.loc .seg1hi), ewArg_limbs]
  have harg1 : ewArg (reg st1.data .rdx) (reg st1.data .rcx) = slots.getD (25 + lane) 0 := by
    rw [matchedReg hm1 hrdx, matchedReg hm1 hrcx, eval_load, eval_load,
      load_lo rfl hx, load_hi rfl hx, ewArg_limbs]
  have hword : FWord m0 st1.data 8 (ew0 segment * slots.getD lane 0).c1.toBitVec := by
    have hword := fw_write (o := 8) (v := .reg .rsi) hm1 (by decide) hsave
    rwa [eval_reg, show (frameEnv m0 st.data frameBytes [(A, 16)] (fun _ ↦ 0) ret).regs .rsi = _ from hhi]
      at hword
  have hloc1 : Loc m0 st1.data segment slots :=
    Loc.keep hI.loc hwf hm1 (mid_writesIn hmid1) fun w hw _ ↦ Or.inl (hw1 w hw).2
  have hrow1 := row_keep_stack h hI.row (sameOutside_low hwf hm1 (r := 0) rfl (by decide) hw1)
    (fun q hq ↦ frame_in_stack h (inRange_mono hq (by decide)))
  refine call_mul h hc1 hmul hpc1 fun st2 hpc2 hc2 hpost hW ↦ ?_
  have hs2 := hpost.2.2.1
  have hsave2 := hpost.2.2.2.1
  have hloc2 : Loc m0 st2.data segment slots := fun lh ↦ fw_keep_call (hloc1 lh)
    (by have := lh.bounds; omega) hs2 (fun q hx ↦ (hW q hx).2)
  have hword2 := fw_keep_call hword (by decide) hs2 (fun q hx ↦ (hW q hx).2)
  have hrow2 := row_keep_stack h hrow1 hs2 (fun q hx ↦ (hW q hx).1)
  obtain ⟨hmul0, hmul1⟩ := mul_limbs hpost harg0 harg1
  have hwf2 := wf_frame h hc2.frame.kept (ret := 0)
  refine exec_at (infix_of b9_in_code (by simp [b9]) hp) exit_b9 hwf2 nofun
    (hpc2.trans (by rw [Nat.add_assoc]; exact congrArg (fun o ↦ Host.addrOf (k + o)) b8_next))
    (match_body hc2.frame) fun st3 hm3 hpc3 ↦ ?_
  obtain ⟨hmid3, hmem3, hr143, hrsi3, hrbx3, hrbp3, hr123, hr153⟩ := ok_b9
  have hc3 := hc2.of_pure hwf2 hm3 hmid3 hmem3
  have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwf2 hmem3
  simp only [PcOk] at hpc3
  refine .done _ ⟨hpc3.trans (by rw [Nat.add_assoc]; exact congrArg (fun o ↦ Host.addrOf (k + o)) b9_next),
    ⟨⟨hc3, Loc.of_dmem_eq hloc2 hd3, hl,
      (hm3.regs _ _ hrbx3).trans ((hsave2 _ rfl).trans ((hm1.regs _ _ hrbx).trans hI.rowReg)),
      (hm3.regs _ _ hr153).trans ((hsave2 _ rfl).trans ((hm1.regs _ _ hr15).trans hI.weightReg)),
      (hm3.regs _ _ hrbp3).trans ((hsave2 _ rfl).trans ((hm1.regs _ _ hrbp).trans hI.laneReg)),
      (hm3.regs _ _ hr123).trans ((hsave2 _ rfl).trans ((hm1.regs _ _ hr12).trans hI.leftReg)),
      by simpa only [ElemsAt, hd3] using hrow2⟩, ?_, ?_⟩⟩
  · rw [matchedReg hm3 hr143, eval_xor, eval_reg, eval_reg,
      show (frameEnv m0 st2.data frameBytes []).regs .r14 = _ from
        (hsave2 _ rfl).trans ((hm1.regs _ _ hr14).trans hlo),
      show (frameEnv m0 st2.data frameBytes []).regs .rax = _ from hmul0,
      add_lo, factor, slotLaneFactor_two _ _ _ hs]
  · rw [matchedReg hm3 hrsi3, eval_xor, eval_load, eval_reg, fw_read hword2,
      show (frameEnv m0 st2.data frameBytes []).regs .rdx = _ from hmul1,
      add_hi, factor, slotLaneFactor_two _ _ _ hs]

private theorem first_term (hp : Placed code k) (h : PreOk m0 segment weights slots)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {lane : Nat} {st : MachineState} (hpc : st.pc = Host.addrOf (k + b6Offset))
    (hI : LaneHead m0 segment weights slots lane st.data) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + b10Offset) ∧
      LaneFactor m0 segment weights slots lane s.data) st := by
  let A := off (slA m0) (16 * lane)
  let ret := (Host.addrOf (k + b6Offset + b6.length)).toBitVec
  let env := frameEnv m0 st.data frameBytes [(A, 16)] (fun _ ↦ 0) ret
  have hl := hI.lane_lt
  have hn : 25 ≤ slots.size := by rcases h.slotSize with hs | hs <;> omega
  have hwf : env.WF := wf_elem h hI.ctx.frame.kept h.slotsOk h.slotStack (by omega)
  have hshift : laneOffsetS.eval env = BitVec.ofNat 64 (16 * lane) := by
    rw [laneOffsetS, eval_shl_lit _ (by decide), eval_reg, show env.regs .rbp = _ from hI.laneReg,
      shift_lane hl]
  have halias : slot0S.eval env = env.base 1 + BitVec.ofInt 64 0 := by
    rw [slot0S, eval_add, eval_load, fw_read (hI.loc .slots0), hshift]
    change A = A + 0#64
    simp
  have hm : Match env slot0State st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hI.ctx.frame.rsp_eval, trivial⟩ trivial trivial ⟨halias, trivial⟩
  refine exec_at (infix_of b6_in_code (by simp [b6]) hp) exit_b6 hwf (fun _ _ ↦ rfl) hpc hm
    fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hmid1, hw1, hrdx, hrcx, hrdi, hrsi, hr13, hrbx, hr15, hrbp, hr12⟩ := ok_b6
  have hc1 := hI.ctx.of_block h hwf hm1 hmid1 fun w hw ↦
    ⟨(hw1 w hw).1, (hw1 w hw).2.trans (show 8 ≤ frameBytes by decide)⟩
  have hslots := keep_read h rfl h.slotsOk.2 h.rowSlot h.slotStack h.slotsAt hI.ctx
  have hx := ewsAt_getD hslots (i := lane) (by omega)
  have harg0 : ewArg (reg st1.data .rdi) (reg st1.data .rsi) = ew0 segment := by
    rw [matchedReg hm1 hrdi, matchedReg hm1 hrsi, eval_load, eval_load,
      fw_read (hI.loc .seg0lo), fw_read (hI.loc .seg0hi), ewArg_limbs]
  have harg1 : ewArg (reg st1.data .rdx) (reg st1.data .rcx) = slots.getD lane 0 := by
    rw [matchedReg hm1 hrdx, matchedReg hm1 hrcx, eval_load, eval_load,
      load_lo rfl hx, load_hi rfl hx, ewArg_limbs]
  have h13 : reg st1.data .r13 = BitVec.ofNat 64 (16 * lane) := (hm1.regs _ _ hr13).trans hshift
  have hloc1 : Loc m0 st1.data segment slots := Loc.keep hI.loc hwf hm1 (mid_writesIn hmid1)
    fun w hw _ ↦ Or.inl ((hw1 w hw).2.trans (by decide))
  have hrow1 := row_keep_stack h hI.row (sameOutside_low hwf hm1 (r := 0) rfl (by decide) hw1)
    (fun q hq ↦ frame_in_stack h (inRange_mono hq (by decide)))
  refine call_mul h hc1 hmul hpc1 fun st2 hpc2 hc2 hpost hW ↦ ?_
  have hs2 := hpost.2.2.1
  have hsave2 := hpost.2.2.2.1
  have hloc2 : Loc m0 st2.data segment slots := fun lh ↦ fw_keep_call (hloc1 lh)
    (by have := lh.bounds; omega) hs2 (fun q hx ↦ (hW q hx).2)
  have hrow2 := row_keep_stack h hrow1 hs2 (fun q hx ↦ (hW q hx).1)
  obtain ⟨hmul0, hmul1⟩ := mul_limbs hpost harg0 harg1
  have hwf2 := wf_frame h hc2.frame.kept (ret := 0)
  refine exec_at (infix_of b7_in_code (by simp [b7]) hp) exit_b7 hwf2 nofun
    (hpc2.trans (by rw [Nat.add_assoc]; exact congrArg (fun o ↦ Host.addrOf (k + o)) b6_next))
    (match_body hc2.frame) fun st3 hm3 hpc3 ↦ ?_
  obtain ⟨hmid3, hmem3, hr143, hrsi3, hrbp3, hr123, hr133, hr153, hrbx3⟩ := ok_b7
  have hc3 := hc2.of_pure hwf2 hm3 hmid3 hmem3
  have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwf2 hmem3
  have hhead : LaneHead m0 segment weights slots lane st3.data :=
    ⟨hc3, Loc.of_dmem_eq hloc2 hd3, hl,
      (hm3.regs _ _ hrbx3).trans ((hsave2 _ rfl).trans ((hm1.regs _ _ hrbx).trans hI.rowReg)),
      (hm3.regs _ _ hr153).trans ((hsave2 _ rfl).trans ((hm1.regs _ _ hr15).trans hI.weightReg)),
      (hm3.regs _ _ hrbp3).trans ((hsave2 _ rfl).trans ((hm1.regs _ _ hrbp).trans hI.laneReg)),
      (hm3.regs _ _ hr123).trans ((hsave2 _ rfl).trans ((hm1.regs _ _ hr12).trans hI.leftReg)),
      by simpa only [ElemsAt, hd3] using hrow2⟩
  have hLo := (hm3.regs _ _ hr143).trans hmul0
  have hHi := (hm3.regs _ _ hrsi3).trans hmul1
  have hb : (SBool.cmp .ult .W64 (.load 0 104 8) (.lit 25)).eval
        (frameEnv m0 st2.data frameBytes []) = decide (slots.size = 25) := by
    simp only [SBool.eval, CmpOp.apply, low_W64, eval_load, eval_lit, fw_read (hloc2 .tail)]
    rcases h.slotSize with hs | hs <;> rw [hs] <;> decide
  simp only [PcOk, hb] at hpc3
  rcases h.slotSize with hs | hs
  · simp only [hs, decide_true, ite_true] at hpc3
    refine .done _ ⟨hpc3.trans (label_of_infix hp b10_in_code rfl), ⟨hhead, ?_, ?_⟩⟩
    · rwa [factor, slotLaneFactor_one _ _ _ hs]
    · rwa [factor, slotLaneFactor_one _ _ _ hs]
  · simp only [hs, show ¬ (50 : Nat) = 25 by decide, decide_false, Bool.false_eq_true, ite_false] at hpc3
    have hpc8 : st3.pc = Host.addrOf (k + b8Offset) := hpc3.trans (by
      rw [Nat.add_assoc]
      exact congrArg (fun o ↦ Host.addrOf (k + o)) b7_next)
    refine second_term hp h hmul hs hpc8 hhead ?_ hLo hHi
    exact (hm3.regs _ _ hr133).trans ((hsave2 _ rfl).trans h13)

theorem lane_factor (hp : Placed code k) (h : PreOk m0 segment weights slots)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {lane : Nat} {st : MachineState} (hpc : st.pc = Host.addrOf (k + b3Offset))
    (hI : LaneHead m0 segment weights slots lane st.data) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + b10Offset) ∧
      LaneFactor m0 segment weights slots lane s.data) st :=
  (gate hp h hpc hI).bind fun _ ⟨hpc', hi⟩ ↦ first_term hp h hmul hpc' hi

end

end NativeRustcVmX64.KeccakGkr.SlotWeights
