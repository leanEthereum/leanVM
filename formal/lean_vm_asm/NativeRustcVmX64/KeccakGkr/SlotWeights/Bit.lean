module

public import NativeRustcVmX64.KeccakGkr.SlotWeights.Seg

/-! Opening a lane's slice loop and loading the multiplier's inputs. -/

namespace NativeRustcVmX64.KeccakGkr.SlotWeights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Arrays NativeVm.Model
open NativeRustcVmX64.Vm.SlotWeights
open NativeRustcVm.Transcript (off off_off)

@[expose] public section

abbrev rowElem (m0 : MachineData) (z : Nat) := off (rowA m0) (16 * z)
abbrev weightElem (m0 : MachineData) (lane z : Nat) := off (wA m0) (16 * (64 * lane + z))
abbrev term (segment weights slots : Array EW) (lane z : Nat) :=
  factor segment slots lane * weights.getD (64 * lane + z) 0

structure Product (m0 : MachineData) (segment weights slots : Array EW) (lane z : Nat)
    (d : MachineData) : Prop where
  ctx : Ctx m0 8 d
  loc : Loc m0 d segment slots
  lane_lt : lane < 25
  rowReg : reg d .rbx = rowA m0
  zReg : reg d .rbp = BitVec.ofNat 64 (16 * z + 8)
  lo : reg d .r14 = (factor segment slots lane).c0.toBitVec
  hi : reg d .r12 = (factor segment slots lane).c1.toBitVec
  left : FWord m0 d 8 (BitVec.ofNat 64 (64 * (25 - (lane + 1))))
  next : FWord m0 d 120 (off (wA m0) (1024 * (lane + 1)))
  laneNext : FWord m0 d 128 (BitVec.ofNat 64 (lane + 1))
  laneBase : FWord m0 d 136 (off (wA m0) (1024 * lane))
  row : ElemsAt d.dmem (rowA m0) (partialRow segment weights slots lane z) 64
  rax : reg d .rax = (term segment weights slots lane z).c0.toBitVec
  rdx : reg d .rdx = (term segment weights slots lane z).c1.toBitVec
  r13 : reg d .r13 = (partialRow segment weights slots lane z z).c0.toBitVec
  r15 : reg d .r15 = (partialRow segment weights slots lane z z).c1.toBitVec

end

public section

variable [Host] {k : Nat} {m0 : MachineData} {segment weights slots : Array EW}

theorem slice_start (hp : Placed code k) (h : PreOk m0 segment weights slots) {lane : Nat}
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b10Offset))
    (hI : LaneFactor m0 segment weights slots lane st.data) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + b11Offset) ∧
      SliceHead m0 segment weights slots lane 0 s.data) st := by
  have hwf := wf_frame h hI.ctx.frame.kept (ret := 0)
  refine exec_at (infix_of b10_in_code (by simp [b10]) hp) exit_b10 hwf nofun hpc
    (match_body hI.ctx.frame) fun st' hm hpc' ↦ ?_
  obtain ⟨hmid, hmem, h8, h120, h128, h136, hrbp, hrbx, hr15, hr14, hrsi⟩ := ok_b10
  have hsmall : ∀ w ∈ (NativeRustcVmX64.Transcript.after b10 bodyS).mem,
      w.r = 0 ∧ w.off + w.n ≤ frameBytes := by
    intro w hw
    obtain ⟨hr, hh⟩ := hmem w hw
    refine ⟨hr, ?_⟩
    rcases hh with hh | ⟨_, hh⟩ <;> change w.off + w.n ≤ 192 <;> omega
  have hc := hI.ctx.of_block h hwf hm hmid hsmall
  have hloc : Loc m0 st'.data segment slots := Loc.keep hI.loc hwf hm (mid_writesIn hmid) fun w hw _ ↦
    (hmem w hw).2.imp id And.left
  have hrow := row_keep_stack h hI.row (sameOutside_low hwf hm (r := 0) rfl (by decide) hsmall)
    (fun _ hw ↦ frame_in_stack h hw)
  have he (r : Reg64) : (frameEnv m0 st.data frameBytes []).regs r = reg st.data r := rfl
  have hleft : FWord m0 st'.data 8 (BitVec.ofNat 64 (64 * (25 - (lane + 1)))) := by
    have hw := fw_write (o := 8) (v := .bin .add .W64 (.lit 18446744073709551552) (.reg .r12))
      hm (by decide) h8
    rw [eval_add, eval_lit, eval_reg, he, hI.leftReg] at hw
    have hl := hI.lane_lt
    have e : 64 * (25 - lane) = 64 + 64 * (25 - (lane + 1)) := by omega
    rw [e, BitVec.ofNat_add, ← BitVec.add_assoc] at hw
    rw [show (18446744073709551552#64 + BitVec.ofNat 64 64) = 0#64 by decide, BitVec.zero_add] at hw
    exact hw
  have hn : FWord m0 st'.data 120 (off (wA m0) (1024 * (lane + 1))) := by
    have hw := fw_write (o := 120) (v := .bin .add .W64 (.reg .r15) (.lit 1024)) hm (by decide) h120
    rwa [eval_add, eval_reg, eval_lit, he, hI.weightReg, NativeRustcVm.Transcript.off_add,
      show 1024 * lane + 1024 = 1024 * (lane + 1) by omega] at hw
  have hlane : FWord m0 st'.data 128 (BitVec.ofNat 64 (lane + 1)) := by
    have hw := fw_write (o := 128) (v := .bin .add .W64 (.reg .rbp) (.lit 1)) hm (by decide) h128
    rwa [eval_add, eval_reg, eval_lit, he, hI.laneReg, ← BitVec.ofNat_add] at hw
  have hb : FWord m0 st'.data 136 (off (wA m0) (1024 * lane)) := by
    simpa only [eval_reg, he, hI.weightReg] using fw_write hm (by decide) h136
  simp only [PcOk] at hpc'
  refine .done _ ⟨hpc'.trans (by rw [Nat.add_assoc]; exact congrArg (fun o ↦ Host.addrOf (k + o)) b10_next),
    ⟨hc, hloc, hI.lane_lt, (hm.regs _ _ hrbx).trans hI.rowReg, (hm.regs _ _ hr15).trans hI.weightReg,
      hm.regs _ _ hrbp, (hm.regs _ _ hr14).trans hI.lo, (hm.regs _ _ hrsi).trans hI.hi,
      hleft, hn, hlane, hb, ?_⟩⟩
  rwa [partialRow_zero]

theorem slice_mul (hp : Placed code k) (h : PreOk m0 segment weights slots)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {lane z : Nat} {st : MachineState} (hz : z < 64)
    (hpc : st.pc = Host.addrOf (k + b11Offset)) (hI : SliceHead m0 segment weights slots lane z st.data) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + b12Offset) ∧
      Product m0 segment weights slots lane z s.data) st := by
  let W := weightElem m0 lane z
  let R := rowElem m0 z
  let ret := (Host.addrOf (k + b11Offset + b11.length)).toBitVec
  let env := frameEnv m0 st.data frameBytes [(W, 16), (R, 16)] (fun _ ↦ 0) ret
  have hl := hI.lane_lt
  have hy : 64 * lane + z < 1600 := by omega
  have hW : 16 * (64 * lane + z) + 16 ≤ 25600 := by omega
  have hR : 16 * z + 16 ≤ 1024 := by omega
  have hk := hI.ctx.frame.kept
  have hwf : env.WF := wf h hk (fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ok_off h.weightsOk hk hW (show 0 < 16 by decide)
    · exact ok_off h.row hk hR (show 0 < 16 by decide))
    (pairwise3 (frame_apart_off h h.weightsOk.2 h.weightStack hW (show 0 < 16 by decide))
      (frame_apart_off h h.row.2 (Apart.symm' h.rowStack) hR (show 0 < 16 by decide))
      (off_apart h.weightsOk.2 h.row.2 (Apart.symm' h.rowWeight) hW hR
        (show 0 < 16 by decide) (show 0 < 16 by decide)))
  have he (r : Reg64) : env.regs r = reg st.data r := rfl
  have haW : weightS.eval env = env.base 1 + BitVec.ofInt 64 8 := by
    rw [weightS, eval_add, eval_reg, eval_reg, he, he, hI.weightReg, hI.zReg]
    change off (wA m0) (1024 * lane) + BitVec.ofNat 64 (16 * z + 8) = W + 8#64
    rw [NativeRustcVm.Transcript.off_add, NativeRustcVm.Transcript.off_add]
    congr 1
    omega
  have haR : rowS.eval env = env.base 2 + BitVec.ofInt 64 8 := by
    rw [rowS, eval_add, eval_reg, eval_reg, he, he, hI.rowReg, hI.zReg]
    change rowA m0 + BitVec.ofNat 64 (16 * z + 8) = off (rowA m0) (16 * z) + 8#64
    rw [NativeRustcVm.Transcript.off_add]
  have hm : Match env loadS st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hI.ctx.frame.rsp_eval, trivial⟩ trivial trivial
      ⟨haW, haR, trivial⟩
  refine exec_at (infix_of b11_in_code (by simp [b11]) hp) exit_b11 hwf (fun _ _ ↦ rfl) hpc hm
    fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hmid, hmem, hrdx, hrcx, hr13, hr15, hrdi, hrsi, hr12, hrbx, hrbp, hr14⟩ := ok_b11
  have hc1 := hI.ctx.of_block h hwf hm1 hmid fun w hw ↦
    ⟨(hmem w hw).1, (hmem w hw).2.trans (show 8 ≤ frameBytes by decide)⟩
  have hloc1 : Loc m0 st1.data segment slots := Loc.keep hI.loc hwf hm1 (mid_writesIn hmid)
    fun w hw _ ↦ Or.inl ((hmem w hw).2.trans (by decide))
  have hs1 := sameOutside_low hwf hm1 (r := 0) rfl (by decide) hmem
  have hf (o : Nat) (v : BitVec 64) (hlo : 8 ≤ o) (hhi : o + 8 ≤ 200)
      (hw : FWord m0 st.data o v) : FWord m0 st1.data o v :=
    fw_keep hwf hm1 (mid_writesIn hmid) hhi hw fun w hw _ ↦ Or.inl (by have := (hmem w hw).2; omega)
  have hrow1 := row_keep_stack h hI.row hs1 (fun _ hw ↦ frame_in_stack h (inRange_mono hw (by decide)))
  have hwt := keep_read h (by rw [h.weightSize]) h.weightsOk.2 h.rowWeight h.weightStack h.weightsAt hI.ctx
  have hWx := ewsAt_getD hwt (i := 64 * lane + z) (by rwa [h.weightSize])
  have hRx := hI.row z hz
  have harg0 : ewArg (reg st1.data .rdi) (reg st1.data .rsi) = factor segment slots lane := by
    rw [matchedReg hm1 hrdi, matchedReg hm1 hrsi, eval_reg, eval_reg, he, he, hI.lo, hI.hi, ewArg_limbs]
  have harg1 : ewArg (reg st1.data .rdx) (reg st1.data .rcx) = weights.getD (64 * lane + z) 0 := by
    rw [matchedReg hm1 hrdx, matchedReg hm1 hrcx, eval_load, eval_load, load_lo rfl hWx, load_hi rfl hWx,
      ewArg_limbs]
  have e13 : reg st1.data .r13 = (partialRow segment weights slots lane z z).c0.toBitVec := by
    rw [matchedReg hm1 hr13, eval_load, load_lo rfl hRx]
  have e15 : reg st1.data .r15 = (partialRow segment weights slots lane z z).c1.toBitVec := by
    rw [matchedReg hm1 hr15, eval_load, load_hi rfl hRx]
  refine call_mul h hc1 hmul hpc1 fun st2 hpc2 hc2 hpost hC ↦ ?_
  have hs2 := hpost.2.2.1
  have hsv := hpost.2.2.2.1
  have keep2 (o : Nat) (v : BitVec 64) (hlo : 8 ≤ o) (hhi : o + 8 ≤ 200)
      (hw : FWord m0 st.data o v) : FWord m0 st2.data o v :=
    fw_keep_call (hf o v hlo hhi hw) hhi hs2 (fun q hq ↦ (hC q hq).2)
  have hloc2 : Loc m0 st2.data segment slots := fun lh ↦ fw_keep_call (hloc1 lh)
    (by have := lh.bounds; omega) hs2 (fun q hq ↦ (hC q hq).2)
  obtain ⟨hmul0, hmul1⟩ := mul_limbs hpost harg0 harg1
  refine .done _ ⟨hpc2.trans (by rw [Nat.add_assoc]; exact congrArg (fun o ↦ Host.addrOf (k + o)) b11_next),
    ⟨hc2, hloc2, hl, (hsv _ rfl).trans ((hm1.regs _ _ hrbx).trans hI.rowReg),
      (hsv _ rfl).trans ((hm1.regs _ _ hrbp).trans hI.zReg),
      (hsv _ rfl).trans ((hm1.regs _ _ hr14).trans hI.lo),
      (hsv _ rfl).trans ((hm1.regs _ _ hr12).trans hI.hi),
      keep2 _ _ (by decide) (by decide) hI.left, keep2 _ _ (by decide) (by decide) hI.next,
      keep2 _ _ (by decide) (by decide) hI.laneNext, keep2 _ _ (by decide) (by decide) hI.laneBase,
      row_keep_stack h hrow1 hs2 (fun q hq ↦ (hC q hq).1), hmul0, hmul1,
      (hsv _ rfl).trans e13, (hsv _ rfl).trans e15⟩⟩

end

end NativeRustcVmX64.KeccakGkr.SlotWeights
