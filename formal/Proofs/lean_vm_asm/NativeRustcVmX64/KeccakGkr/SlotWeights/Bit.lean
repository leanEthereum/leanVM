module

public import NativeRustcVmX64.KeccakGkr.SlotWeights.Seg
import NativeRustcVm.Arrays.ReadLemmas

/-! The inner loop materializes the lane factor in its scratch area and multiplies it by the
current bit weight. The old row element survives the call in three callee-saved registers. -/

namespace NativeRustcVmX64.KeccakGkr.SlotWeights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeVm.Model
open NativeRustcVmX64.Vm.SlotWeights
open NativeRustcVmX64.Arrays
open NativeRustcVm (EWAt ewOf_of_ewAt)
open NativeRustcVm.Transcript (off off_add off_off Mapped.keeps)

@[expose] public section

abbrev bitProduct (segment weights slots : Array EW) (lane z : Nat) : EW :=
  factor segment slots lane * weights.getD (64 * lane + z) 0

structure Product (m0 : MachineData) (segment weights slots : Array EW) (lane z : Nat)
    (d : MachineData) : Prop where
  ctx : Ctx m0 8 d
  loc : Loc m0 d segment slots
  lane_lt : lane < 25
  row : ElemsAt d.dmem (rowA m0) (partialRow segment weights slots lane z) 64
  zReg : reg d .r15 = BitVec.ofNat 64 (24 * z)
  lo : reg d .rbx = (factor segment slots lane).c0.toBitVec
  hi : reg d .r12 = (factor segment slots lane).c2.toBitVec
  old0 : reg d .r13 = (partialRow segment weights slots lane z z).c0.toBitVec
  old1 : reg d .r14 = (partialRow segment weights slots lane z z).c1.toBitVec
  old2 : reg d .rbp = (partialRow segment weights slots lane z z).c2.toBitVec
  left : FWord m0 d 160 (BitVec.ofNat 64 (64 * (25 - (lane + 1))))
  next : FWord m0 d 144 (off (wA m0) (1536 * (lane + 1)))
  laneNext : FWord m0 d 152 (BitVec.ofNat 64 (lane + 1))
  laneBase : FWord m0 d 176 (off (wA m0) (1536 * lane))
  factorMid : FWord m0 d 168 (factor segment slots lane).c1.toBitVec
  prod : EWAt d.dmem (off (fb m0) 8) (bitProduct segment weights slots lane z)

end

public section

variable [Host] {k : Nat} {m0 : MachineData} {segment weights slots : Array EW}

theorem slice_start (hp : Placed code k) (h : PreOk m0 segment weights slots) {lane : Nat}
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b11Offset))
    (hI : LaneFactor m0 segment weights slots lane st.data) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + b12Offset) ∧
      SliceHead m0 segment weights slots lane 0 s.data) st := by
  have hwf := wf_frame h hI.ctx.frame.kept (ret := 0)
  refine exec_at (infix_of b11_in_code (by simp [b11]) hp) exit11 hwf nofun hpc
    (match_body hI.ctx.frame) fun st' hm hc ↦ ?_
  obtain ⟨hb, hmem, hnext, hleft, hinc, hbase, hmid, hz, hr⟩ := ok11
  have hW : ∀ w ∈ (Transcript.after b11 bodyS).mem, w.r = 0 ∧ w.off + w.n ≤ frameBytes := fun w hw ↦
    ⟨(hmem w hw).1, (hmem w hw).2.2.trans (by native_decide)⟩
  have keep (r : Reg64) (hr' : r ∈ [.rbx, .r13, .rcx, .rdi, .r8, .rsi]) :
      reg st'.data r = reg st.data r := matchedReg hm (hr r hr')
  have hl := hI.lane_lt
  have hn : FWord m0 st'.data 144 (off (wA m0) (1536 * (lane + 1))) := by
    have hh := fw_write hm (by native_decide) hnext
    simp only [eval_add, eval_reg, frame_reg, eval_lit, hI.weightReg, off_add] at hh
    exact (by simpa only [Nat.mul_succ] using hh)
  have hL : FWord m0 st'.data 160 (BitVec.ofNat 64 (64 * (25 - (lane + 1)))) := by
    have hh := fw_write hm (by native_decide) hleft
    simp only [eval_add, eval_reg, frame_reg, eval_lit, hI.leftReg, ← BitVec.ofNat_add] at hh
    have he : BitVec.ofNat 64 ((2 ^ 64 - 64) + 64 * (25 - lane)) =
        BitVec.ofNat 64 (64 * (25 - (lane + 1))) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]
      omega
    rwa [he] at hh
  have hi : FWord m0 st'.data 152 (BitVec.ofNat 64 (lane + 1)) := by
    simpa only [eval_add, eval_reg, frame_reg, eval_lit, hI.laneReg, ← BitVec.ofNat_add] using fw_write hm (by native_decide) hinc
  simp only [PcOk] at hc
  refine .done _ ⟨hc.trans (by rw [Nat.add_assoc]; exact congrArg (fun o ↦ Host.addrOf (k + o)) b11_next),
    ⟨hI.ctx.of_block h hwf hm hb hW, Loc.keep hI.loc hwf hm (mid_writesIn hb)
      (fun w hw _ ↦ Or.inr (hmem w hw).2.1), hl,
      (keep .rbx (by simp)).trans hI.rowReg, (keep .r13 (by simp)).trans hI.weightReg,
      matchedReg hm hz, (keep .rcx (by simp)).trans hI.lo, (keep .rdi (by simp)).trans hI.mid,
      (keep .r8 (by simp)).trans hI.hi, (keep .rsi (by simp)).trans hI.scratch,
      hL, hn, hi, ?_, ?_, ?_⟩⟩
  · simpa only [eval_reg, frame_reg, hI.weightReg] using fw_write hm (by native_decide) hbase
  · simpa only [eval_reg, frame_reg, hI.mid] using fw_write hm (by native_decide) hmid
  · rw [partialRow_zero]
    exact rowFrame h hwf hm hI.row hW

omit [Host] in
theorem rowWF (h : PreOk m0 segment weights slots) {d : MachineData} (hc : Ctx m0 8 d)
    {z : Nat} (hz : z < 64) {ret : BitVec 64} :
    (frameEnv m0 d frameBytes [(off (rowA m0) (24 * z), 24)] (fun _ ↦ 0) ret).WF := by
  have ha := apart_frame h.rowStack h.st.1 frame_le
  obtain ⟨hm, hn⟩ := h.row
  have hnn : (rowA m0).toNat + 1536 ≤ 2 ^ 64 := hn
  have hx := NativeRustcVm.Transcript.toNat_off (b := rowA m0) (j := 24 * z) (by omega)
  refine wf h hc.frame.kept ?_ (List.pairwise_pair.mpr ?_)
  · intro x hx'
    rw [List.mem_singleton] at hx'
    subst x
    refine ⟨mapped_off (N := 1536) (Mapped.keeps hm hc.frame.kept) (by omega), ?_⟩
    unfold NativeRustcVm.NoWrap
    rw [hx]
    omega
  · have hb := Apart.symm' ha
    unfold NativeRustcVm.Apart at hb ⊢
    rw [hx]
    change (fb m0).toNat + 360 ≤ (rowA m0).toNat + 24 * z ∨
      (rowA m0).toNat + 24 * z + 24 ≤ (fb m0).toNat
    change (fb m0).toNat + 360 ≤ (rowA m0).toNat ∨
      (rowA m0).toNat + 1536 ≤ (fb m0).toNat at hb
    omega

theorem slice_mul (hp : Placed code k) (h : PreOk m0 segment weights slots)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {lane z : Nat} (hz : z < 64) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b12Offset))
    (hI : SliceHead m0 segment weights slots lane z st.data) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + b13Offset) ∧
      Product m0 segment weights slots lane z s.data) st := by
  let rs := [(off (rowA m0) (24 * z), 24)]
  let ret := (Host.addrOf (k + b12Offset + b12.length)).toBitVec
  let env := frameEnv m0 st.data frameBytes rs (fun _ ↦ 0) ret
  have hwf : env.WF := rowWF h hI.ctx hz
  have halias : rowAddr.eval env = env.base 1 + BitVec.ofInt 64 0 := by
    rw [rowAddr, eval_add, eval_reg, eval_reg, frame_reg, frame_reg, hI.rowReg, hI.zReg]
    change off (rowA m0) (24 * z) = off (rowA m0) (24 * z) + 0#64
    rw [BitVec.add_zero]
  have hm : Match env cellS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hI.ctx.frame.rsp_eval, trivial⟩ trivial trivial ⟨halias, trivial⟩
  refine exec_at (infix_of b12_in_code (by simp [b12]) hp) exit12 hwf (fun _ _ ↦ rfl) hpc hm
    fun st1 hm1 hc ↦ ?_
  obtain ⟨hb, hmem, hF0, hF1, hF2, hr, hk⟩ := ok12
  have hW : ∀ w ∈ (Transcript.after b12 cellS).mem, w.r = 0 ∧ w.off + w.n ≤ frameBytes := fun w hw ↦
    ⟨(hmem w hw).1, (hmem w hw).2.1.trans (by native_decide)⟩
  have c := hI.ctx.of_block h hwf hm1 hb hW
  have hf : EWAt st1.data.dmem (off (fb m0) 184) (factor segment slots lane) := by
    apply fw_ew
    · simpa only [eval_reg, frame_reg, hI.lo] using fw_write hm1 (by native_decide) hF0
    · simpa only [eval_reg, frame_reg, hI.mid] using fw_write hm1 (by native_decide) hF1
    · simpa only [eval_reg, frame_reg, hI.hi] using fw_write hm1 (by native_decide) hF2
  have hdi : reg st1.data .rdi = off (fb m0) 8 := (matchedReg hm1 (hr (.rdi, .ptr 0 8) (by simp))).trans (eval_ptr0 8)
  have hsi := (matchedReg hm1 (hk .rsi (by simp))).trans hI.scratch
  have hdx : reg st1.data .rdx = off (wA m0) (24 * (64 * lane + z)) := by
    rw [matchedReg hm1 (hr (.rdx, addS (.reg .r15) (.reg .r13)) (by simp))]
    rw [eval_add, eval_reg, eval_reg, frame_reg, frame_reg, hI.zReg, hI.weightReg,
      BitVec.add_comm, off_add, show 1536 * lane + 24 * z = 24 * (64 * lane + z) by omega]
  have hl := hI.lane_lt
  have ha := mul_arg h c (Mapped.keeps h.weightsOk.1 c.frame.kept) h.weightsOk.2 h.weightStack
    (o := 24 * (64 * lane + z)) (n := 38400) (by omega)
  have hloc : Loc m0 st1.data segment slots := Loc.keep hI.loc hwf hm1 (mid_writesIn hb) fun w hw _ ↦ by
    rcases (hmem w hw).2.2 with hh | hh
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hwts := keep_read h (by rw [h.weightSize]) h.weightsOk.2 h.rowWeight h.weightStack h.weightsAt c
  have hwt := ewsAt_getD hwts (i := 64 * lane + z) (by rw [h.weightSize]; omega)
  have hrow := rowFrame h hwf hm1 hI.row hW
  refine call_mul h c hmul hc hdi ?_ ?_ fun st2 hp2 c2 hm2 hs ↦ ?_
  · rw [hsi]; exact mul_arg_local h c (by native_decide) (by native_decide)
  · rwa [hdx]
  have hprod := hm2.1
  rw [hdi, hsi, hdx, ewOf_of_ewAt hf, ewOf_of_ewAt hwt] at hprod
  have hsv := hm2.2.2.1
  have hmcell := hI.row z hz
  rw [NativeRustcVm.ewAt_iff] at hmcell
  have hkeep {o : Nat} {v : BitVec 64} (hlo : 144 ≤ o) (hhi : o + 8 ≤ 184)
      (hw : FWord m0 st.data o v) : FWord m0 st2.data o v :=
    fw_mul_keep h c hm2 hdi (by omega) (by omega)
      (fw_keep hwf hm1 (mid_writesIn hb) (show o + 8 ≤ 360 by omega) hw fun w hww _ ↦ by
        rcases (hmem w hww).2.2 with hh | hh
        · exact Or.inl (by omega)
        · exact Or.inr (by omega))
  have hrd0 : env.load 1 0 8 = (partialRow segment weights slots lane z z).c0.toBitVec := by
    apply load_of_wordAt
    change NativeRustcVm.WordAt st.data.dmem (off (off (rowA m0) (24 * z)) 0) _
    rw [NativeRustcVm.Transcript.off_zero]
    exact hmcell.1
  have hrd1 : env.load 1 8 8 = (partialRow segment weights slots lane z z).c1.toBitVec :=
    load_of_wordAt hmcell.2.1
  have hrd2 : env.load 1 16 8 = (partialRow segment weights slots lane z z).c2.toBitVec :=
    load_of_wordAt hmcell.2.2
  refine .done _ ⟨hp2.trans (by rw [Nat.add_assoc]; exact congrArg (fun o ↦ Host.addrOf (k + o)) b12_next),
    ⟨c2, Loc.keepMul h c hm2 hdi hloc, hI.lane_lt, rowMul h hm2 hdi hs hrow,
      (hsv .r15 rfl).trans ((matchedReg hm1 (hk .r15 (by simp))).trans hI.zReg),
      (hsv .rbx rfl).trans ((matchedReg hm1 (hr (.rbx, .reg .rcx) (by simp))).trans hI.lo),
      (hsv .r12 rfl).trans ((matchedReg hm1 (hr (.r12, .reg .r8) (by simp))).trans hI.hi),
      (hsv .r13 rfl).trans ((matchedReg hm1 (hr (.r13, .load 1 0 8) (by simp))).trans hrd0),
      (hsv .r14 rfl).trans ((matchedReg hm1 (hr (.r14, .load 1 8 8) (by simp))).trans hrd1),
      (hsv .rbp rfl).trans ((matchedReg hm1 (hr (.rbp, .load 1 16 8) (by simp))).trans hrd2),
      hkeep (by native_decide) (by native_decide) hI.left, hkeep (by native_decide) (by native_decide) hI.next,
      hkeep (by native_decide) (by native_decide) hI.laneNext, hkeep (by native_decide) (by native_decide) hI.laneBase,
      hkeep (by native_decide) (by native_decide) hI.factorMid, hprod⟩⟩

end

end NativeRustcVmX64.KeccakGkr.SlotWeights
