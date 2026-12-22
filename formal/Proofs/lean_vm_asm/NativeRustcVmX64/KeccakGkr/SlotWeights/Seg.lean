module

public import NativeRustcVmX64.KeccakGkr.SlotWeights.Arith
import NativeRustcVm.Arrays.ReadLemmas

/-! Each lane uses one or two groups of slot weights; the segment table is copied into the
multiplier's local operand area, and the cubic products are combined limbwise. -/

namespace NativeRustcVmX64.KeccakGkr.SlotWeights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeVm.Model
open NativeRustcVmX64.Vm.SlotWeights
open NativeRustcVmX64.Arrays
open NativeRustcVm (EWAt ewOf ewOf_of_ewAt)
open NativeRustcVm.Transcript (off off_off off_add Mapped.keeps)
open NativeRustcVm.KeccakGkr (slotLaneFactor_one slotLaneFactor_two)

public section

variable [Host] {k : Nat} {m0 : MachineData} {segment weights slots : Array EW}

private abbrev MulSpec := Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost

private structure SegReady (m0 : MachineData) (segment weights slots : Array EW) (lane : Nat)
    (d : MachineData) : Prop extends LaneData m0 segment weights slots lane d where
  slotsReg : reg d .r12 = slA m0
  eqReg : reg d .rsi = off (fb m0) 240
  seg0 : EWAt d.dmem (off (fb m0) 240) (ew0 segment)
  seg1 : EWAt d.dmem (off (fb m0) 264) (ew1 segment)

private theorem segment_copy (hp : Placed code k) (h : PreOk m0 segment weights slots)
    {lane : Nat} {st : MachineState} (hpc : st.pc = Host.addrOf (k + b3Offset))
    (hI : LaneHead m0 segment weights slots lane st.data) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + b6Offset) ∧
      SegReady m0 segment weights slots lane s.data) st := by
  have hwf := wf_frame h hI.ctx.frame.kept (ret := 0)
  have hm : Match (frameEnv m0 st.data frameBytes [] (fun _ ↦ 0) 0) eqS st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hI.ctx.frame.rsp_eval, hI.eqReg.trans (eval_ptr0 240).symm,
      trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b3_in_code (by simp [b3]) hp) exit3 hwf nofun hpc hm fun st' hm' hc ↦ ?_
  obtain ⟨hmid, hmem, hcopy, hregs, hsi⟩ := ok3
  have hW : ∀ w ∈ (Transcript.after b3 eqS).mem, w.r = 0 ∧ w.off + w.n ≤ frameBytes := fun w hw ↦
    ⟨(hmem w hw).1, (hmem w hw).2.2⟩
  have htrue : (lt25 136).not.eval (frameEnv m0 st.data frameBytes []) = true := by
    simp only [SBool.eval, CmpOp.apply, low_W64, eval_load, eval_lit, fw_read (hI.loc .count)]
    rcases h.slotSize with hs | hs <;> rw [hs] <;> native_decide
  simp only [PcOk, htrue, ite_true] at hc
  have hreg (r : Reg64) (hr : r ∈ [.rbx, .r13, .r14, .rbp, .r12, .rdx]) :
      reg st'.data r = reg st.data r := matchedReg hm' (hregs r hr)
  have cp (i : Nat) (hi : i < 6) {v : BitVec 64} (hw : FWord m0 st.data (40 + 8 * i) v) :
      FWord m0 st'.data (240 + 8 * i) v := by
    rw [← fw_read (ret := 0) (rest := []) hw]
    exact fw_write (o := 240 + 8 * i) (v := .load 0 (40 + 8 * i) 8) hm' (by omega) (hcopy i hi)
  exact .done _ ⟨hc.trans (label_of_infix hp b6_in_code rfl),
    ⟨⟨hI.ctx.of_block h hwf hm' hmid hW, Loc.keep hI.loc hwf hm' (mid_writesIn hmid)
        (fun w hw _ ↦ Or.inr (by have := (hmem w hw).2.1; omega)), hI.lane_lt,
      (hreg .rbx (by simp)).trans hI.rowReg, (hreg .r13 (by simp)).trans hI.weightReg,
      (hreg .rbp (by simp)).trans hI.laneReg, (hreg .r14 (by simp)).trans hI.leftReg,
      rowFrame h hwf hm' hI.row hW⟩,
      (hreg .r12 (by simp)).trans hI.slotsReg, (matchedReg hm' hsi).trans (eval_ptr0 240),
      fw_ew (cp 0 (by native_decide) (hI.loc .seg0lo)) (cp 1 (by native_decide) (hI.loc .seg0mid))
        (cp 2 (by native_decide) (hI.loc .seg0hi)),
      fw_ew (cp 3 (by native_decide) (hI.loc .seg1lo)) (cp 4 (by native_decide) (hI.loc .seg1mid))
        (cp 5 (by native_decide) (hI.loc .seg1hi))⟩⟩

private abbrev term0 (segment slots : Array EW) (lane : Nat) := ew0 segment * slots.getD lane 0
private abbrev term1 (segment slots : Array EW) (lane : Nat) := ew1 segment * slots.getD (25 + lane) 0

private structure First (m0 : MachineData) (segment weights slots : Array EW) (lane : Nat)
    (d : MachineData) : Prop extends LaneData m0 segment weights slots lane d where
  index : reg d .r15 = BitVec.ofNat 64 (3 * lane)
  temp : reg d .r12 = off (fb m0) 8
  prod : EWAt d.dmem (off (fb m0) 8) (term0 segment slots lane)
  seg1 : EWAt d.dmem (off (fb m0) 264) (ew1 segment)

private theorem first_term (hp : Placed code k) (h : PreOk m0 segment weights slots)
    (hmul : MulSpec) {lane : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b6Offset))
    (hI : SegReady m0 segment weights slots lane st.data) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + b7Offset) ∧
      First m0 segment weights slots lane s.data) st := by
  let ret := (Host.addrOf (k + b6Offset + b6.length)).toBitVec
  have hwf := wf_frame h hI.ctx.frame.kept (ret := ret)
  refine exec_at (infix_of b6_in_code (by simp [b6]) hp) exit6 hwf (fun _ _ ↦ rfl) hpc
    (match_body hI.ctx.frame) fun st1 hm hc ↦ ?_
  obtain ⟨hmid, hm0, hr, hk⟩ := ok6
  have hmem w (hw : w ∈ (Transcript.after b6 bodyS).mem) : w.r = 0 ∧ w.off + w.n ≤ frameBytes := by
    rw [hm0] at hw
    obtain rfl := List.mem_singleton.mp hw
    native_decide
  have c := hI.ctx.of_block h hwf hm hmid hmem
  have hreg (r : Reg64) (hr : r ∈ [.rsi, .rbx, .r13, .r14, .rbp]) :
      reg st1.data r = reg st.data r := matchedReg hm (hk r hr)
  have hidx : lane3.eval (frameEnv m0 st.data frameBytes []) = BitVec.ofNat 64 (3 * lane) := by
    simp only [eval_add, eval_mul, eval_reg, eval_lit, frame_reg, hI.laneReg, ← BitVec.ofNat_mul,
      ← BitVec.ofNat_add, show lane + lane * 2 = 3 * lane by omega]
  have hdx : reg st1.data .rdx = off (slA m0) (24 * lane) := by
    rw [matchedReg hm (hr (.rdx, addS (.reg .r12) (scale8 lane3)) (by simp))]
    simp only [eval_add, eval_mul, eval_reg, eval_lit, frame_reg, hI.slotsReg, hI.laneReg,
      ← BitVec.ofNat_mul, ← BitVec.ofNat_add, off, show (lane + lane * 2) * 8 = 24 * lane by omega]
  have hsi := (hreg .rsi (by simp)).trans hI.eqReg
  have hdi : reg st1.data .rdi = off (fb m0) 8 := (matchedReg hm (hr (.rdi, .ptr 0 8) (by simp))).trans (eval_ptr0 8)
  have hlo := hI.lane_lt
  have hslot : lane < slots.size := by rcases h.slotSize with hs | hs <;> omega
  have ha := mul_arg h c (Mapped.keeps h.slotsOk.1 c.frame.kept) h.slotsOk.2 h.slotStack
    (o := 24 * lane) (n := 24 * slots.size) (by omega)
  have hs : EWAt st1.data.dmem (off (fb m0) 240) (ew0 segment) := by
    obtain ⟨h0, h1, h2⟩ := ew_fw hI.seg0
    have keepw {j : Nat} {v : BitVec 64} (hj : 8 ≤ j) (hj' : j + 8 ≤ 360)
        (hw : FWord m0 st.data j v) := fw_keep hwf hm (mid_writesIn hmid) hj' hw fun w hw _ ↦ by
      rw [hm0] at hw
      obtain rfl := List.mem_singleton.mp hw
      exact Or.inl hj
    exact fw_ew (keepw (by native_decide) (by native_decide) h0) (keepw (by native_decide) (by native_decide) h1)
      (keepw (by native_decide) (by native_decide) h2)
  have hseg1 : EWAt st1.data.dmem (off (fb m0) 264) (ew1 segment) := by
    obtain ⟨h0, h1, h2⟩ := ew_fw hI.seg1
    have keepw {j : Nat} {v : BitVec 64} (hj : 8 ≤ j) (hj' : j + 8 ≤ 360)
        (hw : FWord m0 st.data j v) := fw_keep hwf hm (mid_writesIn hmid) hj' hw fun w hw _ ↦ by
      rw [hm0] at hw
      obtain rfl := List.mem_singleton.mp hw
      exact Or.inl hj
    exact fw_ew (keepw (by native_decide) (by native_decide) h0) (keepw (by native_decide) (by native_decide) h1)
      (keepw (by native_decide) (by native_decide) h2)
  have hloc : Loc m0 st1.data segment slots := Loc.keep hI.loc hwf hm (mid_writesIn hmid) fun w hw _ ↦ by
    rw [hm0] at hw
    obtain rfl := List.mem_singleton.mp hw
    exact Or.inl (by native_decide)
  have hrw := rowFrame h hwf hm hI.row hmem
  refine call_mul h c hmul hc hdi ?_ ?_ fun st2 hp2 c2 hm2 hW ↦ ?_
  · rw [hsi]; exact mul_arg_local h c (by native_decide) (by native_decide)
  · rwa [hdx]
  have hslots := keep_read h rfl h.slotsOk.2 h.rowSlot h.slotStack h.slotsAt c
  have he := hm2.1
  rw [hdi, hsi, hdx, ewOf_of_ewAt hs, ewOf_of_ewAt (ewsAt_getD hslots hslot)] at he
  have hsv := hm2.2.2.1
  have keep (r : Reg64) (hr : r ∈ [.rbx, .r13, .r14, .rbp]) (hc : calleeSaved r = true) :
      reg st2.data r = reg st.data r := (hsv r hc).trans (hreg r (List.mem_cons_of_mem _ hr))
  obtain ⟨h0, h1, h2⟩ := ew_fw hseg1
  exact .done _ ⟨hp2.trans (by rw [Nat.add_assoc]; exact congrArg (fun o ↦ Host.addrOf (k + o)) b6_next),
    ⟨⟨c2, Loc.keepMul h c hm2 hdi hloc, hI.lane_lt, (keep .rbx (by simp) rfl).trans hI.rowReg,
      (keep .r13 (by simp) rfl).trans hI.weightReg, (keep .rbp (by simp) rfl).trans hI.laneReg,
      (keep .r14 (by simp) rfl).trans hI.leftReg, rowMul h hm2 hdi hW hrw⟩,
      (hsv .r15 rfl).trans ((matchedReg hm (hr (.r15, lane3) (by simp))).trans hidx),
      (hsv .r12 rfl).trans ((matchedReg hm (hr (.r12, .ptr 0 8) (by simp))).trans (eval_ptr0 8)), he,
      fw_ew (fw_mul_keep h c hm2 hdi (by native_decide) (by native_decide) h0)
        (fw_mul_keep h c hm2 hdi (by native_decide) (by native_decide) h1)
        (fw_mul_keep h c hm2 hdi (by native_decide) (by native_decide) h2)⟩⟩


private theorem finish_factor (hp : Placed code k) (h : PreOk m0 segment weights slots)
    {lane : Nat} {st : MachineState} (hpc : st.pc = Host.addrOf (k + b10Offset))
    (hI : LaneData m0 segment weights slots lane st.data)
    (hlo : reg st.data .rcx = (factor segment slots lane).c0.toBitVec)
    (hmid : reg st.data .rdi = (factor segment slots lane).c1.toBitVec)
    (hhi : reg st.data .r8 = (factor segment slots lane).c2.toBitVec) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + b11Offset) ∧
      LaneFactor m0 segment weights slots lane s.data) st := by
  have hwf := wf_frame h hI.ctx.frame.kept (ret := 0)
  refine exec_at (infix_of b10_in_code (by simp [b10]) hp) exit10 hwf nofun hpc
    (match_body hI.ctx.frame) fun st' hm hc ↦ ?_
  obtain ⟨hm0, hmem, hsi, hk⟩ := ok10
  have hd := hm.dmem_eq hwf hmem
  have keep (r : Reg64) (hr : r ∈ [.rbx, .r13, .r14, .rbp, .rcx, .rdi, .r8]) :
      reg st'.data r = reg st.data r := matchedReg hm (hk r hr)
  simp only [PcOk] at hc
  exact .done _ ⟨hc.trans (by rw [Nat.add_assoc]; exact congrArg (fun o ↦ Host.addrOf (k + o)) b10_next),
    ⟨⟨hI.ctx.of_pure hwf hm hm0 hmem, Loc.of_dmem_eq hI.loc hd, hI.lane_lt,
      (keep .rbx (by simp)).trans hI.rowReg, (keep .r13 (by simp)).trans hI.weightReg,
      (keep .rbp (by simp)).trans hI.laneReg, (keep .r14 (by simp)).trans hI.leftReg,
      hd.symm ▸ hI.row⟩, (keep .rcx (by simp)).trans hlo, (keep .rdi (by simp)).trans hmid,
      (keep .r8 (by simp)).trans hhi, (matchedReg hm hsi).trans (eval_ptr0 184)⟩⟩

private theorem second_term (hp : Placed code k) (h : PreOk m0 segment weights slots)
    (hmul : MulSpec) (hs : slots.size = 50) {lane : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b8Offset))
    (hI : First m0 segment weights slots lane st.data)
    (hlo : reg st.data .rcx = (term0 segment slots lane).c0.toBitVec)
    (hmid : reg st.data .rdi = (term0 segment slots lane).c1.toBitVec)
    (hhi : reg st.data .r8 = (term0 segment slots lane).c2.toBitVec) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + b11Offset) ∧
      LaneFactor m0 segment weights slots lane s.data) st := by
  let ret := (Host.addrOf (k + b8Offset + b8.length)).toBitVec
  have hwf := wf_frame h hI.ctx.frame.kept (ret := ret)
  have hm : Match (frameEnv m0 st.data frameBytes [] (fun _ ↦ 0) ret) slot1S st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hI.ctx.frame.rsp_eval, hI.temp.trans (eval_ptr0 8).symm,
      trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b8_in_code (by simp [b8]) hp) exit8 hwf (fun _ _ ↦ rfl) hpc hm
    fun st1 hm1 hc ↦ ?_
  obtain ⟨hb, hm0, hr, hk⟩ := ok8
  have hmem w (hw : w ∈ (Transcript.after b8 slot1S).mem) : w.r = 0 ∧ w.off + w.n ≤ frameBytes := by
    rw [hm0] at hw
    obtain rfl := List.mem_singleton.mp hw
    native_decide
  have c := hI.ctx.of_block h hwf hm1 hb hmem
  have hdx : reg st1.data .rdx = off (slA m0) (24 * (25 + lane)) := by
    rw [matchedReg hm1 (hr (.rdx, addS (.load 0 96 8) (scale8 (.reg .r15))) (by simp))]
    simp only [eval_add, eval_mul, eval_load, eval_reg, frame_reg, eval_lit, fw_read (hI.loc .slots1), hI.index,
      ← BitVec.ofNat_mul, off_add]
    congr 1
    omega
  have hsi : reg st1.data .rsi = off (fb m0) 264 := (matchedReg hm1 (hr (.rsi, .ptr 0 264) (by simp))).trans (eval_ptr0 264)
  have hdi : reg st1.data .rdi = off (fb m0) 8 := (matchedReg hm1 (hr (.rdi, .ptr 0 8) (by simp))).trans (eval_ptr0 8)
  have hlt := hI.lane_lt
  have hslot : 25 + lane < slots.size := by omega
  have ha := mul_arg h c (Mapped.keeps h.slotsOk.1 c.frame.kept) h.slotsOk.2 h.slotStack
    (o := 24 * (25 + lane)) (n := 24 * slots.size) (by omega)
  have keepw {j : Nat} {v : BitVec 64} (hj : 8 ≤ j) (hj' : j + 8 ≤ 360)
      (hw : FWord m0 st.data j v) := fw_keep hwf hm1 (mid_writesIn hb) hj' hw fun w hw _ ↦ by
    rw [hm0] at hw
    obtain rfl := List.mem_singleton.mp hw
    exact Or.inl hj
  obtain ⟨he0, he1, he2⟩ := ew_fw hI.seg1
  have he : EWAt st1.data.dmem (off (fb m0) 264) (ew1 segment) :=
    fw_ew (keepw (by native_decide) (by native_decide) he0) (keepw (by native_decide) (by native_decide) he1)
      (keepw (by native_decide) (by native_decide) he2)
  have hloc : Loc m0 st1.data segment slots := by
    intro o v ho
    exact keepw (by have := ho.bounds.1; omega) (by have := ho.bounds.2; omega) (hI.loc ho)
  have hrow := rowFrame h hwf hm1 hI.row hmem
  refine call_mul h c hmul hc hdi ?_ ?_ fun st2 hp2 c2 hm2 hW ↦ ?_
  · rw [hsi]; exact mul_arg_local h c (by native_decide) (by native_decide)
  · rwa [hdx]
  have hslots := keep_read h rfl h.slotsOk.2 h.rowSlot h.slotStack h.slotsAt c
  have hprod := hm2.1
  rw [hdi, hsi, hdx, ewOf_of_ewAt he, ewOf_of_ewAt (ewsAt_getD hslots hslot)] at hprod
  change EWAt st2.data.dmem (off (fb m0) 8) (term1 segment slots lane) at hprod
  obtain ⟨hh0, hh1, hh2⟩ := ew_fw hprod
  have hloc2 : Loc m0 st2.data segment slots := Loc.keepMul h c hm2 hdi hloc
  have hrow2 := rowMul h hm2 hdi hW hrow
  have hsv := hm2.2.2.1
  have keep (r : Reg64) (hr : r ∈ [.r13, .r14, .rbp]) (hc : calleeSaved r = true) :
      reg st2.data r = reg st.data r := (hsv r hc).trans (matchedReg hm1 (hk r hr))
  have hlo2 := (hsv .rbx rfl).trans ((matchedReg hm1 (hr (.rbx, .reg .rcx) (by simp))).trans hlo)
  have hmid2 := (hsv .r15 rfl).trans ((matchedReg hm1 (hr (.r15, .reg .rdi) (by simp))).trans hmid)
  have hhi2 := (hsv .r12 rfl).trans ((matchedReg hm1 (hr (.r12, .reg .r8) (by simp))).trans hhi)
  have hwf2 := wf_frame h c2.frame.kept (ret := 0)
  refine exec_at (infix_of b9_in_code (by simp [b9]) hp) exit9 hwf2 nofun
    (hp2.trans (by rw [Nat.add_assoc]; exact congrArg (fun o ↦ Host.addrOf (k + o)) b8_next))
    (match_body c2.frame) fun st3 hm3 hp3 ↦ ?_
  obtain ⟨hb9, hm9, hr9, hk9⟩ := ok9
  have hd := hm3.dmem_eq hwf2 hm9
  simp only [PcOk] at hp3
  have hR : LaneData m0 segment weights slots lane st3.data :=
    ⟨c2.of_pure hwf2 hm3 hb9 hm9, Loc.of_dmem_eq hloc2 hd, hI.lane_lt,
      (matchedReg hm3 (hr9 (.rbx, .load 0 32 8) (by simp))).trans (fw_read (hloc2 .row)),
      (matchedReg hm3 (hk9 .r13 (by simp))).trans ((keep .r13 (by simp) rfl).trans hI.weightReg),
      (matchedReg hm3 (hk9 .rbp (by simp))).trans ((keep .rbp (by simp) rfl).trans hI.laneReg),
      (matchedReg hm3 (hk9 .r14 (by simp))).trans ((keep .r14 (by simp) rfl).trans hI.leftReg),
      hd.symm ▸ hrow2⟩
  have hf : factor segment slots lane = term0 segment slots lane + term1 segment slots lane :=
    slotLaneFactor_two _ _ _ hs
  have hl := add_limbs (term0 segment slots lane) (term1 segment slots lane)
  have hp10 : st3.pc = Host.addrOf (k + b10Offset) := hp3.trans (by
    rw [Nat.add_assoc]
    exact congrArg (fun o ↦ Host.addrOf (k + o)) b9_next)
  refine finish_factor hp h hp10 hR ?_ ?_ ?_
  · rw [matchedReg hm3 (hr9 (.rcx, xorS (.reg .rbx) (.load 0 8 8)) (by simp)), hf]
    simpa only [eval_xor, eval_reg, frame_reg, eval_load, hlo2, fw_read hh0] using hl.1
  · rw [matchedReg hm3 (hr9 (.rdi, xorS (.reg .r15) (.load 0 16 8)) (by simp)), hf]
    simpa only [eval_xor, eval_reg, frame_reg, eval_load, hmid2, fw_read hh1] using hl.2.1
  · rw [matchedReg hm3 (hr9 (.r8, xorS (.reg .r12) (.load 0 24 8)) (by simp)), hf]
    simpa only [eval_xor, eval_reg, frame_reg, eval_load, hhi2, fw_read hh2] using hl.2.2

private theorem segment_finish (hp : Placed code k) (h : PreOk m0 segment weights slots)
    (hmul : MulSpec) {lane : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b7Offset))
    (hI : First m0 segment weights slots lane st.data) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + b11Offset) ∧
      LaneFactor m0 segment weights slots lane s.data) st := by
  have hwf := wf_frame h hI.ctx.frame.kept (ret := 0)
  refine exec_at (infix_of b7_in_code (by simp [b7]) hp) exit7 hwf nofun hpc
    (match_body hI.ctx.frame) fun st' hm hc ↦ ?_
  obtain ⟨hb, hmem, hr, hk⟩ := ok7
  have hd := hm.dmem_eq hwf hmem
  obtain ⟨hh0, hh1, hh2⟩ := ew_fw hI.prod
  have hlo := (matchedReg hm (hr (.rcx, .load 0 8 8) (by simp))).trans (fw_read hh0)
  have hmid := (matchedReg hm (hr (.rdi, .load 0 16 8) (by simp))).trans (fw_read hh1)
  have hhi := (matchedReg hm (hr (.r8, .load 0 24 8) (by simp))).trans (fw_read hh2)
  have hR : LaneData m0 segment weights slots lane st'.data :=
    ⟨hI.ctx.of_pure hwf hm hb hmem, Loc.of_dmem_eq hI.loc hd, hI.lane_lt,
      (matchedReg hm (hk .rbx (by simp))).trans hI.rowReg,
      (matchedReg hm (hk .r13 (by simp))).trans hI.weightReg,
      (matchedReg hm (hk .rbp (by simp))).trans hI.laneReg,
      (matchedReg hm (hk .r14 (by simp))).trans hI.leftReg, hd.symm ▸ hI.row⟩
  rcases h.slotSize with hs | hs
  · have hcnd : (lt25 104).eval (frameEnv m0 st.data frameBytes []) = true := by
      simp only [SBool.eval, CmpOp.apply, low_W64, eval_load, eval_lit, fw_read (hI.loc .tail), hs]
      native_decide
    simp only [PcOk, hcnd, ite_true] at hc
    have hf : factor segment slots lane = term0 segment slots lane := slotLaneFactor_one _ _ _ hs
    exact finish_factor hp h (hc.trans (label_of_infix hp b10_in_code rfl)) hR
      (hf.symm ▸ hlo) (hf.symm ▸ hmid) (hf.symm ▸ hhi)
  · have hcnd : (lt25 104).eval (frameEnv m0 st.data frameBytes []) = false := by
      simp only [SBool.eval, CmpOp.apply, low_W64, eval_load, eval_lit, fw_read (hI.loc .tail), hs]
      native_decide
    simp only [PcOk, hcnd, Bool.false_eq_true, ite_false] at hc
    have hp8 : st'.pc = Host.addrOf (k + b8Offset) := hc.trans (by
      rw [Nat.add_assoc]
      exact congrArg (fun o ↦ Host.addrOf (k + o)) b7_next)
    exact second_term hp h hmul hs hp8
      ⟨hR, (matchedReg hm (hk .r15 (by simp))).trans hI.index,
        (matchedReg hm (hk .r12 (by simp))).trans hI.temp, hd.symm ▸ hI.prod, hd.symm ▸ hI.seg1⟩
      hlo hmid hhi

theorem lane_factor (hp : Placed code k) (h : PreOk m0 segment weights slots)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost) {lane : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b3Offset))
    (hI : LaneHead m0 segment weights slots lane st.data) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + b11Offset) ∧
      LaneFactor m0 segment weights slots lane s.data) st :=
  (segment_copy hp h hpc hI).bind fun _ ⟨hc, hi⟩ ↦
    (first_term hp h hmul hc hi).bind fun _ ⟨hc, hi⟩ ↦ segment_finish hp h hmul hc hi
end

end NativeRustcVmX64.KeccakGkr.SlotWeights
