module

public import Bridge.NativeRustcVmArm.Code.Vm.EWMul.Names
public import Bridge.NativeRustcVmArm.Code.Vm.Memcpy.Names
public import NativeRustcVmArm.KeccakGkr.FirstClaim.Tail
import NativeRustcVmArm.Bus.Frame
import NativeVm.Equiv.Field
public meta import Bridge.NativeRustcVmArm.Code.Vm.FirstClaim
public meta import Elf.Arm.Sym

/-! Compute the last segment's contribution, copy the buffers, and return the claim. -/

namespace NativeRustcVmArm.KeccakGkr.FirstClaim

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model LeanVM.Protocol.Verifier
open NativeRustcVmArm.Vm.FirstClaim NativeRustcVmArm.Arrays NativeRustcVmArm.Sumcheck
open NativeRustcVm (Region EWAt WordAt BufEWAt)
open NativeRustcVm.KeccakGkr (claimBytes)

@[expose] public section

/-- `b29` reads the committed value from the pointer saved in frame word 8. -/
def productS : SState := init [(1344, true), (24, false)] (.ptr 0 0) [] [] [] [(.load 0 8 8, 1, 0)]

/-- `b32` writes the tag and all three limbs of the claim's value. -/
def resultS : SState := init [(32, false)] .sp [(.X22, .ptr 0 0)]

end

set_option Elab.async false
set_option linter.concreteInstances false
sym_block run_product := exec b29 productS
sym_block run_result := exec b32 resultS

variable {inst segment output : Array EW} {m0 st st' : MachineData}

private theorem segment_weight (hsg : segment.size = 1) :
    (eqKernel segment).getD (keccakSegments - 1) 0 = segment.getD 0 0 := by
  apply NativeVm.Equiv.EW.toE_injective
  rw [show keccakSegments - 1 = 1 by native_decide, NativeVm.Math.Keccak.eqKernel_getD _ (by rw [hsg]; native_decide)]
  simp [hsg]

private theorem out_ok [Labels] (hpre : FirstClaimPre inst segment output m0) :
    Region.Ok m0.dmem ⟨outA m0, 1152⟩ :=
  Areas.ok (pre_areas hpre) (Or.inl (show (⟨outA m0, 8 + claimBytes⟩ : Region) ∈ wsOf m0 from by simp))

private theorem copy_pre [Labels] (hpre : FirstClaimPre inst segment output m0) (hb : Body m0 st)
    {o o' n : Nat} (hon : o + n ≤ 1152) (hon' : o' + n ≤ 1344) (hn : 0 < n)
    (hd : st.regs.X0.toBitVec = outA m0 + BitVec.ofNat 64 o)
    (hs : st.regs.X1.toBitVec = fbA m0 + BitVec.ofNat 64 o') (hl : st.regs.X2.toNat = n) :
    MemcpyPre st := by
  have hdst := sub_ok (out_ok hpre) hon
  have hsrc := local_readable hpre hb hon'
  unfold MemcpyPre
  rw [hd, hs, hl]
  exact ⟨Mapped.kept' hdst.1 hb.kept, hsrc.1, hdst.2, hsrc.2, out_local_apart hpre hon hon' hn hn⟩

private theorem copy_body [Labels] (hpre : FirstClaimPre inst segment output m0) (hb : Body m0 st)
    {o n : Nat} (hon : o + n ≤ 1152)
    (hch : SameOutside st.dmem st'.dmem (InRange (outA m0 + BitVec.ofNat 64 o) n))
    (hsv : Saved st st') : Body m0 st' :=
  hb.call (n := 0) hpre.1 (by native_decide) slots_le' (wsOff hpre) hch
    (fun p h => Or.inr ⟨⟨outA m0, 8 + claimBytes⟩, by simp, Arrays.inRange_mono h hon⟩) hsv

private theorem scalar [Labels] (hpre : FirstClaimPre inst segment output m0) (hb : Body m0 st)
    {a : BitVec 64} (hr : ewsRegion a 1 ∈ rsOf m0 inst.size) :
    Readable st a 24 ∧ OffStack st a 24 ewMulStack ∧ EWAt st.dmem a (NativeRustcVm.ewOf m0.dmem a) := by
  have ho := Areas.ok (pre_areas hpre) (Or.inr hr)
  have he := NativeRustcVm.ewAt_of_mapped ho.1
  have hw := hb.bytesAt (pre_areas hpre) hpre.1 hr (o := 0)
    (bs := NativeRustcVm.ewBytes (NativeRustcVm.ewOf m0.dmem a))
    (by rw [NativeRustcVm.length_ewBytes]; exact Nat.le_refl 24)
    (by rw [NativeRustcVm.addr_add_zero]; exact he)
  refine ⟨⟨Mapped.kept' ho.1 hb.kept, ho.2⟩, ?_, ?_⟩
  · exact hb.apart_callee hpre.1 (by native_decide) (NativeRustcVm.Apart.symm (Areas.stack_rs (pre_areas hpre) hr))
  · rw [NativeRustcVm.addr_add_zero] at hw
    exact hw

private abbrev lastOf (m0 : MachineData) (segment : Array EW) : EW :=
  (eqKernel segment).getD (keccakSegments - 1) 0 * firstOutputValue m0

private structure MulDone (m0 : MachineData) (inst segment output : Array EW) (st : MachineData) : Prop where
  prepared : PDone m0 inst segment output st
  value : EWAt st.dmem (fbA m0 + BitVec.ofNat 64 1224) (lastOf m0 segment)
  committed : (⟨st.regs.X19, st.regs.X20, st.regs.X21⟩ : EW) = firstCommitted m0

private structure Copied (m0 : MachineData) (inst segment output : Array EW) (st : MachineData) : Prop where
  body : Body m0 st
  mu : BufEWAt st.dmem (outA m0 + BitVec.ofNat 64 32) 16 (eqKernel (inst.extract 0 4)).toList
  pt : BufEWAt st.dmem (outA m0 + BitVec.ofNat 64 424) 30 (pointOf inst segment).toList
  weights : ElemsAt st.dmem (firstWeights m0) ((keccakOutputWeights output).getD · 0) 1600
  out : st.regs.X22.toBitVec = outA m0
  value : (⟨st.regs.X19, st.regs.X20, st.regs.X21⟩ : EW) = firstCommitted m0 + lastOf m0 segment

variable [Host] {k : Nat}

private theorem last_segment (hp : Placed code k) (hpre : FirstClaimPre inst segment output m0)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + b29Offset)) (h : PDone m0 inst segment output s.data) :
    Eventually (step1 Host.exe) (fun s' => s'.pc = Host.addrOf (k + b30Offset) ∧
      MulDone m0 inst segment output s'.data) s := by
  have hb := h.ctx.body
  have hsg : segment.size = 1 := hpre.2.2.2.2.2.2.1
  have hsgm : NativeRustcVm.EWsAt m0.dmem m0.regs.X3.toBitVec segment.toList := hpre.2.2.2.2.2.2.2.1
  have hs : ewsRegion m0.regs.X3.toBitVec 1 ∈ rsOf m0 inst.size := by simp
  have ho : ewsRegion m0.regs.X5.toBitVec 1 ∈ rsOf m0 inst.size := by simp
  have hc : ewsRegion m0.regs.X6.toBitVec 1 ∈ rsOf m0 inst.size := by simp
  obtain ⟨hsr, hso, hsEW⟩ := scalar hpre hb hs
  obtain ⟨hor, hoo, hoEW⟩ := scalar hpre hb ho
  obtain ⟨hcr, _, hcEW⟩ := scalar hpre hb hc
  have hsval : NativeRustcVm.ewOf m0.dmem m0.regs.X3.toBitVec = segment.getD 0 0 := by
    have hh := ewsAt_getD hsgm (i := 0) (by omega)
    rw [show 24 * 0 = 0 from rfl, NativeRustcVm.addr_add_zero] at hh
    exact NativeRustcVm.ewOf_of_ewAt hh
  let e := Env.ofMachine s.data [(fbA m0, 1344), (m0.regs.X6.toBitVec, 24)]
  have hf := frame_word_ok hpre
  have hApart := arg_local_apart hpre hc (o := 0) (n := 1344) (by native_decide)
  rw [NativeRustcVm.addr_add_zero] at hApart
  have hwf : e.WF := Bus.wf_two (Mapped.kept' hf.1 hb.kept) hf.2 hcr.1 hcr.2 hApart.symm
  have h8 : e.load 0 8 8 = m0.regs.X6.toBitVec :=
    slot_load (env := e) (r := 0) (o := 8) (x := .X6) h.ctx.args (by simp [argSlots])
  have h16 : e.load 0 16 8 = m0.regs.X5.toBitVec :=
    slot_load (env := e) (r := 0) (o := 16) (x := .X5) h.ctx.args (by simp [argSlots])
  have h24 : e.load 0 24 8 = m0.regs.X3.toBitVec :=
    slot_load (env := e) (r := 0) (o := 24) (x := .X3) h.ctx.args (by simp [argSlots])
  have hm : Match e productS s.data := match_ofMachine
    ⟨rfl, fun _ => frame_aligned hpre.1 (F := 1344) (by native_decide) rfl, rfl, nofun, trivial⟩
    (by change s.data.regs.SP.toBitVec = fbA m0 + 0#64; rw [BitVec.add_zero]; exact hb.sp)
    trivial trivial trivial
    ⟨h8.trans (BitVec.add_zero _).symm, trivial⟩
  refine exec_at (b29_in_code.trans hp.1 (by simp [b29])) run_product hwf hpc hm fun s1 hm1 hpc1 => ?_
  have hb1 := hb.of_block hm hm1 hwf rfl all_slots (by native_decide)
  have hd1 : s1.data.dmem = s.data.dmem := hm1.dmem_eq hwf rfl
  have hctx1 := h.ctx.of_dmem hb1 hd1
  have hx0 : s1.data.regs.X0.toBitVec = fbA m0 + BitVec.ofNat 64 1224 := hm1.regs .X0 (.ptr 0 1224) rfl
  have hx1 : s1.data.regs.X1.toBitVec = m0.regs.X3.toBitVec := (hm1.regs .X1 _ rfl).trans h24
  have hx2 : s1.data.regs.X2.toBitVec = m0.regs.X5.toBitVec := (hm1.regs .X2 _ rfl).trans h16
  have hlo : EWAt e.mem0 (e.base 1 + BitVec.ofNat 64 0) (firstCommitted m0) := by
    change EWAt s.data.dmem (m0.regs.X6.toBitVec + BitVec.ofNat 64 0) _
    rw [NativeRustcVm.addr_add_zero]; exact hcEW
  obtain ⟨v0, v1, v2⟩ := load_ew hlo
  have hc1 : (⟨s1.data.regs.X19, s1.data.regs.X20, s1.data.regs.X21⟩ : EW) = firstCommitted m0 := by
    change EW.mk _ _ _ = EW.mk (firstCommitted m0).c0 (firstCommitted m0).c1 (firstCommitted m0).c2
    rw [EW.mk.injEq]
    exact ⟨UInt64.toBitVec_inj.mp ((hm1.regs .X19 (.load 1 0 8) rfl).trans v0),
      UInt64.toBitVec_inj.mp ((hm1.regs .X20 (.load 1 8 8) rfl).trans v1),
      UInt64.toBitVec_inj.mp ((hm1.regs .X21 (.load 1 16 8) rfl).trans v2)⟩
  have hSP : s1.data.regs.SP = s.data.regs.SP := Match.sp_eq hm hm1 rfl
  refine call_then hpc1 hmul ⟨hb1.stackOk hpre.1 (by native_decide) (by native_decide),
    by rw [hx0]; exact local_readable hpre hb1 (by native_decide),
    by rw [hx0]; exact local_offStack hpre hb1 (by native_decide) (by native_decide),
    by rw [hx1, Readable, hd1]; exact hsr, by rw [hx1, OffStack, stackBelow, hSP]; exact hso,
    by rw [hx2, Readable, hd1]; exact hor, by rw [hx2, OffStack, stackBelow, hSP]; exact hoo⟩
      fun s2 hpc2 ⟨hprod, hch, hsv⟩ => ?_
  have hval := hprod _ _ (by rw [hx1, hd1]; exact hsEW) (by rw [hx2, hd1]; exact hoEW)
  rw [hx0, hsval, ← segment_weight hsg] at hval
  rw [hx0] at hch
  have hctx2 := hctx1.local_call hpre (n := ewMulStack) (by native_decide) (by native_decide) (by native_decide) hch (fun _ hw => hw) hsv
  have keepBuf {o N : Nat} (hon : o + (8 + 24 * N) ≤ 1224) {xs : List EW}
      (h0 : BufEWAt s.data.dmem (fbA m0 + BitVec.ofNat 64 o) N xs) :
      BufEWAt s2.data.dmem (fbA m0 + BitVec.ofNat 64 o) N xs :=
    NativeRustcVm.Layout.BufEWAt.of_same (hd1.symm ▸ h0)
      (local_same hpre hb1 (by omega) (by native_decide) (o' := 1224) (n' := 24) (by native_decide) (Or.inl hon)
        hch (fun _ h => h.elim (fun h => Or.inr (Or.inr h)) Or.inl)) (Nat.le_refl _)
  refine .done _ ⟨by simpa [Nat.add_assoc, b29_next] using hpc2,
    ⟨hctx2, keepBuf (by native_decide) h.mu, keepBuf (by native_decide) h.pt⟩, hval, ?_⟩
  change EW.mk (s2.data.regs.getXReg .X19) (s2.data.regs.getXReg .X20) (s2.data.regs.getXReg .X21) = _
  rw [hsv.1 .X19 rfl, hsv.1 .X20 rfl, hsv.1 .X21 rfl]
  exact hc1

private theorem copy_buffers (hp : Placed code k) (hpre : FirstClaimPre inst segment output m0)
    (hmemcpy : Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + b30Offset)) (h : MulDone m0 inst segment output s.data) :
    Eventually (step1 Host.exe) (fun s' => s'.pc = Host.addrOf (k + b32Offset) ∧
      Copied m0 inst segment output s'.data) s := by
  let e := Env.ofMachine s.data [(fbA m0, 1344)]
  have hctx := h.prepared.ctx
  have hwf := body_wf hpre hctx.body
  have hm := body_match hpre hctx.body
  refine exec_at (b30_in_code.trans hp.1 (by simp [b30])) e30 hwf hpc hm fun s1 hm1 hpc1 => ?_
  have hb1 := hctx.body.of_block hm hm1 hwf rfl all_slots (by native_decide)
  have hd1 : s1.data.dmem = s.data.dmem := hm1.dmem_eq hwf rfl
  have h22 : s1.data.regs.X22.toBitVec = outA m0 :=
    (hm1.regs .X22 _ rfl).trans (hctx.args.load (o := 48) (r := .X0) (by simp [argSlots]))
  obtain ⟨a0, a1, a2⟩ := load_ew (env := e) (r := 0) (o := 1224) h.value
  have val {T : SState} (hm' : Match e T s1.data) (r : XReg) (o : Nat) (c : UInt64)
      (hc : e.load 0 o 8 = c.toBitVec) (hr : T.reg r = some (.bin .eor .W64 (.load 0 o 8) (.reg r))) :
      (s1.data.regs.getXReg r).toBitVec = (c ^^^ s.data.regs.getXReg r).toBitVec := by
    rw [hm'.regs r _ hr]
    sym_simp
    rw [hc, UInt64.toBitVec_xor]
    rfl
  have hv : (⟨s1.data.regs.X19, s1.data.regs.X20, s1.data.regs.X21⟩ : EW) = firstCommitted m0 + lastOf m0 segment := by
    rw [← h.committed]
    change EW.mk _ _ _ = EW.mk _ _ _
    rw [EW.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> apply UInt64.toBitVec_inj.mp
    · exact (val hm1 .X19 1224 _ a0 rfl).trans (congrArg UInt64.toBitVec (UInt64.xor_comm _ _))
    · exact (val hm1 .X20 1232 _ a1 rfl).trans (congrArg UInt64.toBitVec (UInt64.xor_comm _ _))
    · exact (val hm1 .X21 1240 _ a2 rfl).trans (congrArg UInt64.toBitVec (UInt64.xor_comm _ _))
  have hx0 : s1.data.regs.X0.toBitVec = outA m0 + BitVec.ofNat 64 32 := by
    show (s1.data.regs.getXReg .X0).toBitVec = _
    rw [hm1.regs .X0 _ rfl]
    sym_simp
    exact congrArg (· + 32#64) (hctx.args.load (o := 48) (r := .X0) (by simp [argSlots]))
  have hx1 : s1.data.regs.X1.toBitVec = fbA m0 + BitVec.ofNat 64 104 := hm1.regs .X1 (.ptr 0 104) rfl
  have hx2 : s1.data.regs.X2.toNat = 392 := congrArg BitVec.toNat (hm1.regs .X2 (.lit 392) rfl)
  refine call_then hpc1 hmemcpy (copy_pre hpre hb1 (by native_decide) (by native_decide) (by native_decide) hx0 hx1 hx2)
    fun s2 hpc2 ⟨_, hcp2, hch2, hsv2⟩ => ?_
  rw [hx0, hx1, hx2] at hcp2
  rw [hx0, hx2] at hch2
  have hb2 := copy_body hpre hb1 (by native_decide) hch2 hsv2
  have hmu2 := BufEWAt.copy (N := 16) (d := s1.data.dmem) (src := fbA m0 + BitVec.ofNat 64 104)
    (hd1.symm ▸ h.prepared.mu) hcp2
  have hpt2 : BufEWAt s2.data.dmem (fbA m0 + BitVec.ofNat 64 496) 30 (pointOf inst segment).toList :=
    NativeRustcVm.Layout.BufEWAt.of_same (hd1.symm ▸ h.prepared.pt)
      (local_same_out hpre (o := 496) (n := 728) (by native_decide) (by native_decide) (by native_decide) hch2) (by native_decide)
  have hw2 := w_keep_out hpre (hd1.symm ▸ hctx.weights) hch2 fun _ hw => Arrays.inRange_mono hw (by native_decide)
  refine exec_at (b31_in_code.trans hp.1 (by simp [b31])) e31 (Env.wf_nil _) hpc2 (match_nil _)
    fun s3 hm3 hpc3 => ?_
  have hb3 := hb2.of_block (match_nil _) hm3 (Env.wf_nil _) rfl all_slots (by native_decide)
  have hd3 : s3.data.dmem = s2.data.dmem := hm3.dmem_eq (Env.wf_nil _) rfl
  have h22' : (s2.data.regs.getXReg .X22).toBitVec = outA m0 := by rw [hsv2.1 .X22 rfl]; exact h22
  have hy0 : s3.data.regs.X0.toBitVec = outA m0 + BitVec.ofNat 64 424 := by
    show (s3.data.regs.getXReg .X0).toBitVec = _
    rw [hm3.regs .X0 _ rfl]
    sym_simp
    exact congrArg (· + 424#64) h22'
  have hy1 : s3.data.regs.X1.toBitVec = fbA m0 + BitVec.ofNat 64 496 := by
    change (s3.data.regs.getXReg .X1).toBitVec = _
    rw [hm3.regs .X1 (.bin .add .W64 .sp (.lit 496)) rfl]
    sym_simp
    change s2.data.regs.SP.toBitVec + 496#64 = _
    rw [hb2.sp]
  have hy2 : s3.data.regs.X2.toNat = 728 := congrArg BitVec.toNat (hm3.regs .X2 (.lit 728) rfl)
  refine call_then hpc3 hmemcpy (copy_pre hpre hb3 (by native_decide) (by native_decide) (by native_decide) hy0 hy1 hy2)
    fun s4 hpc4 ⟨_, hcp4, hch4, hsv4⟩ => ?_
  rw [hy0, hy1, hy2] at hcp4
  rw [hy0, hy2] at hch4
  have hb4 := copy_body hpre hb3 (by native_decide) hch4 hsv4
  have hpt4 := BufEWAt.copy (N := 30) (d := s3.data.dmem) (src := fbA m0 + BitVec.ofNat 64 496)
    (hd3.symm ▸ hpt2) hcp4
  have hmu4 : BufEWAt s4.data.dmem (outA m0 + BitVec.ofNat 64 32) 16 (eqKernel (inst.extract 0 4)).toList :=
    NativeRustcVm.Layout.BufEWAt.of_same (hd3.symm ▸ hmu2)
      (out_same hch4 (o := 32) (n := 392) (o' := 424) (n' := 728) (by native_decide) (by native_decide)
        (by native_decide) fun _ h => h) (by native_decide)
  have hw4 := w_keep_out hpre (hd3.symm ▸ hw2) hch4 fun _ hw => Arrays.inRange_mono hw (by native_decide)
  have hk3 := KeccakGkr.Match.regs_keep (match_nil _) hm3 [.X19, .X20, .X21, .X22] (by native_decide)
  have hregs : ∀ r ∈ [XReg.X19, .X20, .X21, .X22], s4.data.regs.getXReg r = s1.data.regs.getXReg r := by
    intro r hr
    have he := hk3 r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact (hsv4.1 _ rfl).trans (he.trans (hsv2.1 _ rfl))
  refine .done _ ⟨by simpa [Nat.add_assoc, b31_next] using hpc4, hb4, hmu4, hpt4, hw4, ?_, ?_⟩
  · exact (congrArg UInt64.toBitVec (hregs .X22 (by simp))).trans h22
  · change EW.mk (s4.data.regs.getXReg .X19) (s4.data.regs.getXReg .X20) (s4.data.regs.getXReg .X21) = _
    rw [hregs .X19 (by simp), hregs .X20 (by simp), hregs .X21 (by simp)]
    exact hv

omit [Host] in
private theorem claim_weights {d : DataMem}
    (hw : ElemsAt d (firstWeights m0) ((keccakOutputWeights output).getD · 0) 1600) :
    NativeRustcVm.KeccakGkr.WeightsAt d (firstWeights m0)
      (keccakFirstClaim inst segment (keccakOutputWeights output, firstOutputValue m0) (firstCommitted m0)) := by
  have hlen := NativeVm.Math.Keccak.keccakOutputWeights_size output
  generalize keccakOutputWeights output = weights at hlen hw ⊢
  show weights.size = keccakBits ∧ NativeRustcVm.EWsAt d (firstWeights m0) weights.toList
  refine ⟨hlen, ElemsAt.ewsAt ?_⟩
  rw [Array.length_toList, hlen]
  intro i hi
  show EWAt _ _ (weights.toList.getD i 0)
  rw [List.getD_eq_getElem?_getD, Array.getElem?_toList, ← Array.getD_eq_getD_getElem?]
  exact hw i hi

private theorem write_return (hp : Placed code k) (hpre : FirstClaimPre inst segment output m0)
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + b32Offset)) (h : Copied m0 inst segment output s.data) :
    Eventually (step1 Host.exe)
      (fun s' => s'.pc = retOf m0 ∧ FirstClaimPost inst segment output m0 s'.data) s := by
  have hout := sub_ok (out_ok hpre) (o := 0) (n := 32) (by native_decide)
  rw [NativeRustcVm.addr_add_zero] at hout
  let e := Env.ofMachine s.data [(outA m0, 32)]
  have hwf : e.WF := wf_one (Mapped.kept' hout.1 h.body.kept) hout.2
  have hm : Match e resultS s.data := match_ofMachine ⟨rfl, nofun, trivial⟩ rfl
    ⟨h.out.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  refine exec_at (b32_in_code.trans hp.1 (by simp [b32])) run_result hwf hpc hm fun s1 hm1 hpc1 => ?_
  have hs : SameOutside s.data.dmem s1.data.dmem (InRange (outA m0) 32) :=
    fun p hp' => hm1.sameOutside hwf p
      fun hw => hp' (Written.inRange (r := 0) (sz := 32) rfl hout.2 (by native_decide) hw)
  have hwrite (p : BitVec 64) (hw : InRange (outA m0) 32 p) : InRange (outA m0) (8 + claimBytes) p :=
    Nat.lt_of_lt_of_le hw (by native_decide)
  have hb1 := h.body.write hpre.1 (by native_decide) slots_le' (wsOff hpre) hm hm1 hwf rfl all_slots (by native_decide)
    fun p hw => ⟨⟨outA m0, 8 + claimBytes⟩, by simp,
      hwrite p (Written.inRange (r := 0) (sz := 32) rfl hout.2 (by native_decide) hw)⟩
  have hpc1' : s1.pc = Host.addrOf (k + b34Offset) := by
    simp only [PcOk] at hpc1
    exact hpc1.trans (hp.label (j := b34Offset) label_18_at)
  have htag : WordAt s1.data.dmem (outA m0) 1 := by
    have hh := Sumcheck.Match.wordAt_write hm1 (r := 0) (o := 0) (v := .lit 1) rfl (by native_decide) (by native_decide)
    rwa [NativeRustcVm.addr_add_zero] at hh
  have hval : EWAt s1.data.dmem (outA m0 + BitVec.ofNat 64 8) (firstCommitted m0 + lastOf m0 segment) := by
    have hh := KeccakGkr.Match.ewAt_write hm1 (r := 0) (o := 8) rfl (by native_decide) (v0 := .reg .X19)
      (v1 := .reg .X20) (v2 := .reg .X21) (by native_decide) (by native_decide) (by native_decide)
    change EWAt s1.data.dmem (outA m0 + BitVec.ofNat 64 8) ⟨s.data.regs.X19, s.data.regs.X20, s.data.regs.X21⟩ at hh
    rwa [h.value] at hh
  have hmu := NativeRustcVm.Layout.BufEWAt.of_same h.mu
    (out_same hs (o := 32) (n := 392) (o' := 0) (n' := 32) (by native_decide) (by native_decide) (by native_decide)
      fun _ h => by rwa [NativeRustcVm.addr_add_zero]) (by native_decide)
  have hpt := NativeRustcVm.Layout.BufEWAt.of_same h.pt
    (out_same hs (o := 424) (n := 728) (o' := 0) (n' := 32) (by native_decide) (by native_decide) (by native_decide)
      fun _ h => by rwa [NativeRustcVm.addr_add_zero]) (by native_decide)
  have hw := w_keep_out hpre h.weights hs hwrite
  have hwf1 := body_wf hpre hb1
  have hm1' := body_match hpre hb1
  refine exec_at (b34_in_code.trans hp.1 (by simp [b34])) e34 hwf1 hpc1' hm1' fun s2 hm2 hpc2 => .done _ ?_
  obtain ⟨hsv, hx30, hdm⟩ := hb1.saved hm2 hwf1
    (List.mem_map.mpr ⟨(1256, .X30), by simp [slots], rfl⟩) (by native_decide) rfl
  refine ⟨?_, hdm.symm ▸ htag, ?_, hdm.symm ▸ claim_weights hw,
    fun p h => by rw [hdm]; exact hb1.same p h, hsv⟩
  · simp only [PcOk] at hpc2
    rw [hpc2]
    simp only [retOf, hx30]
  · rw [hdm]
    refine ⟨hval, ?_, ?_⟩
    · show BufEWAt _ (outA m0 + BitVec.ofNat 64 8 + BitVec.ofNat 64 24) 16
        (eqKernel (inst.extract 0 4)).toList
      rw [NativeRustcVm.addr_add_add]; exact hmu
    · show BufEWAt _ (outA m0 + BitVec.ofNat 64 8 + BitVec.ofNat 64 416) 30 (pointOf inst segment).toList
      rw [NativeRustcVm.addr_add_add]; exact hpt

/-- From the prepared buffers to the successful return, with the exact cubic claim. -/
public theorem finish (hp : Placed code k) (hpre : FirstClaimPre inst segment output m0)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hmemcpy : Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + b29Offset)) (h : PDone m0 inst segment output s.data) :
    Eventually (step1 Host.exe)
      (fun s' => s'.pc = retOf m0 ∧ FirstClaimPost inst segment output m0 s'.data) s :=
  (last_segment hp hpre hmul hpc h).bind fun _ ⟨hpc', hI'⟩ =>
    (copy_buffers hp hpre hmemcpy hpc' hI').bind fun _ ⟨hpc'', hI''⟩ => write_return hp hpre hpc'' hI''

end NativeRustcVmArm.KeccakGkr.FirstClaim
