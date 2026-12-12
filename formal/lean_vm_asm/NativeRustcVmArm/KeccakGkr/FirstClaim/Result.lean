module

public import NativeRustcVmArm.Code.Vm.EWMul.Names
public import NativeRustcVmArm.Code.Vm.Memcpy.Names
public import NativeRustcVmArm.KeccakGkr.FirstClaim.Tail
import NativeRustcVmArm.Bus.Frame
import NativeVm.Equiv.Field
import NativeVm.Math.Keccak.FirstClaim

/-! `first_claim` blocks `b23`–`b28`: add the last segment's output, copy the buffers, and return. -/

namespace NativeRustcVmArm.KeccakGkr.FirstClaim

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model LeanVM.Protocol.Verifier
open NativeRustcVmArm.Vm.FirstClaim NativeRustcVmArm.Arrays NativeRustcVmArm.Sumcheck
open NativeRustcVm (Region)
open NativeRustcVm.KeccakGkr (claimBytes)

variable {inst segment outputWeights : Array EW} {m0 st st' : MachineData}

private theorem segment_weight (hsg : segment.size = 1) :
    (eqKernel segment).getD (keccakSegments - 1) 0 = segment.getD 0 0 := by
  apply NativeVm.Equiv.EW.toE_injective
  rw [show keccakSegments - 1 = 1 by decide, NativeVm.Math.Keccak.eqKernel_getD _ (by rw [hsg]; decide)]
  simp [hsg]

private theorem out_ok [Labels] (hpre : FirstClaimPre inst segment outputWeights m0) :
    Region.Ok m0.dmem ⟨outA m0, 776⟩ :=
  Areas.ok (pre_areas hpre) (Or.inl (show (⟨outA m0, 8 + claimBytes⟩ : Region) ∈ wsOf m0 from by simp))

private theorem copy_pre [Labels] (hpre : FirstClaimPre inst segment outputWeights m0) (hb : Body m0 st)
    {o o' n : Nat} (hon : o + n ≤ 776) (hon' : o' + n ≤ 944) (hn : 0 < n)
    (hd : st.regs.X0.toBitVec = outA m0 + BitVec.ofNat 64 o)
    (hs : st.regs.X1.toBitVec = fbA m0 + BitVec.ofNat 64 o') (hl : st.regs.X2.toNat = n) :
    MemcpyPre st := by
  have hdst := sub_ok (out_ok hpre) hon
  have hsrc := local_readable hpre hb hon'
  unfold MemcpyPre
  rw [hd, hs, hl]
  exact ⟨Mapped.kept' hdst.1 hb.kept, hsrc.1, hdst.2, hsrc.2, out_local_apart hpre hon hon' hn hn⟩

private theorem copy_body [Labels] (hpre : FirstClaimPre inst segment outputWeights m0) (hb : Body m0 st)
    {o n : Nat} (hon : o + n ≤ 776)
    (hch : SameOutside st.dmem st'.dmem (InRange (outA m0 + BitVec.ofNat 64 o) n))
    (hsv : Saved st st') : Body m0 st' :=
  hb.call (n := 0) hpre.1 (by decide) slots_le' (wsOff hpre) hch
    (fun p h ↦ Or.inr ⟨⟨outA m0, 8 + claimBytes⟩, by simp, inRange_mono h hon⟩) hsv

private def lastOf (m0 : MachineData) (segment : Array EW) : EW :=
  (eqKernel segment).getD (keccakSegments - 1) 0 * (⟨m0.regs.X5, m0.regs.X6⟩ : EW)

private structure MulDone (m0 : MachineData) (inst segment outputWeights : Array EW)
    (st : MachineData) : Prop where
  prepared : PDone m0 inst segment outputWeights st
  value : ewRet st = lastOf m0 segment

private structure Copied (m0 : MachineData) (inst segment outputWeights : Array EW)
    (st : MachineData) : Prop where
  body : Body m0 st
  mu : NativeRustcVm.BufEWAt st.dmem (outA m0 + BitVec.ofNat 64 24) 16
    (eqKernel (inst.extract 0 4)).toList
  pt : NativeRustcVm.BufEWAt st.dmem (outA m0 + BitVec.ofNat 64 288) 30 (pointOf inst segment).toList
  weights : ElemsAt st.dmem (firstWeights m0) ((keccakOutputWeights outputWeights).getD · 0) 1600
  out : st.regs.X21.toBitVec = outA m0
  value : (⟨st.regs.X19, st.regs.X20⟩ : EW) = firstCommitted m0 + lastOf m0 segment

variable [NativeRustcArm.Host] {k : Nat}

private theorem last_segment (hp : Placed code k) (hpre : FirstClaimPre inst segment outputWeights m0)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + b23Offset))
    (hI : PDone m0 inst segment outputWeights s.data) :
    Eventually (step1 Host.exe)
      (fun s' ↦ s'.pc = Host.addrOf (k + b24Offset) ∧ MulDone m0 inst segment outputWeights s'.data) s := by
  have hS := hpre.1
  have hA := pre_areas hpre
  have hws := wsOff hpre
  have hsg : segment.size = 1 := hpre.2.2.2.2.2.2.1
  have hsgm : NativeRustcVm.EWsAt m0.dmem m0.regs.X3.toBitVec segment.toList :=
    hpre.2.2.2.2.2.2.2.1
  have hsr : ewsRegion m0.regs.X3.toBitVec segment.size ∈ rsOf m0 inst.size := by rw [hsg]; simp
  have hsr' : (⟨m0.regs.X3.toBitVec, 16⟩ : Region) ∈ rsOf m0 inst.size := by
    change ewsRegion m0.regs.X3.toBitVec 1 ∈ rsOf m0 inst.size
    simp
  have hsok := Areas.ok hA (Or.inr hsr')
  obtain ⟨hfmap, hfnw, -⟩ := frame_ok hS (show 944 ≤ firstClaimStack by decide)
  -- Multiply the last segment's equality weight by the batched output value.
  let env := Env.ofMachine s.data [(fbA m0, 944), (m0.regs.X3.toBitVec, 16)]
  have hap : Apart (fbA m0) 944 m0.regs.X3.toBitVec 16 := by
    have h := arg_local_apart hpre hsr' (o := 0) (n := 944) (by decide)
    rw [NativeRustcVm.addr_add_zero] at h
    exact h.symm
  have hwf : env.WF := Bus.wf_two (Mapped.kept' hfmap hI.ctx.body.kept) hfnw
    (Mapped.kept' hsok.1 hI.ctx.body.kept) hsok.2 hap
  have hl48 : env.load 0 48 8 = m0.regs.X3.toBitVec := load_word (hI.ctx.args 4 (by show 4 < 10; decide))
  have hm : Match env segS s.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hS (F := 944) (by decide) rfl, rfl, nofun, trivial⟩
      (by rw [hI.ctx.body.sp]; simp [Sym.eval]) trivial trivial trivial
      ⟨by
        show env.load 0 48 8 = m0.regs.X3.toBitVec + BitVec.ofInt 64 0
        rw [hl48, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero], trivial⟩
  have hseg : NativeRustcVm.EWsAt s.data.dmem m0.regs.X3.toBitVec segment.toList := by
    have h := hI.ctx.body.bytesAt hA hS hsr (o := 0)
      (bs := segment.toList.flatMap NativeRustcVm.ewBytes)
      (by rw [length_flatMap_ewBytes, Array.length_toList]; simp [ewsRegion])
      (by rw [NativeRustcVm.addr_add_zero]; exact hsgm)
    rwa [NativeRustcVm.addr_add_zero] at h
  have hseg0 := ewsAt_getD hseg (i := 0) (by omega)
  obtain ⟨hl0, hl1⟩ := load_ew (env := env) (r := 1) (o := 0) hseg0
  have hl24 : env.load 0 24 8 = m0.regs.X5.toBitVec := load_word (hI.ctx.args 1 (by show 1 < 10; decide))
  have hl32 : env.load 0 32 8 = m0.regs.X6.toBitVec := load_word (hI.ctx.args 2 (by show 2 < 10; decide))
  refine exec_at (b23_in_code.trans hp.1 (by simp [b23])) e23 hwf hpc hm fun s1 hm1 hpc1 ↦ ?_
  have hb1 := hI.ctx.body.of_block hm hm1 hwf rfl all_slots (by decide)
  have hd1 : s1.data.dmem = s.data.dmem := hm1.dmem_eq hwf rfl
  have hc1 := hI.ctx.of_dmem hb1 hd1
  have hx0 : s1.data.regs.X0 = (segment.getD 0 0).c0 :=
    UInt64.toBitVec_inj.mp ((hm1.regs .X0 _ rfl).trans hl0)
  have hx1 : s1.data.regs.X1 = (segment.getD 0 0).c1 :=
    UInt64.toBitVec_inj.mp ((hm1.regs .X1 _ rfl).trans hl1)
  have hx2 : s1.data.regs.X2 = m0.regs.X5 := UInt64.toBitVec_inj.mp ((hm1.regs .X2 _ rfl).trans hl24)
  have hx3 : s1.data.regs.X3 = m0.regs.X6 := UInt64.toBitVec_inj.mp ((hm1.regs .X3 _ rfl).trans hl32)
  refine call_then hpc1 hmul (hb1.stackOk hS (by decide) (by decide)) fun s2 hpc2 hpost2 ↦ ?_
  obtain ⟨hr0, hr1, hch2, hsv2⟩ := hpost2
  have hb2 := hb1.call (n := ewMulStack) hS (by decide) slots_le' hws hch2 (fun _ h ↦ Or.inl h) hsv2
  have hc2 := hc1.keep hpre hb2 (n := ewMulStack) (o := 96) (k := 0) (by decide) (by decide)
    (by decide) hch2 fun _ h ↦ Or.inr h
  have hlast : ewRet s2.data = lastOf m0 segment := by
    unfold ewRet lastOf
    rw [hr0, hr1, hx0, hx1, hx2, hx3, segment_weight hsg]
    cases segment.getD 0 0
    rfl
  have hkeep2 {o n : Nat} (hon : o + (8 + 16 * n) ≤ 944) {xs : List EW}
      (h : NativeRustcVm.BufEWAt s.data.dmem (fbA m0 + BitVec.ofNat 64 o) n xs) :
      NativeRustcVm.BufEWAt s2.data.dmem (fbA m0 + BitVec.ofNat 64 o) n xs :=
    NativeRustcVm.Layout.BufEWAt.of_same (by rw [hd1]; exact h)
      (local_same hpre hb1 hon (by decide) (o' := 0) (n' := 0) (by decide) (Or.inr (Nat.zero_le _))
        hch2 (fun _ h ↦ Or.inl h)) (Nat.le_refl _)
  exact .done _ ⟨hpc2, ⟨hc2, hkeep2 (by decide) hI.mu, hkeep2 (by decide) hI.pt⟩, hlast⟩

private theorem copy_buffers (hp : Placed code k) (hpre : FirstClaimPre inst segment outputWeights m0)
    (hmemcpy : Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    {s2 : MachineState} (hpc2 : s2.pc = Host.addrOf (k + b24Offset))
    (hI : MulDone m0 inst segment outputWeights s2.data) :
    Eventually (step1 Host.exe)
      (fun s' ↦ s'.pc = Host.addrOf (k + b26Offset) ∧ Copied m0 inst segment outputWeights s'.data) s2 := by
  obtain ⟨⟨hc2, hmu2, hpt2⟩, hlast⟩ := hI
  have hb2 := hc2.body
  let last := lastOf m0 segment
  have hwf2 := body_wf hpre hb2
  have hm2 := body_match hpre hb2
  refine exec_at (b24_in_code.trans hp.1 (by simp [b24])) e24 hwf2 hpc2 hm2 fun s3 hm3 hpc3 ↦ ?_
  have hb3 := hb2.of_block hm2 hm3 hwf2 rfl all_slots (by decide)
  have hd3 : s3.data.dmem = s2.data.dmem := hm3.dmem_eq hwf2 rfl
  have h21 : s3.data.regs.X21.toBitVec = outA m0 :=
    (hm3.regs .X21 _ rfl).trans (hc2.args.load 7 (by show 7 < 10; decide))
  have hreg0 : s2.data.regs.X0 = last.c0 := congrArg EW.c0 hlast
  have hreg1 : s2.data.regs.X1 = last.c1 := congrArg EW.c1 hlast
  have hv19 : s3.data.regs.X19 = last.c0 ^^^ (firstCommitted m0).c0 := by
    apply UInt64.toBitVec_inj.mp
    show (s3.data.regs.getXReg .X19).toBitVec = _
    rw [hm3.regs .X19 _ rfl]
    have hl40 := hc2.args.load 3 (by show 3 < 10; decide)
    change (Env.ofMachine s2.data [(fbA m0, 960)]).load 0 40 8 = (firstCommitted m0).c0.toBitVec at hl40
    sym_simp
    rw [Env.ofMachine_regs, hl40, show s2.data.regs.getXReg .X0 = _ from hreg0, UInt64.toBitVec_xor]
  have hv20 : s3.data.regs.X20 = last.c1 ^^^ (firstCommitted m0).c1 := by
    apply UInt64.toBitVec_inj.mp
    show (s3.data.regs.getXReg .X20).toBitVec = _
    rw [hm3.regs .X20 _ rfl]
    have hl16 := hc2.args.load 0 (by show 0 < 10; decide)
    change (Env.ofMachine s2.data [(fbA m0, 960)]).load 0 16 8 = (firstCommitted m0).c1.toBitVec at hl16
    sym_simp
    rw [Env.ofMachine_regs, hl16, show s2.data.regs.getXReg .X1 = _ from hreg1, UInt64.toBitVec_xor]
  have hx0' : s3.data.regs.X0.toBitVec = outA m0 + BitVec.ofNat 64 24 := by
    show (s3.data.regs.getXReg .X0).toBitVec = _
    rw [hm3.regs .X0 _ rfl]
    sym_simp
    exact congrArg (· + 24#64) (hc2.args.load 7 (by show 7 < 10; decide))
  have hx1' : s3.data.regs.X1.toBitVec = fbA m0 + BitVec.ofNat 64 96 := hm3.regs .X1 _ rfl
  have hx2' : s3.data.regs.X2.toNat = 264 := by
    show (s3.data.regs.getXReg .X2).toBitVec.toNat = _
    rw [hm3.regs .X2 _ rfl]; rfl
  refine call_then hpc3 hmemcpy (copy_pre hpre hb3 (by decide) (by decide) (by decide) hx0' hx1' hx2')
    fun s4 hpc4 hpost4 ↦ ?_
  obtain ⟨-, hcp4, hch4, hsv4⟩ := hpost4
  rw [hx0', hx1', hx2'] at hcp4
  rw [hx0', hx2'] at hch4
  have hb4 := copy_body hpre hb3 (by decide) hch4 hsv4
  have hmu4 := BufEWAt.copy (N := 16) (d := s3.data.dmem) (src := fbA m0 + BitVec.ofNat 64 96)
    (hd3 ▸ hmu2) hcp4
  have hpt4 : NativeRustcVm.BufEWAt s4.data.dmem (fbA m0 + BitVec.ofNat 64 360) 30
      (pointOf inst segment).toList :=
    NativeRustcVm.Layout.BufEWAt.of_same (by rw [hd3]; exact hpt2)
      (local_same_out hpre (o := 360) (n := 488) (by decide) (by decide) (by decide) hch4) (by decide)
  have hw4 := w_keep_out hpre (by rw [hd3]; exact hc2.weights) hch4 fun _ h ↦ inRange_mono h (by decide)
  have hwf4 := body_wf hpre hb4
  have hm4 := body_match hpre hb4
  refine exec_at (b25_in_code.trans hp.1 (by simp [b25])) e25 hwf4 hpc4 hm4 fun s5 hm5 hpc5 ↦ ?_
  have hb5 := hb4.of_block hm4 hm5 hwf4 rfl all_slots (by decide)
  have hd5 : s5.data.dmem = s4.data.dmem := hm5.dmem_eq hwf4 rfl
  have h21' : (s4.data.regs.getXReg .X21).toBitVec = outA m0 := by
    rw [hsv4.1 .X21 rfl]; exact h21
  have hy0 : s5.data.regs.X0.toBitVec = outA m0 + BitVec.ofNat 64 288 := by
    show (s5.data.regs.getXReg .X0).toBitVec = _
    rw [hm5.regs .X0 _ rfl]
    sym_simp
    rw [Env.ofMachine_regs, h21']
  have hy1 : s5.data.regs.X1.toBitVec = fbA m0 + BitVec.ofNat 64 360 := hm5.regs .X1 _ rfl
  have hy2 : s5.data.regs.X2.toNat = 488 := by
    show (s5.data.regs.getXReg .X2).toBitVec.toNat = _
    rw [hm5.regs .X2 _ rfl]; rfl
  refine call_then hpc5 hmemcpy (copy_pre hpre hb5 (by decide) (by decide) (by decide) hy0 hy1 hy2)
    fun s6 hpc6 hpost6 ↦ ?_
  obtain ⟨-, hcp6, hch6, hsv6⟩ := hpost6
  rw [hy0, hy1, hy2] at hcp6
  rw [hy0, hy2] at hch6
  have hb6 := copy_body hpre hb5 (by decide) hch6 hsv6
  have hpt6 := BufEWAt.copy (N := 30) (d := s5.data.dmem) (src := fbA m0 + BitVec.ofNat 64 360)
    (hd5 ▸ hpt4) hcp6
  have hmu6 : NativeRustcVm.BufEWAt s6.data.dmem (outA m0 + BitVec.ofNat 64 24) 16
      (eqKernel (inst.extract 0 4)).toList :=
    NativeRustcVm.Layout.BufEWAt.of_same (by rw [hd5]; exact hmu4)
      (out_same hch6 (o := 24) (n := 264) (o' := 288) (n' := 488) (by decide) (by decide)
        (by decide) fun _ h ↦ h) (by decide)
  have hw6 := w_keep_out hpre (by rw [hd5]; exact hw4) hch6 fun _ h ↦ inRange_mono h (by decide)
  have hk5 := KeccakGkr.Match.regs_keep hm4 hm5 [.X19, .X20, .X21] (by decide)
  have hregs : ∀ r ∈ [XReg.X19, .X20, .X21], s6.data.regs.getXReg r = s3.data.regs.getXReg r := by
    intro r hr
    have h := hk5 r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact (hsv6.1 _ rfl).trans (h.trans (hsv4.1 _ rfl))
  have hout : s6.data.regs.X21.toBitVec = outA m0 := by
    show (s6.data.regs.getXReg .X21).toBitVec = _
    rw [hregs .X21 (by simp)]
    exact h21
  have hval : (⟨s6.data.regs.X19, s6.data.regs.X20⟩ : EW) = firstCommitted m0 + lastOf m0 segment := by
    show (⟨s6.data.regs.getXReg .X19, s6.data.regs.getXReg .X20⟩ : EW) = _
    rw [hregs .X19 (by simp), hregs .X20 (by simp)]
    show (⟨s3.data.regs.X19, s3.data.regs.X20⟩ : EW) = _
    rw [hv19, hv20, UInt64.xor_comm last.c0, UInt64.xor_comm last.c1]
    rfl
  exact .done _ ⟨hpc6, hb6, hmu6, hpt6, hw6, hout, hval⟩

omit [NativeRustcArm.Host] in
private theorem claim_weights {d : DataMem}
    (hw : ElemsAt d (firstWeights m0) ((keccakOutputWeights outputWeights).getD · 0) 1600) :
    NativeRustcVm.KeccakGkr.WeightsAt d (firstWeights m0)
      (keccakFirstClaim inst segment (keccakOutputWeights outputWeights, ⟨m0.regs.X5, m0.regs.X6⟩)
        (firstCommitted m0)) := by
  have hlen := NativeVm.Math.Keccak.keccakOutputWeights_size outputWeights
  -- Keep the word-window fold opaque while unfolding the claim representation.
  generalize keccakOutputWeights outputWeights = weights at hlen hw ⊢
  show weights.size = keccakBits ∧ NativeRustcVm.EWsAt d (firstWeights m0) weights.toList
  refine ⟨hlen, ElemsAt.ewsAt ?_⟩
  rw [Array.length_toList, hlen]
  intro i hi
  show NativeRustcVm.EWAt _ _ (weights.toList.getD i 0)
  rw [List.getD_eq_getElem?_getD, Array.getElem?_toList, ← Array.getD_eq_getD_getElem?]
  exact hw i hi

private theorem write_return (hp : Placed code k) (hpre : FirstClaimPre inst segment outputWeights m0)
    {s6 : MachineState} (hpc6 : s6.pc = Host.addrOf (k + b26Offset))
    (hI : Copied m0 inst segment outputWeights s6.data) :
    Eventually (step1 Host.exe)
      (fun s' ↦ s'.pc = retOf m0 ∧ FirstClaimPost inst segment outputWeights m0 s'.data) s6 := by
  have hS := hpre.1
  have hws := wsOff hpre
  have hb6 := hI.body
  obtain ⟨hfmap, hfnw, -⟩ := frame_ok hS (show 944 ≤ firstClaimStack by decide)
  have hok := out_ok hpre
  have hout := sub_ok hok (o := 0) (n := 24) (by decide)
  rw [NativeRustcVm.addr_add_zero] at hout
  have hwf6 : (Env.ofMachine s6.data [(outA m0, 24)]).WF := wf_one (Mapped.kept' hout.1 hb6.kept) hout.2
  have hm6 : Match (Env.ofMachine s6.data [(outA m0, 24)]) outS s6.data :=
    match_ofMachine ⟨rfl, nofun, trivial⟩ rfl
      ⟨by
        show (s6.data.regs.getXReg .X21).toBitVec = outA m0 + BitVec.ofInt 64 0
        rw [show (s6.data.regs.getXReg .X21).toBitVec = _ from hI.out,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero], trivial⟩ trivial trivial trivial
  refine exec_at (b26_in_code.trans hp.1 (by simp [b26])) e26 hwf6 hpc6 hm6 fun s7 hm7 hpc7 ↦ ?_
  have hch7 : SameOutside s6.data.dmem s7.data.dmem (InRange (outA m0) 24) :=
    fun p hp' ↦ hm7.sameOutside hwf6 p
      fun h ↦ hp' (Written.inRange (r := 0) (sz := 24) rfl hout.2 (by decide) h)
  have hwrite (p : BitVec 64) (h : InRange (outA m0) 24 p) : InRange (outA m0) (8 + claimBytes) p :=
    Nat.lt_of_lt_of_le h (by decide)
  have hb7 := hb6.write hS (by decide) slots_le' hws hm6 hm7 hwf6 rfl all_slots (by decide)
    fun p h ↦ ⟨⟨outA m0, 8 + claimBytes⟩, by simp,
      hwrite p (Written.inRange (r := 0) (sz := 24) rfl hout.2 (by decide) h)⟩
  have hpc7' : s7.pc = Host.addrOf (k + b28Offset) := by
    simp only [PcOk] at hpc7
    exact hpc7.trans (hp.label (j := b28Offset) label_19_at)
  have htag : NativeRustcVm.WordAt s7.data.dmem (outA m0) 1 := by
    have h := Sumcheck.Match.wordAt_write hm7 (r := 0) (o := 0) (v := .lit 1) rfl (by decide)
      (by decide +kernel)
    rwa [NativeRustcVm.addr_add_zero] at h
  have hval : NativeRustcVm.EWAt s7.data.dmem (outA m0 + BitVec.ofNat 64 8)
      (firstCommitted m0 + lastOf m0 segment) := by
    have h := KeccakGkr.Match.ewAt_write hm7 (r := 0) (o := 8) rfl (by decide) (v0 := .reg .X19)
      (v1 := .reg .X20) (by decide +kernel) (by decide +kernel)
    change NativeRustcVm.EWAt s7.data.dmem (outA m0 + BitVec.ofNat 64 8)
      (⟨s6.data.regs.X19, s6.data.regs.X20⟩ : EW) at h
    rwa [hI.value] at h
  have hmu7 := NativeRustcVm.Layout.BufEWAt.of_same hI.mu
    (out_same hch7 (o := 24) (n := 264) (o' := 0) (n' := 24) (by decide) (by decide) (by decide)
      fun _ h ↦ by rwa [NativeRustcVm.addr_add_zero]) (by decide)
  have hpt7 := NativeRustcVm.Layout.BufEWAt.of_same hI.pt
    (out_same hch7 (o := 288) (n := 488) (o' := 0) (n' := 24) (by decide) (by decide) (by decide)
      fun _ h ↦ by rwa [NativeRustcVm.addr_add_zero]) (by decide)
  have hw7 := w_keep_out hpre hI.weights hch7 hwrite
  have hwf7 := wf_one (Mapped.kept' hfmap hb7.kept) hfnw
  have hm7' : Match (Env.ofMachine s7.data [(fbA m0, 944)]) frameS s7.data :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hS (F := 944) (by decide) rfl, trivial⟩
      (by rw [hb7.sp]; simp [Sym.eval]) trivial trivial trivial trivial
  refine exec_at (b28_in_code.trans hp.1 (by simp [b28])) e28 hwf7 hpc7' hm7' fun s8 hm8 hpc8 ↦ .done _ ?_
  obtain ⟨hsaved, hx30, hdm⟩ := hb7.saved hm8 hwf7
    (List.mem_map.mpr ⟨(856, .X30), by simp [slots], rfl⟩) (by decide +kernel) rfl
  refine ⟨?_, hdm ▸ htag, ?_, ?_, fun p h ↦ by rw [hdm]; exact hb7.same p h, hsaved⟩
  · simp only [PcOk] at hpc8
    rw [hpc8]
    simp only [retOf, hx30]
  · rw [hdm]
    refine ⟨hval, ?_, ?_⟩
    · show NativeRustcVm.BufEWAt _ (outA m0 + BitVec.ofNat 64 8 + BitVec.ofNat 64 16) 16
        (eqKernel (inst.extract 0 4)).toList
      rw [NativeRustcVm.addr_add_add]; exact hmu7
    · show NativeRustcVm.BufEWAt _ (outA m0 + BitVec.ofNat 64 8 + BitVec.ofNat 64 280) 30
        (pointOf inst segment).toList
      rw [NativeRustcVm.addr_add_add]; exact hpt7
  · rw [hdm]
    exact claim_weights hw7

public section

/-- **`b23` to `b28`**: from the prepared buffers to the successful return. -/
theorem finish (hp : Placed code k) (hpre : FirstClaimPre inst segment outputWeights m0)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hmemcpy : Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + b23Offset))
    (hI : PDone m0 inst segment outputWeights s.data) :
    Eventually (step1 Host.exe)
      (fun s' ↦ s'.pc = retOf m0 ∧ FirstClaimPost inst segment outputWeights m0 s'.data) s :=
  (last_segment hp hpre hmul hpc hI).bind fun _ ⟨hpc', hI'⟩ ↦
    (copy_buffers hp hpre hmemcpy hpc' hI').bind fun _ ⟨hpc'', hI''⟩ ↦
      write_return hp hpre hpc'' hI''

end

end NativeRustcVmArm.KeccakGkr.FirstClaim
