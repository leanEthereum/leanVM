module

public import NativeRustcVmX64.KeccakGkr.FirstClaim.Tail

namespace NativeRustcVmX64.KeccakGkr.FirstClaim

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open LeanVM.Protocol.Verifier NativeRustcVmX64.Vm.FirstClaim
open NativeRustcVm (EWAt BufEWAt WordAt)
open NativeRustcVm.Transcript (off off_zero off_off toNat_off Mapped.keeps bytesAt_congr inRange_off_self Touch)

public section

variable [Host] {inst segment outputWeights : Array EW} {m0 : MachineData} {k : Nat}

private abbrev lastValue (m : MachineData) (segment : Array EW) : EW :=
  (eqKernel segment).getD (keccakSegments - 1) 0 * firstOutputValue m

omit [Host] in
private theorem segmentKernel (segment : Array EW) (h : segment.size = 1) :
    (eqKernel segment).getD (keccakSegments - 1) 0 = segment.getD 0 0 := by
  have hi : keccakSegments - 1 < 2 ^ segment.size := by rw [h]; native_decide
  apply NativeVm.Equiv.EW.toE_injective
  rw [NativeVm.Math.Keccak.eqKernel_getD segment hi, h, show keccakSegments - 1 = 1 by native_decide]
  simp

private theorem loadedEW (h : PreOk inst segment outputWeights m0) {d : MachineData}
    (hs : NativeRustcVm.SameOutside m0.dmem d.dmem (Out m0)) {b : BitVec 64}
    (hr : ewsRegion b 1 ∈ rsOf m0 inst.size) : EWAt d.dmem b (NativeRustcVm.ewOf m0.dmem b) := by
  have hR := Areas.ok h.areas (List.mem_append_right _ hr)
  have ho := Areas.apart_read h.areas (w := ⟨outA m0, 1152⟩) (by exact List.mem_cons_self) hr
  have hw := Areas.apart_read h.areas (w := ⟨wA m0, 38400⟩) (by exact List.mem_cons_of_mem _ List.mem_cons_self) hr
  have hs' := Areas.stack_read h.areas hr
  have hbase := sb_toNat h
  have hlen : (NativeRustcVm.ewBytes (NativeRustcVm.ewOf m0.dmem b)).length = 24 :=
    NativeRustcVm.length_ewBytes _
  have hrw : b.toNat + 24 ≤ 2 ^ 64 := hR.2
  have hr1 := (nums h).r1
  change ((stackBelow m0 firstClaimStack).toNat + (firstClaimStack + 8) ≤ b.toNat ∨
    b.toNat + 24 ≤ (stackBelow m0 firstClaimStack).toNat) at hs'
  rw [hbase, stack_eq] at hs'
  exact keep_in h hs (by rw [hlen]; exact hrw) (by rw [hlen]; exact ho.symm)
    (by rw [hlen]; exact hw.symm) (by rw [hlen]; omega) (NativeRustcVm.ewAt_of_mapped hR.1)

private theorem readArgOk (h : PreOk inst segment outputWeights m0) {st : MachineData}
    (hf : Frame m0 1328 slots 0 st) {b : BitVec 64} (hr : ewsRegion b 1 ∈ rsOf m0 inst.size) :
    EWArgOk st b ewMulStack := by
  have hR := Areas.ok h.areas (List.mem_append_right _ hr)
  have hs := Areas.stack_read h.areas hr
  have hp : rspOf st = fbA m0 := by rw [hf.sp, off_zero]
  have hS := sb_call h hp (s := ewMulStack) (by native_decide)
  have hl : ewMulStack ≤ 296 := by native_decide
  have := (nums h).r1
  refine ⟨Mapped.keeps hR.1 hf.kept, hR.2, ?_⟩
  change ((stackBelow m0 firstClaimStack).toNat + (firstClaimStack + 8) ≤ b.toNat ∨
    b.toNat + 24 ≤ (stackBelow m0 firstClaimStack).toNat) at hs
  rw [sb_toNat h, stack_eq] at hs
  show b.toNat + 24 ≤ (stackBelow st ewMulStack).toNat ∨ _
  rw [hS]
  omega

private structure VDone (m0 : MachineData) (inst segment outputWeights : Array EW) (st : MachineData) : Prop
    extends PDone m0 inst segment outputWeights st where
  product : EWAt st.dmem (off (fbA m0) 136) (lastValue m0 segment)
  rbx : reg st .rbx = (firstCommitted m0).c0.toBitVec
  r14 : reg st .r14 = (firstCommitted m0).c1.toBitVec
  r15 : reg st .r15 = (firstCommitted m0).c2.toBitVec

/-- Read the commitment through its stack-passed pointer, then compute the product through sret. -/
private theorem value (hp : Placed code k) (hpre : FirstClaimPre inst segment outputWeights m0)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b30Offset))
    (hI : PDone m0 inst segment outputWeights st.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b31Offset) ∧
      VDone m0 inst segment outputWeights s'.data) st := by
  have h := preOk hpre
  have hn := nums h
  have hF : 1328 ≤ firstClaimStack := by rw [stack_eq]; native_decide
  have hfmap := frame_mapped h.st hF
  have hco : ewsRegion (stackArg m0 0) 1 ∈ rsOf m0 inst.size := by simp
  have hseg : ewsRegion (reg m0 .rcx) 1 ∈ rsOf m0 inst.size := by
    simp [rsOf, show keccakSegmentBits = 1 by native_decide]
  have hov : ewsRegion (reg m0 .r9) 1 ∈ rsOf m0 inst.size := by simp
  let b := stackArg m0 0
  have hC := Areas.ok h.areas (List.mem_append_right _ hco)
  have hCs := (Areas.stack_read h.areas hco).symm
  have wf0 := wf_body h hI.body.frame.kept (ret := 0) (vars := fun _ ↦ 0)
  refine exec_at (infix_of ((infix_take b30 1).trans b30_in_code (by simp [b30])) (by simp [b30]) hp)
    t30a wf0 nofun hpc (match_callS hI.body.frame) fun sa ma hpa ↦ ?_
  obtain ⟨hma, hea, hra⟩ := after_eq t30a ▸ ok_b30a
  have hda : sa.data.dmem = st.data.dmem := ma.dmem_eq wf0 hea
  have hba := hI.body.of_mem (Frame.of_block hI.body.frame wf0 ma hma slots_le') hda
  have eA : reg sa.data .rax = b := (ma.regs _ _ hra).trans (load_arg h hI.body.same (i := 0) (by native_decide))
  -- The commitment can alias the caller's argument area, so its loads run in a separate environment.
  let env := frameEnv m0 sa.data 1328 [(b, 24)] (fun _ ↦ 0) 0
  have wfa : env.WF := by
    refine frame_wf ⟨Mapped.keeps hfmap hba.frame.kept, frame_noWrap h.st hF⟩ (fun x hx ↦ ?_)
      (List.pairwise_pair.mpr (Apart.symm' (apart_frame hCs h.st.1 hF)))
    rw [List.mem_singleton] at hx
    subst hx
    exact ⟨Mapped.keeps hC.1 hba.frame.kept, hC.2⟩
  have mma : Match env commitS sa.data := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hba.frame.rsp_eval, ?_, trivial⟩ trivial trivial trivial
    show reg sa.data .rax = b + 0#64
    rw [eA, BitVec.add_zero]
  have hmidAt : ((b30.drop 1).take 3).IsInfixAt code (b30Offset + 1) :=
    ((infix_take (b30.drop 1) 3).trans (infix_drop b30 1) (by simp [b30])).trans b30_in_code (by simp [b30])
  refine exec_at (infix_of hmidAt (by simp [b30]) hp) t30b wfa nofun
    (hpa.trans (by rw [Nat.add_assoc]; rfl)) mma fun sb mb hpb ↦ ?_
  obtain ⟨hmb, heb, hbx, h14, h15⟩ := after_eq t30b ▸ ok_b30b
  have hdb : sb.data.dmem = sa.data.dmem := mb.dmem_eq wfa heb
  have hbb := hba.of_mem (Frame.of_block hba.frame wfa mb hmb slots_le') hdb
  have hc : EWAt sa.data.dmem b (firstCommitted m0) := loadedEW h hba.same hco
  obtain ⟨hc0, hc1, hc2⟩ := NativeRustcVm.Transcript.ewAt_iff.mp hc
  have hc0' : WordAt sa.data.dmem (b + BitVec.ofNat 64 0) (firstCommitted m0).c0 := by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact hc0
  have eBx : reg sb.data .rbx = (firstCommitted m0).c0.toBitVec := (mb.regs _ _ hbx).trans
    (load_of_wordAt (env := env) (r := 1) (o := 0) hc0')
  have e14 : reg sb.data .r14 = (firstCommitted m0).c1.toBitVec :=
    (mb.regs _ _ h14).trans (load_of_wordAt (env := env) (r := 1) (o := 8) hc1)
  have e15 : reg sb.data .r15 = (firstCommitted m0).c2.toBitVec :=
    (mb.regs _ _ h15).trans (load_of_wordAt (env := env) (r := 1) (o := 16) hc2)
  obtain ⟨hm30, hw30, hdi, hsi, hdx, hat⟩ := after_eq t30c ▸ ok_b30c
  have wfb := wf_body h hbb.frame.kept (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + (b30Offset + 4) + (b30.drop 4).length)).toBitVec)
  refine setupCall h hbb (W := (· < 8)) (fun _ hj ↦ by omega)
    (infix_of ((infix_drop b30 4).trans b30_in_code (by simp [b30])) (by simp [b30]) hp) t30c hm30 ?_
    (hpb.trans (by rw [Nat.add_assoc]; rfl)) wfb (match_callS hbb.frame)
    fun st1 hf1 hm1 hs1 hso1 hp1 ↦ ?_
  · intro w hw; obtain ⟨h0, _, hh⟩ := within_spec hw30 w hw
    exact ⟨h0, by omega, fun j _ hj ↦ by omega⟩
  have hargs : ArgLocals m0 sb.data.dmem := hdb ▸ hda ▸ hI.args
  have edi : reg st1.data .rdi = off (fbA m0) 136 := (hm1.regs _ _ hdi).trans (eval_ptr0 136)
  have esi : reg st1.data .rsi = reg m0 .rcx := (hm1.regs _ _ hsi).trans (load_frame hargs.seg)
  have edx : reg st1.data .rdx = reg m0 .r9 := (hm1.regs _ _ hdx).trans (load_frame hargs.ov)
  have hsp : rspOf st1.data = fbA m0 := by rw [hf1.sp, off_zero]
  have hk : ewMulStack ≤ 296 := by native_decide
  have hsW := sb_call h hsp hk
  have h136 := fb_off h (j := 136) (by native_decide)
  have := hn.r1
  have := hn.r2
  have hpre1 : EWMulPre st1.data := by
    unfold EWMulPre
    rw [edi, esi, edx]
    refine ⟨stackOk_callee h.st hf1.kept hsp (by rw [stack_eq]; native_decide),
      ⟨Mapped.keeps (mapped_off hfmap (by native_decide)) hf1.kept, ?_, ?_⟩,
      readArgOk h hf1 hseg, readArgOk h hf1 hov⟩
    · show _ ≤ _; rw [h136]; omega
    · show _ ∨ _; rw [h136, hsW]; omega
  refine call_then (env := frameEnv m0 st1.data 1328 [] (fun _ ↦ 0) 0)
    hp1 hmul hpre1 fun st2 hp2 hrsp2 ⟨hvalue, hch, hsv⟩ ↦ ?_
  have hsegSz : segment.size = 1 := h.segSz
  have hs : EWAt st1.data.dmem (reg m0 .rcx) (segment.getD 0 0) := by
    have he := NativeRustcVm.ewsAt_getElem (seg_keep h hso1) (i := 0) (by rw [Array.length_toList, hsegSz]; native_decide)
    simpa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hsegSz]; decide : 0 < segment.size)] using he
  have hOut : EWAt st1.data.dmem (reg m0 .r9) (firstOutputValue m0) := loadedEW h hso1 hov
  rw [edi, esi, edx, NativeRustcVm.ewOf_of_ewAt hs, NativeRustcVm.ewOf_of_ewAt hOut,
    ← segmentKernel segment h.segSz] at hvalue
  rw [edi] at hch
  obtain ⟨hb2, hch2⟩ := call_body h hf1 hso1 hsv hrsp2 hk hch (frame_D h (o := 136) (n := 24) (by native_decide))
  have ha2 := hargs.keep fun hlo hhi hw ↦ keep_fcall h hch2 (by rw [NativeRustcVm.length_wordBytes]; omega)
    (by native_decide) (.inl (by rw [NativeRustcVm.length_wordBytes]; omega))
    (keep_W h hs1 (by rw [NativeRustcVm.length_wordBytes]; omega) (by omega) hw)
  have hw0 : ElemsAt sb.data.dmem (wA m0) ((keccakOutputWeights outputWeights).getD · 0) 1600 := hdb ▸ hda ▸ hI.w
  have hw1 := w_keep h hs1 (stk_w h fun _ hq ↦ touch_stk h (fun _ hj ↦ by omega) hq) hw0
  have hw2 := w_keep h hch2 (stk_w h fun _ hq ↦ hq.elim (fd_stk h (by native_decide)) (low_stk h)) hw1
  have hbuf {o n : Nat} {xs : List EW} (hlo : 160 ≤ o) (hhi : o + 8 + 24 * n ≤ 1336)
      (hw : BufEWAt st.data.dmem (off (fbA m0) o) n xs) : BufEWAt st2.data.dmem (off (fbA m0) o) n xs :=
    BufEWAt.keep_parts hw fun hlo' hhi' hb ↦ keep_fcall h hch2 (by omega) (by native_decide) (.inr (by omega))
      (keep_W h hs1 (by omega) (by omega) (hdb ▸ hda ▸ hb))
  have hnext : (b30Offset + 4) + (b30.drop 4).length = b31Offset := by native_decide
  exact .done _ ⟨hp2.trans (by rw [Nat.add_assoc, hnext]),
    ⟨⟨⟨hb2, hw2, ha2⟩, hbuf (by native_decide) (by native_decide) hI.mu, hbuf (by native_decide) (by native_decide) hI.pt⟩, hvalue,
      (hsv.1 .rbx rfl).trans ((atoms_eq (r := .rbx) hm1 hat (by simp)).trans eBx),
      (hsv.1 .r14 rfl).trans ((atoms_eq (r := .r14) hm1 hat (by simp)).trans e14),
      (hsv.1 .r15 rfl).trans ((atoms_eq (r := .r15) hm1 hat (by simp)).trans e15)⟩⟩

private theorem outWeightsApart (h : PreOk inst segment outputWeights m0) {o n : Nat} (hon : o + n ≤ 1152)
    {q : BitVec 64} (hq : NativeRustcVm.InRange (off (outA m0) o) n q) :
    ¬NativeRustcVm.InRange (wA m0) 38400 q := by
  intro hw
  have hn := nums h
  have := hn.o; have := hn.ow
  have h0 := inR hn.w hw
  have ho : o < 1152 := by
    by_contra e
    have : n = 0 := by omega
    subst n
    unfold NativeRustcVm.InRange at hq; omega
  have e := toNat_off (b := outA m0) (j := o) (by omega)
  have h1 := inR (by rw [e]; omega) hq
  rw [e] at h1
  omega

private theorem copyBuffer (h : PreOk inst segment outputWeights m0) {st : MachineState}
    (hf : Frame m0 1328 slots 0 st.data) (hs : NativeRustcVm.SameOutside m0.dmem st.data.dmem (Out m0))
    {src dst cap : Nat} {xs : List EW} (hsBound : src + (8 + 24 * cap) ≤ 1280)
    (hdBound : dst + (8 + 24 * cap) ≤ 1152)
    (hsrc : BufEWAt st.data.dmem (off (fbA m0) src) cap xs)
    (hdi : reg st.data .rdi = off (outA m0) dst) (hsi : reg st.data .rsi = off (fbA m0) src)
    (hdx : (reg st.data .rdx).toNat = 8 + 24 * cap)
    (hcpy : Spec (Labels.label NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    {next : Int64} (hpc : st.pc = Labels.label NativeRustcVmX64.Vm.Memcpy.entryLabel ∧ retOf st.data = next)
    {R : MachineState → Prop}
    (cont : ∀ st' : MachineState, st'.pc = next → Body m0 st'.data →
      BufEWAt st'.data.dmem (off (outA m0) dst) cap xs →
      NativeRustcVm.SameOutside st.data.dmem st'.data.dmem (NativeRustcVm.InRange (off (outA m0) dst) (8 + 24 * cap)) →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hsp : rspOf st.data = fbA m0 := by rw [hf.sp, off_zero]
  have hn := nums h
  have := hn.r1; have := hn.r2; have := hn.o; have := hn.os
  have hfmap := frame_mapped h.st (F := 1328) (by rw [stack_eq]; native_decide)
  have hom : NativeRustcVm.Mapped m0.dmem (outA m0) 1152 :=
    (Areas.ok h.areas (List.mem_append_left _ List.mem_cons_self)).1
  have ed := toNat_off (b := outA m0) (j := dst) (by omega)
  have es := fb_off h (j := src) (by omega)
  have ef := fbA_toNat h
  have hpre : MemcpyPre st.data := by
    unfold MemcpyPre
    rw [hdi, hsi, hdx, hsp]
    refine ⟨stackOk_callee h.st hf.kept hsp (by rw [stack_eq]; native_decide),
      Mapped.keeps (mapped_off hom hdBound) hf.kept,
      Mapped.keeps (mapped_off hfmap (by omega)) hf.kept, ?_, ?_, ?_, ?_⟩
    · show _ ≤ _; rw [ed]; omega
    · show _ ≤ _; rw [es]; omega
    · show _ ∨ _; rw [ed, es]; omega
    · show _ ∨ _; rw [ed, ef]; omega
  refine call_then (env := frameEnv m0 st.data 1328 [] (fun _ ↦ 0) 0)
    hpc hcpy hpre fun st' hp hrsp ⟨_, hcopy, hchange, hsv⟩ ↦ ?_
  rw [hdi, hsi, hdx] at hcopy
  rw [hdi, hdx] at hchange
  obtain ⟨hb, _⟩ := call_body h hf hs hsv hrsp (s := 0) (by native_decide)
    (NativeRustcVm.SameOutside.mono hchange fun _ hq ↦ .inl hq) (out_D h (by omega) hdBound)
  exact cont st' hp hb (BufEWAt.copy hsrc hcopy) hchange hsv.1

omit [Host] in
private theorem weights_at {d : DataMem} {p : BitVec 64} {xs : Array EW}
    (inst segment : Array EW) (value committed : EW)
    (hsize : xs.size = 1600) (hw : ElemsAt d p (xs.getD · 0) 1600) :
    NativeRustcVm.KeccakGkr.WeightsAt d p (keccakFirstClaim inst segment (xs, value) committed) := by
  unfold NativeRustcVm.KeccakGkr.WeightsAt
  rw [NativeVm.Math.Keccak.kfc_weights]
  refine ⟨hsize, ElemsAt.ewsAt ?_⟩
  intro i hi
  rw [Array.length_toList, hsize] at hi
  simpa only [List.getD_eq_getElem?_getD, Array.getElem?_toList, Array.getD_eq_getD_getElem?] using hw i hi

private theorem return_claim (hp : Placed code k) (h : PreOk inst segment outputWeights m0)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b35Offset)) (hb : Body m0 st.data)
    (htag : WordAt st.data.dmem (outA m0) 1)
    (hval : EWAt st.data.dmem (off (outA m0) 8) (firstCommitted m0 + lastValue m0 segment))
    (hmu : BufEWAt st.data.dmem (off (outA m0) 32) 16 (muOf inst))
    (hpt : BufEWAt st.data.dmem (off (outA m0) 424) 30 (pointOf inst segment).toList)
    (hw : ElemsAt st.data.dmem (wA m0) ((keccakOutputWeights outputWeights).getD · 0) 1600) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = retOf m0 ∧ rspOf s'.data = rspOf m0 + 8#64 ∧
      FirstClaimPost inst segment outputWeights m0 s'.data) st := by
  have wf := wf_body h hb.frame.kept (d := st.data) (vars := fun _ ↦ 0) (ret := 0)
  refine exec_at (infix_of b35_in_code (by simp [b35]) hp) t35 wf nofun hpc (match_callS hb.frame)
    fun st' hm hpc' ↦ .done _ ?_
  obtain ⟨hepi, hmem⟩ := after_eq t35 ▸ ok_b35
  obtain ⟨hsv, hrsp⟩ := Frame.epilogue hb.frame wf hm hepi
  have hd : st'.data.dmem = st.data.dmem := hm.dmem_eq wf hmem
  simp only [PcOk] at hpc'
  let c := keccakFirstClaim inst segment (keccakOutputWeights outputWeights, firstOutputValue m0) (firstCommitted m0)
  have hclaim : NativeRustcVm.KeccakGkr.ClaimAt st'.data.dmem (off (outA m0) 8) c := by
    rw [hd]
    refine ⟨hval, ?_, ?_⟩
    · change BufEWAt _ (off (off (outA m0) 8) 24) 16 (muOf inst)
      rw [off_off]; exact hmu
    · change BufEWAt _ (off (off (outA m0) 8) 416) 30 (pointOf inst segment).toList
      rw [off_off]; exact hpt
  have hwrites : Writes m0 st'.data firstClaimStack (wsOf m0) := by
    intro q hq
    rw [hd]
    refine hb.same q fun hO ↦ hq ?_
    rcases hO with h1 | h1 | h1
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h1⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), h1⟩
    · exact ⟨_, List.mem_cons_self, h1⟩
  have hweights : NativeRustcVm.KeccakGkr.WeightsAt st'.data.dmem (wA m0) c := by
    rw [hd]
    exact weights_at (xs := keccakOutputWeights outputWeights) inst segment
      (firstOutputValue m0) (firstCommitted m0) (NativeVm.Math.Keccak.keccakOutputWeights_size outputWeights) hw
  exact ⟨hpc'.trans (hb.frame.load_ret h.st (by rw [stack_eq]; native_decide)), hrsp, hd ▸ htag, hclaim, hweights, hwrites, hsv⟩

private theorem finish (hp : Placed code k) (hpre : FirstClaimPre inst segment outputWeights m0)
    (hcpy : Spec (Labels.label NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b31Offset)) (hI : VDone m0 inst segment outputWeights st.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = retOf m0 ∧ rspOf s'.data = rspOf m0 + 8#64 ∧
      FirstClaimPost inst segment outputWeights m0 s'.data) st := by
  have h := preOk hpre
  have hn := nums h
  have := hn.r1; have := hn.r2; have := hn.o; have := hn.os
  obtain ⟨hm31, hw31, hdi, hsi, hdx, hbx, h14, h15, h13, h12⟩ := after_eq t31 ▸ ok_b31
  obtain ⟨wf, mm⟩ := gotEnv h hI.body (l := "memcpy") (by simp)
    (ret := (Host.addrOf (k + b31Offset + b31.length)).toBitVec)
  refine setupCall h hI.body (W := (· < 8)) (fun _ hj ↦ by omega)
    (infix_of b31_in_code (by simp [b31]) hp) t31 hm31 ?_ hpc wf mm fun st1 hf1 hm1 hs1 hso1 hp1 ↦ ?_
  · intro w hw; obtain ⟨h0, _, hh⟩ := within_spec hw31 w hw
    exact ⟨h0, by omega, fun j _ hj ↦ by omega⟩
  have e13 : reg st1.data .r13 = outA m0 := (hm1.regs _ _ h13).trans (load_of_wordAt hI.args.out)
  have edi : reg st1.data .rdi = off (outA m0) 32 := by
    rw [show reg st1.data .rdi = _ from hm1.regs _ _ hdi]
    show BinOp.apply .add .W64 (Env.load _ 0 16 8) 32#64 = _
    rw [load_of_wordAt hI.args.out, UInt64.ofBitVec_toBitVec]; rfl
  have ⟨hv0, hv1, hv2⟩ := NativeRustcVm.Transcript.ewAt_iff.mp hI.product
  rw [off_off] at hv1 hv2
  let v := firstCommitted m0 + lastValue m0 segment
  have ebx : UInt64.ofBitVec (reg st1.data .rbx) = v.c0 := by
    rw [show reg st1.data .rbx = _ from hm1.regs _ _ hbx]
    show UInt64.ofBitVec (BinOp.apply .xor .W64 (reg st.data .rbx) (Env.load _ 0 136 8)) = _
    rw [load_of_wordAt hv0, hI.rbx]; rfl
  have e14 : UInt64.ofBitVec (reg st1.data .r14) = v.c1 := by
    rw [show reg st1.data .r14 = _ from hm1.regs _ _ h14]
    show UInt64.ofBitVec (BinOp.apply .xor .W64 (reg st.data .r14) (Env.load _ 0 144 8)) = _
    rw [load_of_wordAt hv1, hI.r14]; rfl
  have e15 : UInt64.ofBitVec (reg st1.data .r15) = v.c2 := by
    rw [show reg st1.data .r15 = _ from hm1.regs _ _ h15]
    show UInt64.ofBitVec (BinOp.apply .xor .W64 (reg st.data .r15) (Env.load _ 0 152 8)) = _
    rw [load_of_wordAt hv2, hI.r15]; rfl
  have hmu1 := BufEWAt.keep_parts hI.mu fun hlo hhi hw ↦ keep_W h hs1 (by omega) (by omega) hw
  refine copyBuffer h hf1 hso1 (by native_decide) (by native_decide) hmu1 edi ((hm1.regs _ _ hsi).trans (eval_ptr0 160))
    (congrArg BitVec.toNat (hm1.regs _ _ hdx)) hcpy hp1 fun st2 hp2 hb2 hmu2 hc2 hcs2 ↦ ?_
  have hpt2 := BufEWAt.keep_parts hI.pt fun hlo hhi hw ↦ keep_offout h (o' := 32) (n' := 392) (by native_decide) (by native_decide) hc2
    (by rw [fb_off h (by omega)]; omega) (by rw [fb_off h (by omega)]; omega)
    (keep_W h hs1 (by omega) (by omega) hw)
  have h13' := (hcs2 .r13 rfl).trans e13
  have wf2 := wf_body h hb2.frame.kept (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + b32Offset + b32.length)).toBitVec)
  have mm2 : Match (frameEnv m0 st2.data 1328 [(argA m0, 16)] (fun _ ↦ 0)
      (Host.addrOf (k + b32Offset + b32.length)).toBitVec) copyRetS st2.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨hb2.frame.rsp_eval, (hcs2 .r12 rfl).trans (hm1.regs _ _ h12), trivial⟩
      trivial trivial ⟨arg_alias 0, arg_alias 1, trivial⟩
  obtain ⟨hm32, hw32, hdi32, hsi32, hdx32, hat32⟩ := after_eq t32 ▸ ok_b32
  refine setupCall h hb2 (W := (· < 8)) (fun _ hj ↦ by omega)
    (infix_of b32_in_code (by simp [b32]) hp) t32 hm32 ?_
    (hp2.trans (by rw [Nat.add_assoc, b31_next])) wf2 mm2 fun st3 hf3 hm3 hs3 hso3 hp3 ↦ ?_
  · intro w hw; obtain ⟨h0, _, hh⟩ := within_spec hw32 w hw
    exact ⟨h0, by omega, fun j _ hj ↦ by omega⟩
  have edi3 : reg st3.data .rdi = off (outA m0) 424 := by
    rw [show reg st3.data .rdi = _ from hm3.regs _ _ hdi32]
    show BinOp.apply .add .W64 (reg st2.data .r13) 424#64 = _
    rw [h13']; rfl
  have hpt3 := BufEWAt.keep_parts hpt2 fun hlo hhi hw ↦ keep_W h hs3 (by omega) (by omega) hw
  refine copyBuffer h hf3 hso3 (by native_decide) (by native_decide) hpt3 edi3 ((hm3.regs _ _ hsi32).trans (eval_ptr0 552))
    (congrArg BitVec.toNat (hm3.regs _ _ hdx32)) hcpy hp3 fun st4 hp4 hb4 hpt4 hc4 hcs4 ↦ ?_
  have hmout : NativeRustcVm.Mapped m0.dmem (outA m0) 1152 :=
    (Areas.ok h.areas (List.mem_append_left _ List.mem_cons_self)).1
  have hF : 1328 ≤ firstClaimStack := by rw [stack_eq]; native_decide
  have wf4 : (frameEnv m0 st4.data 1328 [(outA m0, 1152)] (fun _ ↦ 0) 0).WF := by
    refine frame_wf ⟨Mapped.keeps (frame_mapped h.st hF) hb4.frame.kept, frame_noWrap h.st hF⟩
      (fun x hx ↦ ?_) (List.pairwise_pair.mpr ?_)
    · rw [List.mem_singleton] at hx; subst hx
      exact ⟨Mapped.keeps hmout hb4.frame.kept, hn.o⟩
    · show (fbA m0).toNat + 1336 ≤ (outA m0).toNat ∨ (outA m0).toNat + 1152 ≤ (fbA m0).toNat
      rw [fbA_toNat h]; omega
  have e13' : reg st4.data .r13 = outA m0 := (hcs4 .r13 rfl).trans
    ((atoms_eq (r := .r13) hm3 hat32 (by simp)).trans h13')
  have mm4 : Match (frameEnv m0 st4.data 1328 [(outA m0, 1152)] (fun _ ↦ 0) 0) outS st4.data := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hb4.frame.rsp_eval, ?_, trivial⟩ trivial trivial trivial
    show reg st4.data .r13 = outA m0 + 0#64
    rw [e13', BitVec.add_zero]
  refine exec_at (infix_of b33_in_code (by simp [b33]) hp) t33 wf4 nofun
    (hp4.trans (by rw [Nat.add_assoc, b32_next])) mm4 fun st5 hm5 hp5 ↦ ?_
  obtain ⟨hm33, hw33, ht, hv0, hv1, hv2⟩ := after_eq t33 ▸ ok_b33
  have hf5 := Frame.of_block hb4.frame wf4 hm5 hm33 slots_le'
  have hs5 := sameOutside_touch wf4 hm5 (r := 1) rfl (by native_decide) (withinR_spec hw33)
  have hR5 : ∀ q, Touch (outA m0) 1152 (fun j ↦ 0 ≤ j ∧ j < 32) q →
      NativeRustcVm.InRange (outA m0) 32 q := by
    intro q hq
    obtain ⟨j, _, hj, rfl⟩ := hq
    exact inRange_off_self hj.2 (by omega)
  have hb5 : Body m0 st5.data := ⟨hf5, (hb4.same.trans hs5).mono fun q hq ↦
    hq.elim id fun ht ↦ .inl (inRange_mono (hR5 q ht) (by native_decide))⟩
  have ht5 : WordAt st5.data.dmem (outA m0) 1 := by
    have ht' := wordAt_write hm5 (r := 1) (o := 0) (v := .lit 1) rfl (by native_decide) ht
    change WordAt st5.data.dmem (off (outA m0) 0) 1 at ht'
    rwa [off_zero] at ht'
  have v0 := wordAt_write hm5 (r := 1) (o := 8) (v := .reg .rbx) rfl (by native_decide) hv0
  have v1 := wordAt_write hm5 (r := 1) (o := 16) (v := .reg .r14) rfl (by native_decide) hv1
  have v2 := wordAt_write hm5 (r := 1) (o := 24) (v := .reg .r15) rfl (by native_decide) hv2
  have hv5 : EWAt st5.data.dmem (off (outA m0) 8) v := by
    rw [NativeRustcVm.Transcript.ewAt_iff, off_off, off_off]
    refine ⟨?_, ?_, ?_⟩
    · change WordAt _ _ (UInt64.ofBitVec (reg st4.data .rbx)) at v0
      rw [hcs4 .rbx rfl] at v0
      have er : reg st3.data .rbx = reg st2.data .rbx := atoms_eq (r := .rbx) hm3 hat32 (by simp)
      rwa [er, hcs2 .rbx rfl, ebx] at v0
    · change WordAt _ _ (UInt64.ofBitVec (reg st4.data .r14)) at v1
      rw [hcs4 .r14 rfl] at v1
      have er : reg st3.data .r14 = reg st2.data .r14 := atoms_eq (r := .r14) hm3 hat32 (by simp)
      rwa [er, hcs2 .r14 rfl, e14] at v1
    · change WordAt _ _ (UInt64.ofBitVec (reg st4.data .r15)) at v2
      rw [hcs4 .r15 rfl] at v2
      have er : reg st3.data .r15 = reg st2.data .r15 := atoms_eq (r := .r15) hm3 hat32 (by simp)
      rwa [er, hcs2 .r15 rfl, e15] at v2
  have hmu5 := BufEWAt.keep_parts hmu2 fun hlo hhi hw ↦
    keep_outout h (o' := 0) (n' := 32) (by omega) (by native_decide) (by native_decide) (.inr (by omega))
      (fun q hq ↦ hs5 q (fun ht ↦ hq (by rw [off_zero]; exact hR5 q ht)))
      (keep_outout h (o' := 424) (n' := 728) (by omega) (by native_decide) (by native_decide) (.inl (by omega)) hc4
        (bytesAt_congr hw fun i hi ↦ hs3 _ fun ht ↦ out_not_stk h
          (by rw [NativeRustcVm.Transcript.off_add]; exact inRange_off_self (by omega) (by omega))
          (touch_stk h (fun _ hj ↦ by omega) ht)))
  have hpt5 := BufEWAt.keep_parts hpt4 fun hlo hhi hw ↦
    keep_outout h (o' := 0) (n' := 32) (by omega) (by native_decide) (by native_decide) (.inr (by omega))
      (fun q hq ↦ hs5 q (fun ht ↦ hq (by rw [off_zero]; exact hR5 q ht))) hw
  have w1 := w_keep h hs1 (stk_w h fun _ hq ↦ touch_stk h (fun _ hj ↦ by omega) hq) hI.w
  have w2 := w_keep h hc2 (fun q hq ↦ outWeightsApart h (by native_decide) hq) w1
  have w3 := w_keep h hs3 (stk_w h fun _ hq ↦ touch_stk h (fun _ hj ↦ by omega) hq) w2
  have w4 := w_keep h hc4 (fun q hq ↦ outWeightsApart h (by native_decide) hq) w3
  have w5 := w_keep h hs5 (fun q hq ↦ outWeightsApart h (o := 0) (n := 32)
    (by native_decide) (by rw [off_zero]; exact hR5 q hq)) w4
  exact return_claim hp h (hp5.trans (hp.label label_9_at)) hb5 ht5 hv5 hmu5 hpt5 w5

/-- Complete the claim after the output bit weights have been tabulated. -/
theorem finish_chain (hp : Placed code k) (hpre : FirstClaimPre inst segment outputWeights m0)
    (heq : Spec (Labels.label NativeRustcVmX64.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hext : Spec (Labels.label NativeRustcVmX64.Vm.BufEW30Extend.entryLabel) (BufEWExtendPre 30) (BufEWExtendPost 30))
    (hcpy : Spec (Labels.label NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hset : Spec (Labels.label NativeRustcVmX64.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b21Offset)) (hI : WDone m0 outputWeights st.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = retOf m0 ∧ rspOf s'.data = rspOf m0 + 8#64 ∧
      FirstClaimPost inst segment outputWeights m0 s'.data) st := by
  refine (mu hp hpre heq hset hpc hI).bind fun s1 ⟨hp1, h1⟩ ↦ ?_
  refine (tail hp hpre hext hset hp1 h1).bind fun s2 ⟨hp2, h2⟩ ↦ ?_
  refine (value hp hpre hmul hp2 h2).bind fun s3 ⟨hp3, h3⟩ ↦ ?_
  exact finish hp hpre hcpy hp3 h3

end

end NativeRustcVmX64.KeccakGkr.FirstClaim
