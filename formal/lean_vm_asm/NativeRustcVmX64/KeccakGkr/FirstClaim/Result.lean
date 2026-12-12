module

public import NativeRustcVmX64.KeccakGkr.FirstClaim.Tail
public import NativeRustcVmX64.Code.Vm.Memcpy.Names
public import Elf.X64.Got

namespace NativeRustcVmX64.KeccakGkr.FirstClaim

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open LeanVM.Protocol.Verifier
open NativeRustcVmX64.Vm.FirstClaim
open NativeRustcVm (Region)
open NativeRustcVm.Transcript (off off_zero off_off toNat_off inRange_iff' Mapped.keeps
  bytesAt_congr inRange_off_self Touch)

public section

theorem xor_val (a : BitVec 64) (l : UInt64) :
    UInt64.ofBitVec (BinOp.apply .xor .W64 l.toBitVec a) = UInt64.ofBitVec a ^^^ l := by
  apply UInt64.toBitVec_inj.mp
  simp only [BinOp.apply, low_W64, ext_W64, UInt64.toBitVec_xor]
  exact BitVec.xor_comm _ _

variable [Host] {inst segment outputWeights : Array EW} {m0 : MachineData} {k : Nat}

private abbrev lastValue (m : MachineData) (segment : Array EW) : EW :=
  (eqKernel segment).getD (keccakSegments - 1) 0 * firstOutputValue m

omit [Host] in
private theorem segmentKernel (segment : Array EW) (h : segment.size = 1) :
    (eqKernel segment).getD (keccakSegments - 1) 0 = segment.getD 0 0 := by
  have hi : keccakSegments - 1 < 2 ^ segment.size := by rw [h]; decide
  apply NativeVm.Equiv.EW.toE_injective
  rw [NativeVm.Math.Keccak.eqKernel_getD segment hi, h, show keccakSegments - 1 = 1 by decide]
  simp

/-- The segment coordinate times the batched output value, ready to add to the commitment. -/
private structure VDone (m0 : MachineData) (inst segment outputWeights : Array EW) (st : MachineData) : Prop
    extends PDone m0 inst segment outputWeights st where
  rax : reg st .rax = (lastValue m0 segment).c0.toBitVec
  rdx : reg st .rdx = (lastValue m0 segment).c1.toBitVec

private theorem value (hp : Placed code k) (hpre : FirstClaimPre inst segment outputWeights m0)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b24Offset))
    (hI : PDone m0 inst segment outputWeights st.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b25Offset) ∧
      VDone m0 inst segment outputWeights s'.data) st := by
  have h := preOk hpre
  have hn := nums h
  have := hn.r1; have := hn.r2; have := hn.g; have := hn.sg
  have hfb := fbA_toNat h
  have ha := argA_toNat h
  have hgm : NativeRustcVm.Mapped m0.dmem (reg m0 .rcx) 16 :=
    rd_mapped h (r := ewsRegion (reg m0 .rcx) 1) (List.mem_cons_of_mem _ List.mem_cons_self)
  -- The segment and the stack arguments can alias, so read them in separate blocks.
  let env := frameEnv m0 st.data 896 [(reg m0 .rcx, 16)] (fun _ ↦ 0) 0
  have hwf : env.WF := by
    refine frame_wf ⟨Mapped.keeps (frame_mapped h.st (by rw [stack_eq]; decide)) hI.body.frame.kept,
      frame_noWrap h.st (by rw [stack_eq]; decide)⟩ ?_ (List.pairwise_pair.mpr ?_)
    · intro a ha
      rw [List.mem_singleton] at ha
      subst ha
      exact ⟨Mapped.keeps hgm hI.body.frame.kept, hn.g⟩
    · show (fbA m0).toNat + (896 + 8) ≤ (reg m0 .rcx).toNat ∨
        (reg m0 .rcx).toNat + 16 ≤ (fbA m0).toNat
      omega
  have lp : env.load 0 32 8 = reg m0 .rcx := load_of_wordAt hI.args.seg
  have hm : Match env valueS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hI.body.frame.rsp_eval, trivial⟩ trivial trivial
      ⟨by
        show env.load 0 32 8 = reg m0 .rcx + 0#64
        rw [lp, BitVec.add_zero], trivial⟩
  refine exec_at (infix_of ((infix_take b24 3).trans b24_in_code (by simp [b24])) (by simp [b24]) hp)
    exit_b24a hwf nofun hpc hm fun sa hma hpca ↦ ?_
  obtain ⟨hmida, hmema, hrdi, hrsi⟩ := ok_b24a
  have hda : sa.data.dmem = st.data.dmem := hma.dmem_eq hwf hmema
  have hba := hI.body.of_mem (Frame.of_block hI.body.frame hwf hma hmida slots_le') hda
  let ret := (Host.addrOf (k + b24Offset + b24.length)).toBitVec
  have hwfa := wf_body h hba.frame.kept (d := sa.data) (vars := fun _ ↦ 0) (ret := ret)
  have hret : ∀ l, Exit.call l = Exit.call NativeRustcVmX64.Vm.EWMul.entryLabel →
      (frameEnv m0 sa.data 896 [(argA m0, 32)] (fun _ ↦ 0) ret).ret =
        (Host.addrOf (k + (b24Offset + 3) + (b24.drop 3).length)).toBitVec := by
    intro _ _
    congr 2
  refine exec_at (infix_of ((infix_drop b24 3).trans b24_in_code (by simp [b24])) (by simp [b24]) hp)
    exit_b24b hwfa (fun _ _ ↦ hret _ rfl) (by simpa [PcOk, b24, Nat.add_assoc] using hpca)
    (match_callS hba.frame) fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hmid1, hwi1, hrdx, hrcx, hat1⟩ := ok_b24b
  have hf1 := Frame.of_block hba.frame hwfa hm1 hmid1 slots_le'
  have hs1 := sameOutside_touch hwfa hm1 (r := 0) rfl (by decide) (within_spec hwi1)
  have hsp1 : rspOf st1.data = fbA m0 := by rw [hf1.sp, off_zero]
  have hso1 : NativeRustcVm.SameOutside m0.dmem st1.data.dmem (Out m0) := fun q hq ↦
    (hs1 q fun ht ↦ hq (touch_out h (fun _ hj ↦ by omega) ht)).trans (hba.same q hq)
  have hseg : segment.size = 1 := h.segSz
  have hs : NativeRustcVm.EWAt st.data.dmem (reg m0 .rcx) (segment.getD 0 0) := by
    have he := NativeRustcVm.ewsAt_getElem (seg_keep h hI.body.same)
      (i := 0) (by rw [Array.length_toList, hseg]; decide)
    simpa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega : 0 < segment.size)] using he
  obtain ⟨hs0, hs1'⟩ := NativeRustcVm.ewAt_iff.mp hs
  have e7 : reg st1.data .rdi = (segment.getD 0 0).c0.toBitVec :=
    (atoms_eq hm1 hat1 (by simp)).trans ((hma.regs .rdi _ hrdi).trans
      (load_of_wordAt (by change NativeRustcVm.WordAt st.data.dmem (reg m0 .rcx + 0#64) _; rwa [BitVec.add_zero])))
  have e6 : reg st1.data .rsi = (segment.getD 0 0).c1.toBitVec :=
    (atoms_eq hm1 hat1 (by simp)).trans ((hma.regs .rsi _ hrsi).trans (load_of_wordAt hs1'))
  have hova : NativeRustcVm.WordAt sa.data.dmem (off (fbA m0) 48)
      (UInt64.ofBitVec (reg m0 .r9)) := hda ▸ hI.args.ov
  have e2 : reg st1.data .rdx = reg m0 .r9 := (hm1.regs .rdx _ hrdx).trans (load_frame hova)
  have e1 : reg st1.data .rcx = stackArg m0 0 := (hm1.regs .rcx _ hrcx).trans
    (load_arg h hba.same (i := 0) (by decide))
  have hpre1 : EWMulPre st1.data := stackOk_callee h.st hf1.kept hsp1 (by rw [stack_eq]; decide)
  refine call_then hpc1 hmul hpre1 fun st2 hpc2 hrsp2 ⟨hax, hdx, hch, hsv2⟩ ↦ ?_
  obtain ⟨hb2, hch2⟩ := call_body h hf1 hso1 hsv2 hrsp2 (s := ewMulStack) (by decide)
    (D := fun _ ↦ False) (NativeRustcVm.Transcript.SameOutside.mono hch fun _ hq ↦ Or.inr hq)
    (fun _ hq ↦ hq.elim)
  have hkeep : ∀ {o : Nat} {bs : List UInt8}, 8 ≤ o → o + bs.length ≤ 896 →
      NativeRustcVm.BytesAt st.data.dmem (off (fbA m0) o) bs →
      NativeRustcVm.BytesAt st2.data.dmem (off (fbA m0) o) bs := fun hlo hhi hw ↦
    keep_loc hch2 (fun i hi hq ↦ by
      rcases hq with hFalse | hLow
      · exact hFalse
      · rw [low_iff h, fb_off h (by omega)] at hLow; omega)
      (keep_touch h hs1 (by omega) (by omega) (by change NativeRustcVm.BytesAt sa.data.dmem _ _; rwa [hda]))
  have ha2 := hI.args.keep fun hlo hhi hw ↦ hkeep (by omega)
    (by rw [NativeRustcVm.length_wordBytes]; omega) hw
  have hw1 := w_keep h hs1 (stk_w h fun _ hq ↦ touch_stk h (fun _ hj ↦ by omega) hq)
    (by change ElemsAt sa.data.dmem _ _ _; rw [hda]; exact hI.w)
  have hw2 := w_keep h hch2 (stk_w h fun _ hq ↦ hq.elim False.elim (low_stk h)) hw1
  rw [e7, e6, e2, e1, UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec, ← segmentKernel segment hseg] at hax hdx
  have hnext : (b24Offset + 3) + (b24.drop 3).length = b25Offset := by
    rw [← b24_next, List.length_drop]
    have hlen : 3 ≤ b24.length := by decide
    omega
  exact .done _ ⟨hpc2.trans (by rw [Nat.add_assoc, hnext]),
    ⟨⟨⟨hb2, hw2, ha2⟩,
      BufEWAt.keep_parts hI.mu (fun hlo hhi ↦ hkeep (by omega) (by omega)),
      BufEWAt.keep_parts hI.pt (fun hlo hhi ↦ hkeep (by omega) (by omega))⟩, hax, hdx⟩⟩

/-- The stack's bytes are apart from the result. -/
theorem out_apart (h : PreOk inst segment outputWeights m0) {a : BitVec 64} {l : Nat}
    (hal : (rspOf m0).toNat - 1152 ≤ a.toNat ∧ a.toNat + l ≤ (rspOf m0).toNat + 8) :
    a.toNat + l ≤ (outA m0).toNat ∨ (outA m0).toNat + 776 ≤ a.toNat := by
  have := (nums h).os
  omega

/-- The result's bytes `[o, o + n)` are apart from the frame's `[j, j + l)`. -/
theorem out_fb (h : PreOk inst segment outputWeights m0) {o n j l : Nat} (hon : o + n ≤ 776)
    (hjl : j + l ≤ 904) :
    (outA m0).toNat + o + n ≤ (rspOf m0).toNat - 896 + j ∨
      (rspOf m0).toNat - 896 + j + l ≤ (outA m0).toNat + o := by
  have := (nums h).os
  have := (nums h).r1
  omega

/-- The result's bytes `[o, o + n)` are apart from the frame's base's `8` bytes. -/
theorem out_fb0 (h : PreOk inst segment outputWeights m0) {o n : Nat} (ho : o < 776)
    (hon : o + n ≤ 776) : NativeRustcVm.Apart (off (outA m0) o) n (fbA m0) 8 := by
  have := (nums h).os
  have := (nums h).r1
  have := (nums h).o
  unfold NativeRustcVm.Apart
  rw [toNat_off (by omega), fbA_toNat h]
  omega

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
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b29Offset))
    (hb : Body m0 st.data) (htag : NativeRustcVm.WordAt st.data.dmem (outA m0) 1)
    (hval : NativeRustcVm.EWAt st.data.dmem (off (outA m0) 8)
      (firstCommitted m0 + lastValue m0 segment))
    (hmu : NativeRustcVm.BufEWAt st.data.dmem (off (outA m0) 24) 16
      (eqKernel (inst.extract 0 4)).toList)
    (hpt : NativeRustcVm.BufEWAt st.data.dmem (off (outA m0) 288) 30 (pointOf inst segment).toList)
    (hw : ElemsAt st.data.dmem (wA m0) ((keccakOutputWeights outputWeights).getD · 0) 1600) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = retOf m0 ∧ rspOf s'.data = rspOf m0 + 8#64 ∧
      FirstClaimPost inst segment outputWeights m0 s'.data) st := by
  have hwf := wf_body h hb.frame.kept (d := st.data) (vars := fun _ ↦ 0) (ret := 0)
  refine exec_at (infix_of b29_in_code (by simp [b29]) hp) exit_b29 hwf nofun hpc
    (match_callS hb.frame) fun st' hm hpc' ↦ .done _ ?_
  obtain ⟨hepi, hmem⟩ := ok_b29
  obtain ⟨hsv, hrsp⟩ := Frame.epilogue hb.frame hwf hm hepi
  have hd : st'.data.dmem = st.data.dmem := hm.dmem_eq hwf hmem
  simp only [PcOk] at hpc'
  let c := keccakFirstClaim inst segment (keccakOutputWeights outputWeights, firstOutputValue m0)
    (firstCommitted m0)
  have hclaim : NativeRustcVm.KeccakGkr.ClaimAt st'.data.dmem (off (outA m0) 8) c := by
    rw [hd]
    refine ⟨hval, ?_, ?_⟩
    · show NativeRustcVm.BufEWAt _ (off (off (outA m0) 8) 16) 16 _
      rw [off_off]; exact hmu
    · show NativeRustcVm.BufEWAt _ (off (off (outA m0) 8) 280) 30 _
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
  exact ⟨hpc'.trans (hb.frame.load_ret h.st (by rw [stack_eq]; decide)), hrsp,
    hd ▸ htag, hclaim, hweights, hwrites, hsv⟩

/-- **`b25` to `b29`**: from the claim in the frame to the return. -/
private theorem finish (hp : Placed code k) (hpre : FirstClaimPre inst segment outputWeights m0)
    (hmemcpy : Spec (Labels.label NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.FirstClaim.b25Offset)) (hI : VDone m0 inst segment outputWeights st.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = retOf m0 ∧ rspOf s'.data = rspOf m0 + 8#64 ∧
      FirstClaimPost inst segment outputWeights m0 s'.data) st := by
  have h := preOk hpre
  have hn := nums h
  have hr1 := hn.r1
  have hr2 := hn.r2
  have ho := hn.o
  have hos := hn.os
  have hfb := fbA_toNat h
  have hfmap := frame_mapped h.st (F := 896) (by rw [stack_eq]; decide)
  have hom : NativeRustcVm.Mapped m0.dmem (outA m0) 776 :=
    (Areas.ok h.areas (List.mem_append_left _ List.mem_cons_self)).1
  -- `b25`: the value, `memcpy` of the instance weights.
  have hgot := h.got
  have hg := hgot.1 "memcpy" (by simp)
  have hgf : NativeRustcVm.Apart (gotAddr "memcpy") 8 (fbA m0) 904 :=
    apart_frame hg.2.2.1 h.st.1 (by rw [stack_eq]; decide)
  have hga : NativeRustcVm.Apart (gotAddr "memcpy") 8 (argA m0) 32 :=
    apart_iff.mp (hg.2.2.2 (argA m0, 32) (by simp [argsRegion]))
  have hgw := hgot.areas (areas' := [(outA m0, 776), (wA m0, 25600)])
    (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;>
        simp [NativeRustcVm.KeccakGkr.claimBytes, NativeRustcVm.KeccakGkr.weightsBytes])
  have hkeep := hgw.unchanged h.st
    (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hn.o
      · exact hn.w)
    (hI.body.same.mono (by
      intro q hq
      rcases hq with ho | hw | hs
      · exact .inr ⟨(outA m0, 776), by simp, inRange_iff.mpr ho⟩
      · exact .inr ⟨(wA m0, 25600), by simp, inRange_iff.mpr hw⟩
      · exact .inl hs))
  have hfnw := frame_noWrap h.st (F := 896) (by rw [stack_eq]; decide)
  have hargn : NativeRustcVm.NoWrap (argA m0) 32 := by
    change (argA m0).toNat + 32 ≤ 2 ^ 64
    rw [argA_toNat h]; omega
  have hfa : NativeRustcVm.Apart (fbA m0) 904 (argA m0) 32 := by
    unfold NativeRustcVm.Apart
    rw [fbA_toNat h, argA_toNat h]
    omega
  have hwf : (frameEnv m0 st.data 896 [(argA m0, 32), (gotAddr "memcpy", 8)]
      (fun _ ↦ 0) (Host.addrOf (k + NativeRustcVmX64.Vm.FirstClaim.b25Offset + b25.length)).toBitVec).WF := by
    apply frame_wf ⟨Mapped.keeps hfmap hI.body.frame.kept, hfnw⟩
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact ⟨Mapped.keeps h.args.1 hI.body.frame.kept, hargn⟩
      · exact ⟨Mapped.keeps (hgot.mapped (by simp)) hI.body.frame.kept, hg.2.1⟩
    · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_pair.mpr (Apart.symm' hga)⟩
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hfa
      · exact Apart.symm' hgf
  have halias := arg_alias (m0 := m0) (d := st.data) (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + NativeRustcVmX64.Vm.FirstClaim.b25Offset + b25.length)).toBitVec)
  have hm : Match
      (frameEnv m0 st.data 896 [(argA m0, 32), (gotAddr "memcpy", 8)] (fun _ ↦ 0)
        (Host.addrOf (k + NativeRustcVmX64.Vm.FirstClaim.b25Offset + b25.length)).toBitVec)
      copyS st.data := by
    apply Match.withKnownBytes
    · exact match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hI.body.frame.rsp_eval, trivial⟩
        trivial trivial ⟨halias 0, halias 1, halias 2, halias 3,
          by simp [Sym.eval, Env.base, gotAddr], trivial⟩
    · intro i hi
      simp only [Nat.zero_add, Sym.eval, Env.base_ofMachine_eq, Env.ofMachine_mem0]
      change st.data.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 i) = _
      rw [hkeep "memcpy" (by simp) i hi]
      exact hgot.byte (by simp) hi
  refine exec_at (infix_of b25_in_code (by simp [b25]) hp) exit_b25 hwf (fun _ _ ↦ rfl) hpc
    hm fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hmid1, hwi1, hrdi, hrsi, hrdx, hr13, hrbp, hout, hr14⟩ := ok_b25
  have hf1 : Frame m0 896 slots 0 st1.data := Frame.of_block hI.body.frame hwf hm1 hmid1 slots_le'
  have hs1 := sameOutside_touch hwf hm1 (r := 0) rfl (by decide) (within_spec hwi1)
  have hsp1 : rspOf st1.data = fbA m0 := by rw [hf1.sp, off_zero]
  have hso1 : NativeRustcVm.SameOutside m0.dmem st1.data.dmem (Out m0) := fun q hq ↦
    (hs1 q fun ht ↦ hq (touch_out h (fun _ hj ↦ by omega) ht)).trans (hI.body.same q hq)
  have a0 : (frameEnv m0 st.data 896 [(argA m0, 32), (gotAddr "memcpy", 8)] (fun _ ↦ 0)
      (Host.addrOf (k + NativeRustcVmX64.Vm.FirstClaim.b25Offset + b25.length)).toBitVec).load 1 8 8 = stackArg m0 1 :=
    load_arg h hI.body.same (i := 1) (by decide) [(gotAddr "memcpy", 8)]
  have a1 : (frameEnv m0 st.data 896 [(argA m0, 32), (gotAddr "memcpy", 8)] (fun _ ↦ 0)
      (Host.addrOf (k + NativeRustcVmX64.Vm.FirstClaim.b25Offset + b25.length)).toBitVec).load 1 16 8 = stackArg m0 2 :=
    load_arg h hI.body.same (i := 2) (by decide) [(gotAddr "memcpy", 8)]
  have v13 : UInt64.ofBitVec (reg st1.data .r14) =
      UInt64.ofBitVec (stackArg m0 1) ^^^ (lastValue m0 segment).c0 := by
    rw [show reg st1.data .r14 = _ from hm1.regs .r14 _ hr13]
    show UInt64.ofBitVec (BinOp.apply .xor .W64 (reg st.data .rax) (Env.load _ 1 8 8)) = _
    rw [a0, hI.rax, xor_val]
  have vbp : UInt64.ofBitVec (reg st1.data .r15) =
      UInt64.ofBitVec (stackArg m0 2) ^^^ (lastValue m0 segment).c1 := by
    rw [show reg st1.data .r15 = _ from hm1.regs .r15 _ hrbp]
    show UInt64.ofBitVec (BinOp.apply .xor .W64 (reg st.data .rdx) (Env.load _ 1 16 8)) = _
    rw [a1, hI.rdx, xor_val]
  have hloadOut : (frameEnv m0 st.data 896 [(argA m0, 32), (gotAddr "memcpy", 8)] (fun _ ↦ 0)
      (Host.addrOf (k + b25Offset + b25.length)).toBitVec).load 0 16 8 = outA m0 :=
    load_of_wordAt hI.args.out
  have e15 : reg st1.data .r12 = outA m0 := (hm1.regs .r12 _ hout).trans hloadOut
  have e7 : reg st1.data .rdi = off (outA m0) 24 := by
    rw [show reg st1.data .rdi = _ from hm1.regs .rdi _ hrdi]
    show BinOp.apply .add .W64 (Env.load _ 0 16 8) 24#64 = _
    rw [hloadOut]; rfl
  have e6 : reg st1.data .rsi = off (fbA m0) 96 := (hm1.regs .rsi _ hrsi).trans (eval_ptr0 96)
  have e2 : (reg st1.data .rdx).toNat = 264 := by
    rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hrdx]; rfl
  have hf96 : (off (fbA m0) 96).toNat = (rspOf m0).toNat - 896 + 96 := fb_off h (by decide)
  have ho24 : (off (outA m0) 24).toNat = (outA m0).toNat + 24 := toNat_off (by omega)
  have hpre1 : MemcpyPre st1.data := by
    unfold MemcpyPre
    rw [e7, e6, e2, hsp1]
    refine ⟨stackOk_callee h.st hf1.kept hsp1 (by rw [stack_eq]; decide),
      Mapped.keeps (mapped_off hom (by decide)) hf1.kept,
      Mapped.keeps (mapped_off hfmap (by decide)) hf1.kept, ?_, ?_, ?_, ?_⟩
    · show _ + _ ≤ _; rw [ho24]; omega
    · show _ + _ ≤ _; rw [hf96]; omega
    · show _ + _ ≤ _ ∨ _ + _ ≤ _; rw [ho24, hf96]; omega
    · show _ + _ ≤ _ ∨ _ + _ ≤ _; rw [ho24, hfb]; omega
  refine call_then hpc1 hmemcpy hpre1 fun st2 hpc2 hrsp2 ⟨_, hcp2, hsame2, hsv2⟩ ↦ ?_
  rw [e7, e6, e2] at hcp2
  rw [e7, e2] at hsame2
  obtain ⟨hb2, -⟩ := call_body h hf1 hso1 hsv2 hrsp2 (s := 0) (by decide)
    (NativeRustcVm.Transcript.SameOutside.mono hsame2 fun _ hq ↦ Or.inl hq)
    (out_D h (o := 24) (n := 264) (by decide) (by decide))
  have hmu1 : NativeRustcVm.BufEWAt st1.data.dmem (off (fbA m0) 96) 16
      (eqKernel (inst.extract 0 4)).toList :=
    BufEWAt.keep_parts hI.mu fun h1 h2 hb ↦ keep_touch h hs1 (by omega) (by omega) hb
  have hmuO2 : NativeRustcVm.BufEWAt st2.data.dmem (off (outA m0) 24) 16
      (eqKernel (inst.extract 0 4)).toList :=
    BufEWAt.copy hmu1 (by rw [show 8 + 16 * 16 = 264 from rfl]; exact hcp2)
  have hpt2 : NativeRustcVm.BufEWAt st2.data.dmem (off (fbA m0) 360) 30
      (pointOf inst segment).toList :=
    BufEWAt.keep_parts hI.pt <| by
      intro o' bs h1 h2 hb
      have hr : (rspOf m0).toNat - 1152 ≤ (off (fbA m0) o').toNat ∧
          (off (fbA m0) o').toNat + bs.length ≤ (rspOf m0).toNat + 8 := by
        rw [fb_off h (by omega)]; omega
      exact keep_offout h (o' := 24) (n' := 264) (by decide) (by decide) hsame2 (by omega)
        (out_apart h hr) (keep_touch h hs1 (by omega) (by omega) hb)
  -- `b26`: `memcpy` of the point.
  have hwf2 := wf_body h hb2.frame.kept (d := st2.data) (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + NativeRustcVmX64.Vm.FirstClaim.b26Offset + b26.length)).toBitVec)
  have hm2 : Match (frameEnv m0 st2.data 896 [(argA m0, 32)] (fun _ ↦ 0)
      (Host.addrOf (k + NativeRustcVmX64.Vm.FirstClaim.b26Offset + b26.length)).toBitVec)
      copyRetS st2.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨hb2.frame.rsp_eval, (hsv2.1 .rbx rfl).trans (hm1.regs .rbx _ hr14), trivial⟩
      trivial trivial ⟨arg_alias 0, arg_alias 1, arg_alias 2, arg_alias 3, trivial⟩
  refine exec_at (infix_of b26_in_code (by simp [b26]) hp) exit_b26 hwf2 (fun _ _ ↦ rfl)
    (hpc2.trans (by rw [Nat.add_assoc]; exact congrArg (fun j ↦ Host.addrOf (k + j)) NativeRustcVmX64.Vm.FirstClaim.b25_next)) hm2
    fun st3 hm3 hpc3 ↦ ?_
  obtain ⟨hmid3, hwi3, hrdi3, hrsi3, hrdx3, hat3⟩ := ok_b26
  have hf3 : Frame m0 896 slots 0 st3.data := Frame.of_block hb2.frame hwf2 hm3 hmid3 slots_le'
  have hs3 := sameOutside_touch hwf2 hm3 (r := 0) rfl (by decide) (within_spec hwi3)
  have hsp3 : rspOf st3.data = fbA m0 := by rw [hf3.sp, off_zero]
  have hso3 : NativeRustcVm.SameOutside m0.dmem st3.data.dmem (Out m0) := fun q hq ↦
    (hs3 q fun ht ↦ hq (touch_out h (fun _ hj ↦ by omega) ht)).trans (hb2.same q hq)
  have r3 : ∀ r ∈ [Reg64.r12, .r14, .r15], reg st3.data r = reg st2.data r :=
    fun r hr ↦ atoms_eq hm3 hat3 hr
  have f7 : reg st3.data .rdi = off (outA m0) 288 := by
    rw [show reg st3.data .rdi = _ from hm3.regs .rdi _ hrdi3]
    show BinOp.apply .add .W64 (reg st2.data .r12) (BitVec.ofNat 64 288) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show reg st2.data .r12 = outA m0 from (hsv2.1 .r12 rfl).trans e15]
  have f6 : reg st3.data .rsi = off (fbA m0) 360 := (hm3.regs .rsi _ hrsi3).trans (eval_ptr0 360)
  have f2 : (reg st3.data .rdx).toNat = 488 := by
    rw [show reg st3.data .rdx = _ from hm3.regs .rdx _ hrdx3]; rfl
  have hf360 : (off (fbA m0) 360).toNat = (rspOf m0).toNat - 896 + 360 := fb_off h (by decide)
  have ho288 : (off (outA m0) 288).toNat = (outA m0).toNat + 288 := toNat_off (by omega)
  have hap3 : NativeRustcVm.Apart (off (outA m0) 288) 488 (fbA m0) 8 :=
    out_fb0 h (by decide) (by decide)
  have hpre3 : MemcpyPre st3.data := by
    unfold MemcpyPre
    rw [f7, f6, f2, hsp3]
    refine ⟨stackOk_callee h.st hf3.kept hsp3 (by rw [stack_eq]; decide),
      Mapped.keeps (mapped_off hom (by decide)) hf3.kept,
      Mapped.keeps (mapped_off hfmap (by decide)) hf3.kept, ?_, ?_, ?_, ?_⟩
    · show _ + _ ≤ _; rw [ho288]; omega
    · show _ + _ ≤ _; rw [hf360]; omega
    · show _ + _ ≤ _ ∨ _ + _ ≤ _; rw [ho288, hf360]; exact out_fb h (by decide) (by decide)
    · exact hap3
  refine call_then hpc3 hmemcpy hpre3 fun st4 hpc4 hrsp4 ⟨_, hcp4, hsame4, hsv4⟩ ↦ ?_
  rw [f7, f6, f2] at hcp4
  rw [f7, f2] at hsame4
  obtain ⟨hb4, -⟩ := call_body h hf3 hso3 hsv4 hrsp4 (s := 0) (by decide)
    (NativeRustcVm.Transcript.SameOutside.mono hsame4 fun _ hq ↦ Or.inl hq)
    (out_D h (o := 288) (n := 488) (by decide) (by decide))
  have hpt3 : NativeRustcVm.BufEWAt st3.data.dmem (off (fbA m0) 360) 30
      (pointOf inst segment).toList :=
    BufEWAt.keep_parts hpt2 fun h1 h2 hb ↦ keep_touch h hs3 (by omega) (by omega) hb
  have hptO4 : NativeRustcVm.BufEWAt st4.data.dmem (off (outA m0) 288) 30
      (pointOf inst segment).toList :=
    BufEWAt.copy hpt3 (by rw [show 8 + 16 * 30 = 488 from rfl]; exact hcp4)
  have houtW : ∀ {W : Nat → Prop}, (∀ j, W j → j < 896) → ∀ {o : Nat} {bs : List UInt8},
      o + bs.length ≤ 776 → ∀ {d₁ d₂ : DataMem},
      NativeRustcVm.SameOutside d₁ d₂ (fun q ↦ Touch (fbA m0) (896 + 8) W q) →
      NativeRustcVm.BytesAt d₁ (off (outA m0) o) bs →
      NativeRustcVm.BytesAt d₂ (off (outA m0) o) bs := by
    intro W hW o bs hle d₁ d₂ hs hb
    exact bytesAt_congr hb fun i hi ↦ hs _ fun ht ↦ out_not_stk h
      (by rw [NativeRustcVm.Transcript.off_add]; exact inRange_off_self (by omega) (by omega))
      (touch_stk h hW ht)
  have hmuO4 : NativeRustcVm.BufEWAt st4.data.dmem (off (outA m0) 24) 16
      (eqKernel (inst.extract 0 4)).toList :=
    BufEWAt.keep_parts hmuO2 fun h1 h2 hb ↦ keep_outout h (o' := 288) (n' := 488) (by omega)
      (by decide) (by decide) (by omega) hsame4 (houtW (fun _ hj ↦ by omega) (by omega) hs3 hb)
  -- `b27`: `Some`'s tag and the value.
  have hfnw := frame_noWrap h.st (F := 896) (by rw [stack_eq]; decide)
  have hwf4 : (frameEnv m0 st4.data 896 [(outA m0, 776)] (fun _ ↦ 0) 0).WF := by
    refine frame_wf ⟨Mapped.keeps hfmap hb4.frame.kept, hfnw⟩ (fun x hx ↦ ?_)
      (List.pairwise_pair.mpr ?_)
    · rw [List.mem_singleton] at hx
      subst hx
      exact ⟨Mapped.keeps hom hb4.frame.kept, by show (outA m0).toNat + 776 ≤ 2 ^ 64; omega⟩
    · show (fbA m0).toNat + (896 + 8) ≤ (outA m0).toNat ∨
        (outA m0).toNat + 776 ≤ (fbA m0).toNat
      rw [hfb]; omega
  have e15' : reg st4.data .r12 = outA m0 :=
    (hsv4.1 .r12 rfl).trans ((r3 .r12 (by simp)).trans ((hsv2.1 .r12 rfl).trans e15))
  have hm4 : Match (frameEnv m0 st4.data 896 [(outA m0, 776)] (fun _ ↦ 0) 0) outS st4.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hb4.frame.rsp_eval, by
      show reg st4.data .r12 = outA m0 + BitVec.ofInt 64 0
      rw [e15']; exact (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of b27_in_code (by simp [b27]) hp) exit_b27 hwf4 nofun
    (hpc4.trans (by rw [Nat.add_assoc]; exact congrArg (fun j ↦ Host.addrOf (k + j)) NativeRustcVmX64.Vm.FirstClaim.b26_next)) hm4 fun st5 hm5 hpc5 ↦ ?_
  obtain ⟨hmid5, hws5, hw0, hw8, hw16⟩ := ok_b27
  have hf5 : Frame m0 896 slots 8 st5.data := Frame.of_block hb4.frame hwf4 hm5 hmid5 slots_le'
  have hs5 := sameOutside_touch hwf4 hm5 (r := 1) rfl (by decide) hws5
  have hT5 : ∀ q, Touch (outA m0) 776 (fun j ↦ 0 ≤ j ∧ j < 24) q →
      NativeRustcVm.InRange (outA m0) 776 q := fun q hq ↦ inRange_of_touch (by omega) hq
  have hb5 : Body m0 st5.data :=
    ⟨hf5, fun q hq ↦ (hs5 q fun ht ↦ hq (Or.inl (hT5 q ht))).trans (hb4.same q hq)⟩
  have htag : NativeRustcVm.WordAt st5.data.dmem (outA m0) 1 := by
    have := wordAt_write hm5 (r := 1) (o := 0) (v := .lit 1) rfl (by decide) hw0
    rw [off_zero] at this
    exact this
  have hval : NativeRustcVm.EWAt st5.data.dmem (off (outA m0) 8)
      (firstCommitted m0 + lastValue m0 segment) := by
    have := Match.ewAt_write hm5 (r := 1) (o := 8) (v0 := .reg .r14) (v1 := .reg .r15) rfl
      (by decide) hw8 fun i hi ↦ by rw [show 8 + 8 + i = 16 + i by omega]; exact hw16 i hi
    have e13 : reg st4.data .r14 = reg st1.data .r14 :=
      (hsv4.1 .r14 rfl).trans ((r3 .r14 (by simp)).trans (hsv2.1 .r14 rfl))
    have ebp : reg st4.data .r15 = reg st1.data .r15 :=
      (hsv4.1 .r15 rfl).trans ((r3 .r15 (by simp)).trans (hsv2.1 .r15 rfl))
    change NativeRustcVm.EWAt _ _ ⟨UInt64.ofBitVec (reg st4.data .r14),
      UInt64.ofBitVec (reg st4.data .r15)⟩ at this
    rw [e13, ebp, v13, vbp] at this
    exact this
  -- the results kept
  have hT : ∀ {o : Nat} {bs : List UInt8}, 24 ≤ o → o + bs.length ≤ 776 →
      NativeRustcVm.BytesAt st4.data.dmem (off (outA m0) o) bs →
      NativeRustcVm.BytesAt st5.data.dmem (off (outA m0) o) bs := by
    intro o bs h1 h2 hb
    exact bytesAt_congr hb fun i hi ↦ hs5 _ fun ⟨j, hj, hW, e⟩ ↦ by
      rw [NativeRustcVm.Transcript.off_add] at e
      have := NativeRustcVm.Transcript.off_inj (b := outA m0) (N := 776)
        (by unfold NativeRustcVm.NoWrap; omega) hj (show o + i < 776 by omega) e
      omega
  have hmuO5 := BufEWAt.keep_parts hmuO4 fun h1 h2 hb ↦ hT (by omega) (by omega) hb
  have hptO5 := BufEWAt.keep_parts hptO4 fun h1 h2 hb ↦ hT (by omega) (by omega) hb
  -- the bit weights kept
  have hw5 : ElemsAt st5.data.dmem (wA m0) (((keccakOutputWeights outputWeights).getD · 0)) 1600 := by
    have hwo := hn.ow
    have hw := hn.w
    have tk : ∀ q, Touch (fbA m0) (896 + 8) (fun j ↦ 0 ≤ j ∧ j < 8) q →
        ¬ NativeRustcVm.InRange (wA m0) 25600 q :=
      stk_w h fun _ hq ↦ touch_stk h (fun _ hj ↦ by omega) hq
    have oi : ∀ {o n : Nat}, o < 776 → o + n ≤ 776 → ∀ q,
        NativeRustcVm.InRange (off (outA m0) o) n q →
        ¬ NativeRustcVm.InRange (wA m0) 25600 q := fun ho' hon q hq hw' ↦ by
      have h1 := inR (by omega) hw'
      have h2 := inR (by rw [toNat_off (by omega)]; omega) hq
      rw [toNat_off (by omega)] at h2
      omega
    have w1 := w_keep h hs1 tk hI.w
    have w2 := w_keep h hsame2 (oi (by decide) (by decide)) w1
    have w3 := w_keep h hs3 tk w2
    have w4 := w_keep h hsame4 (oi (by decide) (by decide)) w3
    exact w_keep h hs5 (fun q hq ↦ oi (o := 0) (n := 776) (by decide) (by decide) q
      (by rw [off_zero]; exact hT5 q hq)) w4
  -- `b29`: the epilogue.
  have hpc5' : st5.pc = Host.addrOf (k + NativeRustcVmX64.Vm.FirstClaim.b29Offset) := by
    simp only [PcOk] at hpc5
    exact hpc5.trans (label_of_infix hp b29_in_code rfl)
  exact return_claim hp h hpc5' hb5 htag hval hmuO5 hptO5 hw5

/-- Complete the claim once the output bit weights have been tabulated. -/
theorem finish_chain (hp : Placed code k) (hpre : FirstClaimPre inst segment outputWeights m0)
    (heq : Spec (Labels.label NativeRustcVmX64.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hext : Spec (Labels.label NativeRustcVmX64.Vm.BufEW30Extend.entryLabel) (BufEWExtendPre 30) (BufEWExtendPost 30))
    (hmemcpy : Spec (Labels.label NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b17Offset))
    (hI : WDone m0 outputWeights st.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = retOf m0 ∧ rspOf s'.data = rspOf m0 + 8#64 ∧
      FirstClaimPost inst segment outputWeights m0 s'.data) st := by
  refine (mu hp hpre heq hpc hI).bind fun s1 ⟨hp1, h1⟩ ↦ ?_
  refine (tail hp hpre hext hp1 h1).bind fun s2 ⟨hp2, h2⟩ ↦ ?_
  refine (value hp hpre hmul hp2 h2).bind fun s3 ⟨hp3, h3⟩ ↦ ?_
  exact finish hp hpre hmemcpy hp3 h3

end

end NativeRustcVmX64.KeccakGkr.FirstClaim
