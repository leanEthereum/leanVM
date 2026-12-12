module

public import NativeRustcVmX64.KeccakGkr.FirstClaim.Mu

namespace NativeRustcVmX64.KeccakGkr.FirstClaim

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.FirstClaim
open NativeRustcVm.Transcript (off off_zero off_off toNat_off Mapped.keeps)

@[expose] public section

abbrev pointOf (inst segment : Array EW) : Array EW := inst.extract 4 inst.size ++ segment

/-- The instance kernel and the point are ready to be copied to the result. -/
structure PDone (m0 : MachineData) (inst segment outputWeights : Array EW) (st : MachineData) : Prop
    extends WDone m0 outputWeights st where
  mu : NativeRustcVm.BufEWAt st.dmem (off (fbA m0) 96) 16 (eqKernel (inst.extract 0 4)).toList
  pt : NativeRustcVm.BufEWAt st.dmem (off (fbA m0) 360) 30 (pointOf inst segment).toList

end

public section

/-- A buffer is kept when its length word and its live items are kept. -/
theorem BufEWAt.keep_parts {d₁ d₂ : DataMem} {b : BitVec 64} {o N : Nat} {xs : List EW}
    (h : NativeRustcVm.BufEWAt d₁ (off b o) N xs)
    (hk : ∀ {o' : Nat} {bs : List UInt8}, o ≤ o' → o' + bs.length ≤ o + 8 + 16 * N →
      NativeRustcVm.BytesAt d₁ (off b o') bs → NativeRustcVm.BytesAt d₂ (off b o') bs) :
    NativeRustcVm.BufEWAt d₂ (off b o) N xs := by
  obtain ⟨hl, hw, he⟩ := h
  refine ⟨hl, hk le_rfl (by rw [NativeRustcVm.length_wordBytes]; omega) hw, ?_⟩
  rw [show off b o + 8#64 = off b (o + 8) from off_off _ _ _] at he ⊢
  exact hk (by omega) (by rw [ews_len]; omega) he

variable [Host] {inst segment outputWeights : Array EW} {m0 : MachineData} {k : Nat}

/-- The segment's coordinates are outside the writable regions. -/
theorem seg_keep (h : PreOk inst segment outputWeights m0) {d : DataMem}
    (hs : NativeRustcVm.SameOutside m0.dmem d (Out m0)) :
    NativeRustcVm.EWsAt d (reg m0 .rcx) segment.toList := by
  have hn := nums h
  have := hn.g; have := hn.og; have := hn.wg; have := hn.sg; have := hn.r1
  have hl : (segment.toList.flatMap NativeRustcVm.ewBytes).length = 16 := by
    rw [ews_len, Array.length_toList, h.segSz]; rfl
  exact keep_in h hs (by rw [hl]; omega) (by rw [hl]; omega) (by rw [hl]; omega)
    (by rw [hl]; omega) h.segAt

omit [Host] in
private theorem ofBitVec_eq {x : BitVec 64} {n : Nat} (h : x.toNat = n) :
    UInt64.ofBitVec x = n.toUInt64 := by
  rw [← h]; exact UInt64.ofNat_toNat.symm

omit [Host] in
private theorem sub4_eval (x : BitVec 64) (hx : 4 ≤ x.toNat) :
    (BinOp.apply .add .W64 (18446744073709551612#64) x).toNat = x.toNat - 4 := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := x.isLt
  omega

private theorem extendTest_false {d : MachineData} (h : boolRet d = 1) :
    extendTest.eval (frameEnv m0 d 896 [(argA m0, 32)] (fun _ ↦ 0) 0) = false := by
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (reg d .rax) (reg d .rax)) 0#64 = false
  rw [al_test]
  unfold boolRet at h
  rw [h]; decide

/-- `b20`–`b23`: fill the point with the remaining instance coordinates, then the segment. -/
theorem tail (hp : Placed code k) (hpre : FirstClaimPre inst segment outputWeights m0)
    (hext : Spec (Labels.label NativeRustcVmX64.Vm.BufEW30Extend.entryLabel) (BufEWExtendPre 30) (BufEWExtendPost 30))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b20Offset))
    (hI : MDone m0 inst outputWeights st.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b24Offset) ∧
      PDone m0 inst segment outputWeights s'.data) st := by
  have h := preOk hpre
  have hn := nums h
  have hr1 := hn.r1
  have hr2 := hn.r2
  have hge := h.ge4
  have hle := h.le30
  have hi := hn.i
  have hsi := hn.si
  have hmus := mu_size inst hge
  have hfmap := frame_mapped h.st (F := 896) (by rw [stack_eq]; decide)
  let hret := (Host.addrOf (k + b20Offset + b20.length)).toBitVec
  have hwf := wf_body h hI.body.frame.kept (d := st.data) (vars := fun _ ↦ 0) (ret := hret)
  refine exec_at (infix_of b20_in_code (by simp [b20]) hp) exit_b20 hwf (fun _ _ ↦ rfl) hpc
    (match_callS hI.body.frame) fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hmid1, hwi1, hlo1, hcnt1, hzero1, hrdi, hrsi, hrdx⟩ := ok_b20
  have hf1 := Frame.of_block hI.body.frame hwf hm1 hmid1 slots_le'
  have hs1 := sameOutside_touch hwf hm1 (r := 0) rfl (by decide) (within_spec hwi1)
  have hs1W := sameOutside_W hwf hm1 (r := 0) rfl
    (W := fun j ↦ j < 8 ∨ (96 ≤ j ∧ j < 104) ∨ (360 ≤ j ∧ j < 848))
    (fun w hw ↦ by
      obtain ⟨hr, -, hhi⟩ := within_spec hwi1 w hw
      have := hlo1 w hw
      exact ⟨hr, by omega, fun j h1 h2 ↦ by omega⟩)
  have hsp1 : rspOf st1.data = fbA m0 := by rw [hf1.sp, off_zero]
  have hso1 : NativeRustcVm.SameOutside m0.dmem st1.data.dmem (Out m0) := fun q hq ↦
    (hs1 q fun ht ↦ hq (touch_out h (fun _ hj ↦ by omega) ht)).trans (hI.body.same q hq)
  have ha1 := hI.args.keep fun hlo hhi hw ↦ keep_W h hs1W
    (by rw [NativeRustcVm.length_wordBytes]; omega)
    (by rw [NativeRustcVm.length_wordBytes]; omega) hw
  have hcnt : NativeRustcVm.WordAt st1.data.dmem (off (fbA m0) 96)
      (eqKernel (inst.extract 0 4)).toList.length.toUInt64 := by
    have := wordAt_write hm1 (r := 0) (o := 96) (v := .reg .rdx) rfl (by decide) hcnt1
    have hlen : (reg st.data .rdx).toNat = (eqKernel (inst.extract 0 4)).toList.length := by
      rw [Array.length_toList]; exact hI.rdx
    change NativeRustcVm.WordAt _ _ (UInt64.ofBitVec (reg st.data .rdx)) at this
    rwa [ofBitVec_eq hlen] at this
  have hz : NativeRustcVm.WordAt st1.data.dmem (off (fbA m0) 360) 0 :=
    wordAt_write hm1 (r := 0) (o := 360) (v := .lit 0) rfl (by decide) hzero1
  have hmul : ((eqKernel (inst.extract 0 4)).toList.flatMap NativeRustcVm.ewBytes).length = 256 := by
    rw [ews_len, Array.length_toList, hmus]
  have hmu1 : NativeRustcVm.BufEWAt st1.data.dmem (off (fbA m0) 96) 16
      (eqKernel (inst.extract 0 4)).toList := by
    refine ⟨by rw [Array.length_toList, hmus], hcnt, ?_⟩
    rw [show off (fbA m0) 96 + 8#64 = off (fbA m0) 104 from off_off _ _ _]
    exact keep_W h hs1W (by rw [hmul]; decide) (by rw [hmul]; omega) hI.mu
  have e7 : reg st1.data .rdi = off (fbA m0) 360 := (hm1.regs .rdi _ hrdi).trans (eval_ptr0 360)
  have e6 : reg st1.data .rsi = off (reg m0 .rsi) 64 := by
    rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ hrsi]
    show BinOp.apply .add .W64 64#64 (Env.load _ 0 40 8) = _
    rw [load_frame hI.args.ip]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact BitVec.add_comm _ _
  have e2 : (reg st1.data .rdx).toNat = inst.size - 4 := by
    rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hrdx]
    show (BinOp.apply .add .W64 18446744073709551612#64 (reg st.data .rbx)).toNat = _
    rw [hI.rbx, sub4_eval _ (h.sz ▸ hge), ← h.sz]
  have hbe : bufEWExtendStack = 8 := rfl
  have hsb1 := sb_call h hsp1 (s := bufEWExtendStack) (by decide)
  have hf360 := fb_off h (j := 360) (by decide)
  have him : NativeRustcVm.Mapped m0.dmem (reg m0 .rsi) (16 * inst.size) :=
    rd_mapped h (r := ewsRegion (reg m0 .rsi) inst.size) List.mem_cons_self
  have hip : (off (reg m0 .rsi) 64).toNat = (reg m0 .rsi).toNat + 64 ∨
      ((off (reg m0 .rsi) 64).toNat = 0 ∧ inst.size = 4) := by
    by_cases hw : (reg m0 .rsi).toNat + 64 < 2 ^ 64
    · exact Or.inl (toNat_off hw)
    · refine Or.inr ⟨?_, by omega⟩
      show ((reg m0 .rsi) + 64#64).toNat = 0
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hpre1 : BufEWExtendPre 30 st1.data := by
    unfold BufEWExtendPre Readable OffStack
    rw [e7, e6, e2, NativeRustcVm.wordOf_of_wordAt hz]
    refine ⟨stackOk_callee h.st hf1.kept hsp1 (by rw [stack_eq, hbe]; decide), by decide,
      ⟨Mapped.keeps (mapped_off hfmap (by decide)) hf1.kept, by show _ ≤ _; rw [hf360]; omega⟩,
      ⟨Mapped.keeps (mapped_off him (o := 64) (by omega)) hf1.kept, ?_⟩, ?_, ?_, ?_⟩
    · show _ ≤ _; rcases hip with hip | ⟨hip, hx⟩ <;> rw [hip] <;> omega
    · show _ ∨ _; rw [hf360]; rcases hip with hip | ⟨hip, hx⟩ <;> rw [hip] <;> omega
    · show _ ∨ _; rw [hf360, hsb1, hbe]; omega
    · show _ ∨ _; rw [hsb1, hbe]; rcases hip with hip | ⟨hip, hx⟩ <;> rw [hip] <;> omega
  refine call_then hpc1 hext hpre1 fun st2 hpc2 hrsp2 ⟨hpost, hch, hsv2⟩ ↦ ?_
  rw [e7, NativeRustcVm.wordOf_of_wordAt hz, e2] at hpost
  simp only [UInt64.toNat_zero, Nat.zero_add] at hpost
  rw [ite_eq_left (by omega)] at hpost
  obtain ⟨hr2, hpt2⟩ := hpost
  have hbuf0 : NativeRustcVm.bufEWOf st1.data.dmem (off (fbA m0) 360) = [] := by
    unfold NativeRustcVm.bufEWOf; rw [NativeRustcVm.wordOf_of_wordAt hz]; rfl
  have hsli : slice st1.data (reg st1.data .rsi) (reg st1.data .rdx) = inst.extract 4 inst.size := by
    unfold slice
    have hd := NativeRustcVm.ewsOf_of_ewsAt ((inst_keep h hso1).drop 4)
    rw [List.length_drop, Array.length_toList] at hd
    rw [e6, e2, extract_from, hd]
  rw [hbuf0, hsli, List.nil_append] at hpt2
  unfold Changes at hch
  rw [e7, hbe] at hch
  obtain ⟨hb2, hch2⟩ := call_body h hf1 hso1 hsv2 hrsp2 (s := 8) (by decide) hch
    (frame_D h (o := 360) (n := 488) (by decide))
  have ha2 := ha1.keep fun hlo hhi hw ↦ keep_fcall h hch2
    (by rw [NativeRustcVm.length_wordBytes]; omega) (by decide)
    (by rw [NativeRustcVm.length_wordBytes]; omega) hw
  have hwf2 := wf_body h hb2.frame.kept (d := st2.data) (vars := fun _ ↦ 0) (ret := 0)
  refine exec_at (infix_of b21_in_code (by simp [b21]) hp) exit_b21 hwf2 nofun
    (hpc2.trans (by rw [Nat.add_assoc]; exact congrArg (fun j ↦ Host.addrOf (k + j)) b20_next))
    (match_callS hb2.frame) fun st3 hm3 hpc3 ↦ ?_
  obtain ⟨hmid3, hmem3, -⟩ := ok_tailTest b21 (by simp)
  have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwf2 hmem3
  have hb3 := hb2.of_mem (Frame.of_block hb2.frame hwf2 hm3 hmid3 slots_le') hd3
  have hc3 := extendTest_false (m0 := m0) hr2
  simp only [PcOk, hc3, Bool.false_eq_true, ite_false] at hpc3
  let hret3 := (Host.addrOf (k + b22Offset + b22.length)).toBitVec
  have hwf3 := wf_body h hb3.frame.kept (d := st3.data) (vars := fun _ ↦ 0) (ret := hret3)
  refine exec_at (infix_of b22_in_code (by simp [b22]) hp) exit_b22 hwf3 (fun _ _ ↦ rfl)
    (hpc3.trans (by rw [Nat.add_assoc]; exact congrArg (fun j ↦ Host.addrOf (k + j)) b21_next))
    (match_callS hb3.frame) fun st4 hm4 hpc4 ↦ ?_
  obtain ⟨hmid4, hwi4, hrdi4, hrsi4, hrdx4⟩ := ok_b22
  have hf4 := Frame.of_block hb3.frame hwf3 hm4 hmid4 slots_le'
  have hs4 := sameOutside_touch hwf3 hm4 (r := 0) rfl (by decide) (within_spec hwi4)
  have hsp4 : rspOf st4.data = fbA m0 := by rw [hf4.sp, off_zero]
  have hso4 : NativeRustcVm.SameOutside m0.dmem st4.data.dmem (Out m0) := fun q hq ↦
    (hs4 q fun ht ↦ hq (touch_out h (fun _ hj ↦ by omega) ht)).trans (hb3.same q hq)
  have f7 : reg st4.data .rdi = off (fbA m0) 360 := (hm4.regs .rdi _ hrdi4).trans (eval_ptr0 360)
  have f6 : reg st4.data .rsi = reg m0 .rcx := (hm4.regs .rsi _ hrsi4).trans (load_frame (hd3 ▸ ha2.seg))
  have f2 : (reg st4.data .rdx).toNat = 1 := by
    rw [show reg st4.data .rdx = _ from hm4.regs .rdx _ hrdx4]; rfl
  have hpt3 : NativeRustcVm.BufEWAt st3.data.dmem (off (fbA m0) 360) 30
      (inst.extract 4 inst.size).toList := hd3 ▸ hpt2
  have hpt4 := BufEWAt.keep_parts hpt3 fun hlo hhi hw ↦ keep_touch h hs4 (by omega) (by omega) hw
  have hlen4 : (inst.extract 4 inst.size).toList.length = inst.size - 4 := by simp
  have hcnt4 : (NativeRustcVm.wordOf st4.data.dmem (off (fbA m0) 360)).toNat = inst.size - 4 := by
    rw [NativeRustcVm.wordOf_of_wordAt hpt4.2.1, Nat.toUInt64,
      UInt64.toNat_ofNat_of_lt' (show _ < UInt64.size by simp [UInt64.size]; omega), hlen4]
  have hg := hn.g
  have hsg := hn.sg
  have hsb4 := sb_call h hsp4 (s := bufEWExtendStack) (by decide)
  have hgm : NativeRustcVm.Mapped m0.dmem (reg m0 .rcx) (16 * 1) :=
    rd_mapped h (r := ewsRegion (reg m0 .rcx) 1) (List.mem_cons_of_mem _ List.mem_cons_self)
  have hpre4 : BufEWExtendPre 30 st4.data := by
    unfold BufEWExtendPre Readable OffStack
    rw [f7, f6, f2, hcnt4]
    refine ⟨stackOk_callee h.st hf4.kept hsp4 (by rw [stack_eq, hbe]; decide), by omega,
      ⟨Mapped.keeps (mapped_off hfmap (by decide)) hf4.kept, by show _ ≤ _; rw [hf360]; omega⟩,
      ⟨Mapped.keeps hgm hf4.kept, by show _ + _ ≤ _; omega⟩, ?_, ?_, ?_⟩
    · show _ ∨ _; rw [hf360]; omega
    · show _ ∨ _; rw [hf360, hsb4, hbe]; omega
    · show _ ∨ _; rw [hsb4, hbe]; omega
  refine call_then hpc4 hext hpre4 fun st5 hpc5 hrsp5 ⟨hpost5, hch5, hsv5⟩ ↦ ?_
  rw [f7, hcnt4, f2, ite_eq_left (by omega)] at hpost5
  obtain ⟨hr5, hpt5⟩ := hpost5
  have hsl5 : slice st4.data (reg st4.data .rsi) (reg st4.data .rdx) = segment := by
    unfold slice
    rw [f6, f2, show 1 = segment.toList.length by rw [Array.length_toList, h.segSz]; rfl,
      NativeRustcVm.ewsOf_of_ewsAt (seg_keep h hso4)]
  rw [bufEWOf_eq hpt4 (by decide), hsl5, ← Array.toList_append] at hpt5
  unfold Changes at hch5
  rw [f7, hbe] at hch5
  obtain ⟨hb5, hch5'⟩ := call_body h hf4 hso4 hsv5 hrsp5 (s := 8) (by decide) hch5
    (frame_D h (o := 360) (n := 488) (by decide))
  have hwf5 := wf_body h hb5.frame.kept (d := st5.data) (vars := fun _ ↦ 0) (ret := 0)
  refine exec_at (infix_of b23_in_code (by simp [b23]) hp) exit_b23 hwf5 nofun
    (hpc5.trans (by rw [Nat.add_assoc]; exact congrArg (fun j ↦ Host.addrOf (k + j)) b22_next))
    (match_callS hb5.frame) fun st6 hm6 hpc6 ↦ ?_
  obtain ⟨hmid6, hmem6, -⟩ := ok_tailTest b23 (by simp)
  have hd6 : st6.data.dmem = st5.data.dmem := hm6.dmem_eq hwf5 hmem6
  have hb6 := hb5.of_mem (Frame.of_block hb5.frame hwf5 hm6 hmid6 slots_le') hd6
  have hc6 := extendTest_false (m0 := m0) hr5
  simp only [PcOk, hc6, Bool.false_eq_true, ite_false] at hpc6
  have keepTo5 : ∀ {o : Nat} {bs : List UInt8}, 8 ≤ o → o + bs.length ≤ 360 →
      NativeRustcVm.BytesAt st2.data.dmem (off (fbA m0) o) bs →
      NativeRustcVm.BytesAt st5.data.dmem (off (fbA m0) o) bs := fun hlo hhi hw ↦
    keep_fcall h hch5' (by omega) (by decide) (by omega)
      (keep_touch h hs4 (by omega) (by omega) (by change NativeRustcVm.BytesAt st3.data.dmem _ _; rwa [hd3]))
  have hmu5 := BufEWAt.keep_parts hmu1 fun hlo hhi hw ↦ keepTo5 (by omega) (by omega)
    (keep_fcall h hch2 (by omega) (by decide) (by omega) hw)
  have ha5 := ha2.keep fun hlo hhi hw ↦ keepTo5 (by omega)
    (by rw [NativeRustcVm.length_wordBytes]; omega) hw
  have ck : ∀ q, (NativeRustcVm.InRange (off (fbA m0) 360) 488 q ∨ Low m0 q) →
      ¬ NativeRustcVm.InRange (wA m0) 25600 q :=
    stk_w h fun _ hq ↦ hq.elim (fd_stk h (by decide)) (low_stk h)
  have w1 := w_keep h hs1 (stk_w h fun _ hq ↦ touch_stk h (fun _ hj ↦ by omega) hq) hI.w
  have w2 := w_keep h hch2 ck w1
  have w4 := w_keep h hs4 (stk_w h fun _ hq ↦ touch_stk h (fun _ hj ↦ by omega) hq) (hd3 ▸ w2)
  have w5 := w_keep h hch5' ck w4
  exact .done _ ⟨hpc6.trans (by rw [Nat.add_assoc]; exact congrArg (fun j ↦ Host.addrOf (k + j)) b23_next),
    ⟨⟨hb6, hd6 ▸ w5, hd6 ▸ ha5⟩, hd6 ▸ hmu5, hd6 ▸ hpt5⟩⟩

end

end NativeRustcVmX64.KeccakGkr.FirstClaim
