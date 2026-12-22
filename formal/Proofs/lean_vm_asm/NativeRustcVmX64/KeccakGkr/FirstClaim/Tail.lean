module

public import NativeRustcVmX64.KeccakGkr.FirstClaim.Mu

namespace NativeRustcVmX64.KeccakGkr.FirstClaim

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.FirstClaim
open NativeRustcVm.Transcript (off off_zero off_off toNat_off Mapped.keeps)
open NativeRustcVm (BufEWAt EWsAt WordAt)

@[expose] public section

abbrev pointOf (inst segment : Array EW) : Array EW := inst.extract 4 inst.size ++ segment
abbrev muOf (inst : Array EW) := (eqKernel (inst.extract 0 4)).toList

structure PDone (m0 : MachineData) (inst segment outputWeights : Array EW) (st : MachineData) : Prop
    extends WDone m0 outputWeights st where
  mu : BufEWAt st.dmem (off (fbA m0) 160) 16 (muOf inst)
  pt : BufEWAt st.dmem (off (fbA m0) 552) 30 (pointOf inst segment).toList

end

public section

theorem BufEWAt.keep_parts {d₁ d₂ : DataMem} {b : BitVec 64} {o N : Nat} {xs : List EW}
    (h : BufEWAt d₁ (off b o) N xs)
    (hk : ∀ {o' : Nat} {bs : List UInt8}, o ≤ o' → o' + bs.length ≤ o + 8 + 24 * N →
      NativeRustcVm.BytesAt d₁ (off b o') bs → NativeRustcVm.BytesAt d₂ (off b o') bs) :
    BufEWAt d₂ (off b o) N xs := by
  obtain ⟨hl, hw, he⟩ := h
  refine ⟨hl, hk le_rfl (by rw [NativeRustcVm.length_wordBytes]; omega) hw, ?_⟩
  rw [show off b o + 8#64 = off b (o + 8) from off_off _ _ _] at he ⊢
  exact hk (by omega) (by rw [ews_len]; omega) he

variable [Host] {inst segment outputWeights : Array EW} {m0 : MachineData} {k : Nat}

theorem seg_keep (h : PreOk inst segment outputWeights m0) {d : DataMem}
    (hs : NativeRustcVm.SameOutside m0.dmem d (Out m0)) :
    EWsAt d (reg m0 .rcx) segment.toList := by
  have hn := nums h
  have := hn.g; have := hn.og; have := hn.wg; have := hn.sg; have := hn.r1
  have hl : (segment.toList.flatMap NativeRustcVm.ewBytes).length = 24 := by
    rw [ews_len, Array.length_toList, h.segSz]; rfl
  exact keep_in h hs (by rw [hl]; omega) (by rw [hl]; omega) (by rw [hl]; omega)
    (by rw [hl]; omega) h.segAt

omit [Host] in
private theorem sub4_eval (x : BitVec 64) (hx : 4 ≤ x.toNat) :
    (BinOp.apply .add .W64 (18446744073709551612#64) x).toNat = x.toNat - 4 := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := x.isLt
  omega

theorem extendTest_false {d : MachineData} (h : boolRet d = 1) :
    extendTest.eval (frameEnv m0 d 1328 [(argA m0, 16)] (fun _ ↦ 0) 0) = false := by
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (reg d .rax) (reg d .rax)) 0#64 = false
  rw [al_test]
  unfold boolRet at h
  rw [h]; native_decide

/-- The append calls only change the point buffer and their private stack. -/
private theorem extend (h : PreOk inst segment outputWeights m0) {st : MachineState}
    (hf : Frame m0 1328 slots 0 st.data) (hs : NativeRustcVm.SameOutside m0.dmem st.data.dmem (Out m0))
    {xs ys : List EW} {b : BitVec 64}
    (hx : BufEWAt st.data.dmem (off (fbA m0) 552) 30 xs) (hy : EWsAt st.data.dmem b ys)
    (hfit : xs.length + ys.length ≤ 30) (hnw : b.toNat + 24 * ys.length ≤ 2 ^ 64)
    (hsep : b.toNat + 24 * ys.length ≤ (rspOf m0).toNat - 1624 ∨ (rspOf m0).toNat + 8 ≤ b.toNat)
    (hdi : reg st.data .rdi = off (fbA m0) 552) (hsi : reg st.data .rsi = b)
    (hdx : (reg st.data .rdx).toNat = ys.length)
    (hext : Spec (Labels.label NativeRustcVmX64.Vm.BufEW30Extend.entryLabel) (BufEWExtendPre 30) (BufEWExtendPost 30))
    {next : Int64} (hpc : st.pc = Labels.label NativeRustcVmX64.Vm.BufEW30Extend.entryLabel ∧ retOf st.data = next)
    {R : MachineState → Prop}
    (cont : ∀ st' : MachineState, st'.pc = next → Body m0 st'.data → boolRet st'.data = 1 →
      BufEWAt st'.data.dmem (off (fbA m0) 552) 30 (xs ++ ys) →
      NativeRustcVm.SameOutside st.data.dmem st'.data.dmem
        (fun q ↦ NativeRustcVm.InRange (off (fbA m0) 552) 728 q ∨ Low m0 q) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hsp : rspOf st.data = fbA m0 := by rw [hf.sp, off_zero]
  have hn := nums h
  have := hn.r1; have := hn.r2
  have hsb := sb_call h hsp (s := bufEWExtendStack) (by native_decide)
  have hnStack : bufEWExtendStack ≤ 296 := by native_decide
  have e := fb_off h (j := 552) (by native_decide)
  have hlen : (NativeRustcVm.wordOf st.data.dmem (off (fbA m0) 552)).toNat = xs.length := by
    rw [NativeRustcVm.wordOf_of_wordAt hx.2.1, Nat.toUInt64,
      UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)]
  have hpre : BufEWExtendPre 30 st.data := by
    unfold BufEWExtendPre Readable OffStack
    rw [hdi, hsi, hdx, hlen]
    refine ⟨stackOk_callee h.st hf.kept hsp (by rw [stack_eq]; native_decide), by omega,
      ⟨Mapped.keeps (mapped_off (frame_mapped h.st (F := 1328) (by rw [stack_eq]; native_decide)) (by native_decide)) hf.kept,
        by show _ ≤ _; rw [e]; omega⟩, ⟨hy.mapped, hnw⟩, ?_, ?_, ?_⟩
    · show _ ∨ _; rw [e]; omega
    · show _ ∨ _; rw [e, hsb]; omega
    · show _ ∨ _; rw [hsb]; omega
  refine call_then (env := frameEnv m0 st.data 1328 [] (fun _ ↦ 0) next.toBitVec)
    hpc hext hpre fun st' hp hrsp ⟨hp', hchange, hsv⟩ ↦ ?_
  rw [hdi, hlen, hdx, ite_eq_left hfit] at hp'
  obtain ⟨hok, hbuf⟩ := hp'
  have hslice : (slice st.data (reg st.data .rsi) (reg st.data .rdx)).toList = ys := by
    unfold slice
    rw [hsi, hdx, NativeRustcVm.ewsOf_of_ewsAt hy, List.toList_toArray]
  rw [bufEWOf_eq hx (by native_decide), hslice] at hbuf
  unfold Changes at hchange
  rw [hdi] at hchange
  obtain ⟨hb, hchange'⟩ := call_body h hf hs hsv hrsp hnStack hchange
    (frame_D h (o := 552) (n := 728) (by native_decide))
  exact cont st' hp hb hok hbuf hchange'

/-- Store the kernel's length, clear the point buffer, then append instance suffix and segment. -/
theorem tail (hp : Placed code k) (hpre : FirstClaimPre inst segment outputWeights m0)
    (hext : Spec (Labels.label NativeRustcVmX64.Vm.BufEW30Extend.entryLabel) (BufEWExtendPre 30) (BufEWExtendPost 30))
    (hset : Spec (Labels.label NativeRustcVmX64.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b25Offset)) (hI : MDone m0 inst outputWeights st.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b30Offset) ∧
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
  obtain ⟨hm25, hw25, hc25, hbx, h15, h14, hdi, hsi0, hdx⟩ := after_eq t25 ▸ ok_b25
  obtain ⟨wf, mm⟩ := gotEnv h hI.body (l := "memset") (by simp)
    (ret := (Host.addrOf (k + b25Offset + b25.length)).toBitVec)
  refine setupCall h hI.body (W := ClearWrites) (fun _ hj ↦ by unfold ClearWrites at hj; omega)
    (infix_of b25_in_code (by simp [b25]) hp) t25 hm25 ?_ hpc wf mm fun st1 hf1 hm1 hs1 hso1 hpc1 ↦ ?_
  · intro w hw
    obtain ⟨h0, hn⟩ := hw25 w hw
    refine ⟨h0, by omega, fun j hj hj' ↦ ?_⟩
    unfold ClearWrites
    omega
  have duration : (reg st1.data .rdx).toNat = 728 := congrArg BitVec.toNat (hm1.regs _ _ hdx)
  refine clearLocal h hf1 hso1 (by native_decide) (by decide : 552 + 728 ≤ 1280)
    ((hm1.regs _ _ hdi).trans (eval_ptr0 552)) (hm1.regs _ _ hsi0) duration hset hpc1
    fun st2 hp2 hb2 hz hclear hcs ↦ ?_
  have hcnt : WordAt st1.data.dmem (off (fbA m0) 160) (muOf inst).length.toUInt64 := by
    have hw := wordAt_write hm1 (r := 0) (o := 160) (v := .reg .rdx) rfl (by native_decide) hc25
    have hlen : (reg st.data .rdx).toNat = (muOf inst).length := by simpa only [muOf, Array.length_toList] using hI.rdx
    change WordAt _ _ (UInt64.ofBitVec (reg st.data .rdx)) at hw
    rw [show UInt64.ofBitVec (reg st.data .rdx) = (muOf inst).length.toUInt64 from by
      rw [← hlen]; exact UInt64.ofNat_toNat.symm] at hw
    exact hw
  have hmu1 : BufEWAt st1.data.dmem (off (fbA m0) 160) 16 (muOf inst) := by
    refine ⟨by rw [Array.length_toList, hmus], hcnt, ?_⟩
    change EWsAt st1.data.dmem (off (off (fbA m0) 160) 8) _
    rw [off_off]
    exact keep_W h hs1 (by rw [ews_len, Array.length_toList, hmus]; native_decide)
      (fun i hi ↦ by unfold ClearWrites; omega) hI.mu
  have ha1 := hI.args.keep fun hlo hhi hw ↦ keep_W h hs1
    (by rw [NativeRustcVm.length_wordBytes]; omega)
    (fun j hj ↦ by rw [NativeRustcVm.length_wordBytes] at hj; unfold ClearWrites; omega) hw
  have ha2 := ha1.keep fun hlo hhi hw ↦ keep_fcall h hclear
    (by rw [NativeRustcVm.length_wordBytes]; omega) (by native_decide)
    (.inl (by rw [NativeRustcVm.length_wordBytes]; omega)) hw
  have hw1 := w_keep h hs1 (stk_w h fun _ hq ↦ touch_stk h (fun _ hj ↦ by unfold ClearWrites at hj; omega) hq) hI.w
  have ck : ∀ q, (NativeRustcVm.InRange (off (fbA m0) 552) 728 q ∨ Low m0 q) →
      ¬NativeRustcVm.InRange (wA m0) 38400 q :=
    stk_w h fun _ hq ↦ hq.elim (fd_stk h (by native_decide)) (low_stk h)
  have hw2 := w_keep h hclear ck hw1
  have hmu2 := BufEWAt.keep_parts hmu1 fun hlo hhi hw ↦
    keep_fcall h hclear (by omega) (by native_decide) (.inl (by omega)) hw
  have hz2 : BufEWAt st2.data.dmem (off (fbA m0) 552) 30 [] := by
    refine ⟨by native_decide, ?_, ?_⟩
    · exact (hz.take 8 : BytesAt _ _ ((List.replicate 728 (0 : UInt8)).take 8))
    · intro i hi; simp at hi
  have e14 : reg st2.data .r14 = off (fbA m0) 552 :=
    (hcs .r14 rfl).trans ((hm1.regs _ _ h14).trans (eval_ptr0 552))
  have e15 : reg st2.data .r15 = off (reg m0 .rsi) 96 := by
    rw [hcs .r15 rfl, show reg st1.data .r15 = _ from hm1.regs _ _ h15]
    show BinOp.apply .add .W64 96#64 (Env.load _ 0 64 8) = _
    rw [load_of_wordAt hI.args.ip]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact BitVec.add_comm _ _
  have ebx : (reg st2.data .rbx).toNat = inst.size - 4 := by
    rw [hcs .rbx rfl, show reg st1.data .rbx = _ from hm1.regs _ _ hbx]
    show (BinOp.apply .add .W64 18446744073709551612#64 (Env.load _ 0 72 8)).toNat = _
    rw [load_of_wordAt hI.args.il, UInt64.ofBitVec_toBitVec, sub4_eval _ (h.sz ▸ hge), ← h.sz]
  have wf2 := wf_body h hb2.frame.kept (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + b26Offset + b26.length)).toBitVec)
  obtain ⟨hm26, hw26, hdi26, hsi26, hdx26⟩ := after_eq t26 ▸ ok_b26
  refine setupCall h hb2 (W := (· < 8)) (fun _ hj ↦ by omega)
    (infix_of b26_in_code (by simp [b26]) hp) t26 hm26 ?_
    (hp2.trans (by rw [Nat.add_assoc, b25_next])) wf2 (match_callS hb2.frame)
    fun st3 hf3 hm3 hs3 hso3 hp3 ↦ ?_
  · intro w hw; obtain ⟨h0, _, hh⟩ := within_spec hw26 w hw
    exact ⟨h0, by omega, fun j _ hj ↦ by omega⟩
  have hx3 := BufEWAt.keep_parts hz2 fun hlo hhi hw ↦ keep_W h hs3 (by omega) (by omega) hw
  have hy3 := (inst_keep h hso3).drop 4
  have hlen3 : (inst.toList.drop 4).length = inst.size - 4 := by rw [List.length_drop, Array.length_toList]
  have hip : (off (reg m0 .rsi) 96).toNat = (reg m0 .rsi).toNat + 96 ∨
      ((off (reg m0 .rsi) 96).toNat = 0 ∧ inst.size = 4) := by
    by_cases hw : (reg m0 .rsi).toNat + 96 < 2 ^ 64
    · exact .inl (toNat_off hw)
    · refine .inr ⟨?_, by omega⟩
      show ((reg m0 .rsi) + 96#64).toNat = 0
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine extend h hf3 hso3 hx3 hy3 (by rw [List.length_nil, Nat.zero_add, hlen3]; omega) ?_ ?_
    ((hm3.regs _ _ hdi26).trans e14) ((hm3.regs _ _ hsi26).trans e15) ?_ hext hp3
    fun st4 hp4 hb4 hok4 hpt4 hchange4 ↦ ?_
  · rw [hlen3]; rcases hip with hip | ⟨hip, hx⟩ <;> rw [hip] <;> omega
  · rw [hlen3]; rcases hip with hip | ⟨hip, hx⟩ <;> rw [hip] <;> omega
  · exact (congrArg BitVec.toNat (hm3.regs _ _ hdx26)).trans (ebx.trans hlen3.symm)
  have ha4 := ha2.keep fun hlo hhi hw ↦ keep_fcall h hchange4 (by rw [NativeRustcVm.length_wordBytes]; omega)
    (by native_decide) (.inl (by rw [NativeRustcVm.length_wordBytes]; omega))
    (keep_W h hs3 (by rw [NativeRustcVm.length_wordBytes]; omega) (by omega) hw)
  have hw3 := w_keep h hs3 (stk_w h fun _ hq ↦ touch_stk h (fun _ hj ↦ by omega) hq) hw2
  have hw4 := w_keep h hchange4 ck hw3
  have hmu4 := BufEWAt.keep_parts hmu2 fun hlo hhi hw ↦ keep_fcall h hchange4 (by omega) (by native_decide)
    (.inl (by omega)) (keep_W h hs3 (by omega) (by omega) hw)
  obtain ⟨hm27, he27, _⟩ := ok_tests b27 (by simp)
  refine guardFall h hb4 (infix_of b27_in_code (by simp [b27]) hp) exit_b27 hm27 he27
    (hp4.trans (by rw [Nat.add_assoc, b26_next])) (extendTest_false hok4)
    fun st5 hp5 hb5 hd5 _ ↦ ?_
  have ha5 : ArgLocals m0 st5.data.dmem := hd5 ▸ ha4
  have wf5 := wf_body h hb5.frame.kept (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + b28Offset + b28.length)).toBitVec)
  obtain ⟨hm28, hw28, hdi28, hsi28, hdx28⟩ := after_eq t28 ▸ ok_b28
  refine setupCall h hb5 (W := (· < 8)) (fun _ hj ↦ by omega)
    (infix_of b28_in_code (by simp [b28]) hp) t28 hm28 ?_
    (hp5.trans (by rw [Nat.add_assoc, b27_next])) wf5 (match_callS hb5.frame)
    fun st6 hf6 hm6 hs6 hso6 hp6 ↦ ?_
  · intro w hw; obtain ⟨h0, _, hh⟩ := within_spec hw28 w hw
    exact ⟨h0, by omega, fun j _ hj ↦ by omega⟩
  have hx6 := BufEWAt.keep_parts (hd5 ▸ hpt4) fun hlo hhi hw ↦ keep_W h hs6 (by omega) (by omega) hw
  have hy6 := seg_keep h hso6
  have hseg : segment.toList.length = 1 := by rw [Array.length_toList, h.segSz]; rfl
  have hg := hn.g
  have hsg := hn.sg
  refine extend h hf6 hso6 hx6 hy6 (by simp only [List.nil_append, hlen3, hseg]; omega)
    (by rwa [hseg]) (by rw [hseg]; omega) ((hm6.regs _ _ hdi28).trans (eval_ptr0 552))
    ((hm6.regs _ _ hsi28).trans (load_frame ha5.seg))
    (by rw [hseg]; exact congrArg BitVec.toNat (hm6.regs _ _ hdx28)) hext hp6
    fun st7 hp7 hb7 hok7 hpt7 hchange7 ↦ ?_
  have ha7 := ha5.keep fun hlo hhi hw ↦ keep_fcall h hchange7 (by rw [NativeRustcVm.length_wordBytes]; omega)
    (by native_decide) (.inl (by rw [NativeRustcVm.length_wordBytes]; omega))
    (keep_W h hs6 (by rw [NativeRustcVm.length_wordBytes]; omega) (by omega) hw)
  have hw6 := w_keep h hs6 (stk_w h fun _ hq ↦ touch_stk h (fun _ hj ↦ by omega) hq) (hd5 ▸ hw4)
  have hw7 := w_keep h hchange7 ck hw6
  have hmu7 := BufEWAt.keep_parts (hd5 ▸ hmu4) fun hlo hhi hw ↦ keep_fcall h hchange7 (by omega) (by native_decide)
    (.inl (by omega)) (keep_W h hs6 (by omega) (by omega) hw)
  have hpt7' : BufEWAt st7.data.dmem (off (fbA m0) 552) 30 (pointOf inst segment).toList := by
    simpa only [List.nil_append, pointOf, Array.toList_append, extract_from, List.toList_toArray] using hpt7
  obtain ⟨hm29, he29, _⟩ := ok_tests b29 (by simp)
  refine guardFall h hb7 (infix_of b29_in_code (by simp [b29]) hp) exit_b29 hm29 he29
    (hp7.trans (by rw [Nat.add_assoc, b28_next])) (extendTest_false hok7)
    fun st8 hp8 hb8 hd8 _ ↦ ?_
  exact .done _ ⟨hp8.trans (by rw [Nat.add_assoc, b29_next]), ⟨⟨hb8, hd8 ▸ hw7, hd8 ▸ ha7⟩, hd8 ▸ hmu7, hd8 ▸ hpt7'⟩⟩

end

end NativeRustcVmX64.KeccakGkr.FirstClaim
