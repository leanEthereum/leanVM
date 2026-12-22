module

public import NativeRustcVmX64.KeccakGkr.FirstClaim.Keep
public import NativeRustcVmX64.KeccakGkr.FirstClaim.TailExec
public import Elf.X64.Got

namespace NativeRustcVmX64.KeccakGkr.FirstClaim

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.FirstClaim
open NativeRustcVm.Transcript (off off_zero Mapped.keeps Touch)

@[expose] public section

structure MDone (m0 : MachineData) (inst outputWeights : Array EW) (st : MachineData) : Prop
    extends WDone m0 outputWeights st where
  mu : NativeRustcVm.EWsAt st.dmem (off (fbA m0) 168) (eqKernel (inst.extract 0 4)).toList
  rdx : (reg st .rdx).toNat = (eqKernel (inst.extract 0 4)).size

abbrev ClearWrites (j : Nat) : Prop := j < 8 ∨ 160 ≤ j ∧ j < 168

end

public section

theorem mu_size (inst : Array EW) (h : 4 ≤ inst.size) :
    (eqKernel (inst.extract 0 4)).size = 16 := by
  rw [NativeVm.Math.Keccak.eqKernel_size, Array.size_extract, Nat.min_eq_left h]
  rfl

theorem ArgLocals.keep {m0 : MachineData} {d d' : DataMem} (h : ArgLocals m0 d)
    (hk : ∀ {o : Nat} {w : UInt64}, 16 ≤ o → o + 8 ≤ 112 →
      NativeRustcVm.WordAt d (off (fbA m0) o) w → NativeRustcVm.WordAt d' (off (fbA m0) o) w) :
    ArgLocals m0 d' :=
  ⟨hk (by native_decide) (by native_decide) h.out, hk (by native_decide) (by native_decide) h.seg,
    hk (by native_decide) (by native_decide) h.ip, hk (by native_decide) (by native_decide) h.ov,
    hk (by native_decide) (by native_decide) h.il, hk (by native_decide) (by native_decide) h.wp⟩

variable [Host] {inst segment outputWeights : Array EW} {m0 : MachineData} {k : Nat}

theorem inst_keep (h : PreOk inst segment outputWeights m0) {d : DataMem}
    (hs : NativeRustcVm.SameOutside m0.dmem d (Out m0)) :
    NativeRustcVm.EWsAt d (reg m0 .rsi) inst.toList := by
  have hn := nums h
  have := hn.i; have := hn.oi; have := hn.wi; have := hn.si; have := hn.r1
  have hl : (inst.toList.flatMap NativeRustcVm.ewBytes).length = 24 * inst.size := by
    rw [ews_len, Array.length_toList]
  exact keep_in h hs (by rw [hl]; omega) (by rw [hl]; omega) (by rw [hl]; omega)
    (by rw [hl]; omega) h.instAt

/-- A GOT operand uses ordinary memory, unchanged by the stack and both outputs. -/
theorem gotEnv (h : PreOk inst segment outputWeights m0) {d : MachineData} (hb : Body m0 d)
    {l : Label} (hl : l ∈ ["memcpy", "memset"]) {ret : BitVec 64} :
    (frameEnv m0 d 1328 [(gotAddr l, 8)] (fun _ ↦ 0) ret).WF ∧
      Match (frameEnv m0 d 1328 [(gotAddr l, 8)] (fun _ ↦ 0) ret) (gotS l) d := by
  have hn := nums h
  have hg := h.got.1 l hl
  have hF : 1328 ≤ firstClaimStack := by rw [stack_eq]; native_decide
  have hA := apart_frame hg.2.2.1 h.st.1 hF
  refine ⟨frame_wf ⟨Mapped.keeps (frame_mapped h.st hF) hb.frame.kept, frame_noWrap h.st hF⟩
    (fun p hp ↦ ?_) (List.pairwise_pair.mpr (Apart.symm' hA)), ?_⟩
  · rw [List.mem_singleton] at hp
    subst hp
    exact ⟨Mapped.keeps (h.got.mapped hl) hb.frame.kept, hg.2.1⟩
  have hm := match_ofMachine (m := d) (regions := [(fbA m0, 1336), (gotAddr l, 8)])
    (vars := fun _ ↦ 0) (ret := ret) (sregions := [1336, 8]) (known := [(.rsp, .ptr 0 8)])
    (labels := []) (bounds := []) (aliases := [(.gotSlot l, 1, 0)])
    ⟨rfl, rfl, trivial⟩ ⟨hb.frame.rsp_eval, trivial⟩ trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
  apply hm.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label l)
  intro i hi
  have ho : Apart (gotAddr l) 8 (outA m0) 1152 := hg.2.2.2 (outA m0, 1152)
    (by simp [NativeRustcVm.KeccakGkr.claimBytes])
  have hw : Apart (gotAddr l) 8 (wA m0) 38400 := hg.2.2.2 (wA m0, 38400)
    (by simp [NativeRustcVm.KeccakGkr.weightsBytes])
  have he := hb.same (gotAddr l + BitVec.ofNat 64 i) (fun hq ↦ by
    rcases hq with hq | hq | hq
    · exact NativeRustcVm.Apart.not_inRange_add ho hg.2.1 hn.o hi hq
    · exact NativeRustcVm.Apart.not_inRange_add hw hg.2.1 hn.w hi hq
    · exact NativeRustcVm.Apart.not_inRange_add hg.2.2.1 hg.2.1
        (noWrap_stackBelow h.st) hi (inRange_mono hq (by omega)))
  simpa only [Env.ofMachine_mem0, Env.base_ofMachine_eq, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.map_some, Option.getD_some, Nat.zero_add, Sym.eval] using
    he.trans (h.got.byte hl hi)

/-- Execute a certified in-frame call setup; its exact write offsets remain available. -/
theorem setupCall (h : PreOk inst segment outputWeights m0) {st : MachineState} (hb : Body m0 st.data)
    {rest : List (BitVec 64 × Nat)} {S S' : SState} {D : List Directive} {kk : Nat} {l : Label}
    {W : Nat → Prop} (hW : ∀ j, W j → j < 1328)
    (hk : D.IsInfixAt Host.prog kk) (hx : exec D S = some (S', .call l))
    (hmid : MidOk 1328 0 slots S' = true)
    (hw : ∀ w ∈ S'.mem, w.r = 0 ∧ w.off + w.n ≤ 1336 ∧ ∀ j, w.off ≤ j → j < w.off + w.n → W j)
    (hpc : st.pc = Host.addrOf kk)
    (hwf : (frameEnv m0 st.data 1328 rest (fun _ ↦ 0) (Host.addrOf (kk + D.length)).toBitVec).WF)
    (hm : Match (frameEnv m0 st.data 1328 rest (fun _ ↦ 0) (Host.addrOf (kk + D.length)).toBitVec) S st.data)
    {R : MachineState → Prop}
    (cont : ∀ st1 : MachineState, Frame m0 1328 slots 0 st1.data →
      Match (frameEnv m0 st.data 1328 rest (fun _ ↦ 0) (Host.addrOf (kk + D.length)).toBitVec) S' st1.data →
      NativeRustcVm.SameOutside st.data.dmem st1.data.dmem (fun q ↦ Touch (fbA m0) 1336 W q) →
      NativeRustcVm.SameOutside m0.dmem st1.data.dmem (Out m0) →
      (st1.pc = Labels.label l ∧ retOf st1.data = Host.addrOf (kk + D.length)) →
      Eventually (step1 Host.exe) R st1) : Eventually (step1 Host.exe) R st := by
  refine exec_at hk hx hwf (fun _ _ ↦ rfl) hpc hm fun st1 hm1 hp1 ↦ ?_
  have hf := Frame.of_block hb.frame hwf hm1 hmid slots_le'
  have hs := sameOutside_W hwf hm1 (r := 0) rfl hw
  exact cont st1 hf hm1 hs ((hb.same.trans hs).mono fun _ hq ↦ hq.elim id (touch_out h hW)) hp1

/-- The frame after an accepted guard, without changing its memory. -/
theorem guardFall (h : PreOk inst segment outputWeights m0) {st : MachineState} (hb : Body m0 st.data)
    {D : List Directive} {kk : Nat} {S' : SState} {test : SBool} {l : Label}
    (hk : D.IsInfixAt Host.prog kk) (hx : exec D callS = some (S', .cond test l))
    (hm : MidOk 1328 8 slots S' = true) (hmem : S'.mem = [])
    (hpc : st.pc = Host.addrOf kk)
    (he : test.eval (frameEnv m0 st.data 1328 [(argA m0, 16)] (fun _ ↦ 0) 0) = false)
    {R : MachineState → Prop}
    (cont : ∀ st1 : MachineState, st1.pc = Host.addrOf (kk + D.length) → Body m0 st1.data →
      st1.data.dmem = st.data.dmem →
      Match (frameEnv m0 st.data 1328 [(argA m0, 16)] (fun _ ↦ 0) 0) S' st1.data →
      Eventually (step1 Host.exe) R st1) : Eventually (step1 Host.exe) R st := by
  have wf := wf_body h hb.frame.kept (ret := 0) (vars := fun _ ↦ 0)
  refine exec_at hk hx wf nofun hpc (match_callS hb.frame) fun st1 mm hp1 ↦ ?_
  have hd : st1.data.dmem = st.data.dmem := mm.dmem_eq wf hmem
  simp only [PcOk, he, Bool.false_eq_true, ite_false] at hp1
  exact cont st1 hp1 (hb.of_mem (Frame.of_block hb.frame wf mm hm slots_le') hd) hd mm

/-- The destination window of `memset`, and no byte outside it, is cleared. -/
theorem clearLocal (h : PreOk inst segment outputWeights m0) {st : MachineState}
    (hf : Frame m0 1328 slots 0 st.data) (hs : NativeRustcVm.SameOutside m0.dmem st.data.dmem (Out m0))
    {o n : Nat} (hlo : 8 ≤ o) (hhi : o + n ≤ 1280)
    (hdi : reg st.data .rdi = off (fbA m0) o) (hsi : reg st.data .rsi = 0#64) (hdx : (reg st.data .rdx).toNat = n)
    (hset : Spec (Labels.label NativeRustcVmX64.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    {next : Int64} (hpc : st.pc = Labels.label NativeRustcVmX64.Vm.Memset.entryLabel ∧ retOf st.data = next)
    {R : MachineState → Prop}
    (cont : ∀ st' : MachineState, st'.pc = next → Body m0 st'.data →
      NativeRustcVm.BytesAt st'.data.dmem (off (fbA m0) o) (List.replicate n 0) →
      NativeRustcVm.SameOutside st.data.dmem st'.data.dmem (fun q ↦ NativeRustcVm.InRange (off (fbA m0) o) n q ∨ Low m0 q) →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hsp : rspOf st.data = fbA m0 := by rw [hf.sp, off_zero]
  have hn := nums h
  have := hn.r2
  have ho := fb_off h (j := o) (by omega)
  have hbase := fbA_toNat h
  have hpre : MemsetPre st.data := by
    unfold MemsetPre
    rw [hdi, hdx, hsp]
    exact ⟨stackOk_callee h.st hf.kept hsp (by rw [stack_eq]; native_decide),
      Mapped.keeps (mapped_off (frame_mapped h.st (F := 1328) (by rw [stack_eq]; native_decide)) (by omega)) hf.kept,
      by show _ ≤ _; rw [ho]; omega, .inr (by rw [ho, hbase]; omega)⟩
  refine call_then (env := frameEnv m0 st.data 1328 [] (fun _ ↦ 0) next.toBitVec)
    hpc hset hpre fun st' hp hrsp ⟨_, hz, hmem, hsv⟩ ↦ ?_
  rw [hdi, hdx, hsi] at hz
  rw [hdi, hdx] at hmem
  obtain ⟨hb, hchange⟩ := call_body h hf hs hsv hrsp (s := 0) (by native_decide)
    (NativeRustcVm.SameOutside.mono hmem (fun _ hq ↦ .inl hq)) (frame_D h hhi)
  exact cont st' hp hb hz hchange hsv.1

/-- The initial claim uses the first four instance coordinates. -/
theorem mu (hp : Placed code k) (hpre : FirstClaimPre inst segment outputWeights m0)
    (heq : Spec (Labels.label NativeRustcVmX64.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost)
    (hset : Spec (Labels.label NativeRustcVmX64.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b21Offset)) (hI : WDone m0 outputWeights st.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b25Offset) ∧
      MDone m0 inst outputWeights s'.data) st := by
  have h := preOk hpre
  have hn := nums h
  have hr1 := hn.r1
  have hr2 := hn.r2
  have hi := hn.i
  have hsi := hn.si
  have hge := h.ge4
  obtain ⟨hm21, hw21, h14, hdi, hsi0, hdx⟩ := after_eq t21 ▸ ok_b21
  obtain ⟨wf, mm⟩ := gotEnv h hI.body (l := "memset") (by simp)
    (ret := (Host.addrOf (k + b21Offset + b21.length)).toBitVec)
  refine setupCall h hI.body (W := ClearWrites) (fun _ hj ↦ by unfold ClearWrites at hj; omega)
    (infix_of b21_in_code (by simp [b21]) hp) t21 hm21 ?_ hpc wf mm fun st1 hf1 hm1 hs1 hso1 hpc1 ↦ ?_
  · intro w hw
    obtain ⟨h0, hn⟩ := hw21 w hw
    refine ⟨h0, by omega, fun j hj hj' ↦ ?_⟩
    unfold ClearWrites
    omega
  have dur : (reg st1.data .rdx).toNat = 384 := congrArg BitVec.toNat (hm1.regs _ _ hdx)
  refine clearLocal h hf1 hso1 (by native_decide) (by decide : 168 + 384 ≤ 1280)
    ((hm1.regs _ _ hdi).trans (eval_ptr0 168)) (hm1.regs _ _ hsi0) dur hset hpc1
    fun st2 hp2 hb2 _ hclear hcs ↦ ?_
  have ha1 := hI.args.keep fun hlo hhi hw ↦ keep_W h hs1
    (by rw [NativeRustcVm.length_wordBytes]; omega)
    (fun j hj ↦ by rw [NativeRustcVm.length_wordBytes] at hj; unfold ClearWrites; omega) hw
  have ha2 := ha1.keep fun hlo hhi hw ↦ keep_fcall h hclear
    (by rw [NativeRustcVm.length_wordBytes]; omega) (by native_decide)
    (.inl (by rw [NativeRustcVm.length_wordBytes]; omega)) hw
  have hw1 := w_keep h hs1 (stk_w h fun _ hq ↦ touch_stk h (fun _ hj ↦ by unfold ClearWrites at hj; omega) hq) hI.w
  have hw2 := w_keep h hclear (stk_w h fun _ hq ↦ hq.elim (fd_stk h (by native_decide)) (low_stk h)) hw1
  have e14 : reg st2.data .r14 = off (fbA m0) 168 :=
    (hcs .r14 rfl).trans ((hm1.regs _ _ h14).trans (eval_ptr0 168))
  obtain ⟨hm22, hmem22, hat22⟩ := ok_b22
  refine guardFall h hb2 (infix_of b22_in_code (by simp [b22]) hp) exit_b22 hm22 hmem22
    (hp2.trans (by rw [Nat.add_assoc, b21_next])) ?_ fun st3 hp3 hb3 hd3 hm3 ↦ ?_
  · show CmpOp.apply .ult .W64 (Env.load _ 0 72 8) 4#64 = false
    rw [load_frame ha2.il]
    simp [CmpOp.apply, BitVec.ult, ← h.sz, Nat.not_lt_of_ge hge]
  have e14' := (atoms_eq (r := .r14) hm3 hat22 (by simp)).trans e14
  have wf3 := wf_body h hb3.frame.kept (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + b23Offset + b23.length)).toBitVec)
  refine exec_at (infix_of b23_in_code (by simp [b23]) hp) t23 wf3 (fun _ _ ↦ rfl)
    (hp3.trans (by rw [Nat.add_assoc, b22_next])) (match_callS hb3.frame) fun st4 mm4 hp4 ↦ ?_
  obtain ⟨hm23, hw23, hdi4, hsi4, hdx4, hcx4⟩ := after_eq t23 ▸ ok_b23
  have hf4 := Frame.of_block hb3.frame wf3 mm4 hm23 slots_le'
  have hs4 := sameOutside_touch wf3 mm4 (r := 0) rfl (by native_decide) (within_spec hw23)
  have hso4 := (hb3.same.trans hs4).mono fun _ hq ↦ hq.elim id (touch_out h (fun _ hj ↦ by omega))
  have ha3 : ArgLocals m0 st3.data.dmem := hd3 ▸ ha2
  have e7 : reg st4.data .rdi = reg m0 .rsi := (mm4.regs _ _ hdi4).trans (load_frame ha3.ip)
  have e6 : (reg st4.data .rsi).toNat = 4 := congrArg BitVec.toNat (mm4.regs _ _ hsi4)
  have e2 : reg st4.data .rdx = off (fbA m0) 168 := (mm4.regs _ _ hdx4).trans e14'
  have e1 : (reg st4.data .rcx).toNat = 16 := congrArg BitVec.toNat (mm4.regs _ _ hcx4)
  have hsp4 : rspOf st4.data = fbA m0 := by rw [hf4.sp, off_zero]
  have hk : eqKernelStack ≤ 296 := by native_decide
  have hsb := sb_call h hsp4 hk
  have h168 := fb_off h (j := 168) (by native_decide)
  have him : NativeRustcVm.Mapped m0.dmem (reg m0 .rsi) (24 * inst.size) :=
    rd_mapped h (r := ewsRegion (reg m0 .rsi) inst.size) List.mem_cons_self
  have hpre4 : EqKernelPre st4.data := by
    unfold EqKernelPre SliceOk Readable OffStack
    rw [e7, e2, e6, e1]
    refine ⟨stackOk_callee h.st hf4.kept hsp4 (by rw [stack_eq]; native_decide), by native_decide,
      ⟨⟨Mapped.keeps (fun i hi ↦ him i (by omega)) hf4.kept, by show _ + _ ≤ _; omega⟩, ?_⟩,
      ⟨⟨Mapped.keeps (mapped_off (frame_mapped h.st (F := 1328) (by rw [stack_eq]; native_decide)) (by native_decide)) hf4.kept,
        by show _ + _ ≤ _; rw [h168]; omega⟩, ?_⟩, ?_⟩
    · show _ ∨ _; rw [hsb]; omega
    · show _ ∨ _; rw [h168, hsb]; omega
    · show _ ∨ _; rw [h168]; omega
  refine call_then hp4 heq hpre4 fun st5 hp5 hrsp5 ⟨hpost, hch, hsv5⟩ ↦ ?_
  rw [e6, e1, ite_eq_left (by native_decide)] at hpost
  obtain ⟨hr0, hrdx5, hker⟩ := hpost
  have hsli : slice st4.data (reg st4.data .rdi) (reg st4.data .rsi) = inst.extract 0 4 := by
    unfold slice
    have ht := NativeRustcVm.ewsOf_of_ewsAt ((inst_keep h hso4).take 4)
    rw [List.length_take, Array.length_toList, Nat.min_eq_left hge] at ht
    rw [e7, e6, ht, extract_zero]
  rw [hsli, e2] at hker
  unfold Changes at hch
  rw [e2, e1] at hch
  obtain ⟨hb5, hch5⟩ := call_body h hf4 hso4 hsv5 hrsp5 hk hch
    (frame_D h (o := 168) (n := 24 * 16) (by native_decide))
  have ha5 := ha3.keep fun hlo hhi hw ↦ keep_fcall h hch5 (by rw [NativeRustcVm.length_wordBytes]; omega)
    (by native_decide) (.inl (by rw [NativeRustcVm.length_wordBytes]; omega))
    (keep_touch h hs4 (by rw [NativeRustcVm.length_wordBytes]; omega) (.inr (by omega)) hw)
  have hw4 := w_keep h hs4 (stk_w h fun _ hq ↦ touch_stk h (fun _ hj ↦ by omega) hq) (hd3 ▸ hw2)
  have hw5 := w_keep h hch5 (stk_w h fun _ hq ↦ hq.elim (fd_stk h (by native_decide)) (low_stk h)) hw4
  obtain ⟨hm24, hmem24, hat24⟩ := ok_tests b24 (by simp)
  refine guardFall h hb5 (infix_of b24_in_code (by simp [b24]) hp) exit_b24 hm24 hmem24
    (hp5.trans (by rw [Nat.add_assoc, b23_next])) ?_ fun st6 hp6 hb6 hd6 hm6 ↦ ?_
  · show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (reg st5.data .rax) 1#64) 0#64 = false
    rw [hr0]; native_decide
  exact .done _ ⟨hp6.trans (by rw [Nat.add_assoc, b24_next]),
    ⟨⟨hb6, hd6 ▸ hw5, hd6 ▸ ha5⟩, hd6 ▸ hker, by
      rw [atoms_eq (r := .rdx) hm6 hat24 (by simp)]
      change (reg st5.data .rdx).toNat = _
      rw [hrdx5, mu_size inst hge]; rfl⟩⟩

end

end NativeRustcVmX64.KeccakGkr.FirstClaim
