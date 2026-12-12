module

public import NativeRustcVmX64.KeccakGkr.FirstClaim.Keep
public import NativeRustcVmX64.KeccakGkr.FirstClaim.TailExec

namespace NativeRustcVmX64.KeccakGkr.FirstClaim

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.FirstClaim
open NativeRustcVm.Transcript (off off_zero Mapped.keeps)

@[expose] public section

/-- The instance kernel is in the frame and its size is in RDX. -/
structure MDone (m0 : MachineData) (inst outputWeights : Array EW) (st : MachineData) : Prop
    extends WDone m0 outputWeights st where
  mu : NativeRustcVm.EWsAt st.dmem (off (fbA m0) 104) (eqKernel (inst.extract 0 4)).toList
  rdx : (reg st .rdx).toNat = (eqKernel (inst.extract 0 4)).size
  rbx : reg st .rbx = reg m0 .rdx

end

public section

theorem mu_size (inst : Array EW) (h : 4 ≤ inst.size) :
    (eqKernel (inst.extract 0 4)).size = 16 := by
  rw [NativeVm.Math.Keccak.eqKernel_size, Array.size_extract, Nat.min_eq_left h]
  rfl

/-- The saved arguments occupy only the frame's offsets `[16, 72)`. -/
theorem ArgLocals.keep {m0 : MachineData} {d d' : DataMem} (h : ArgLocals m0 d)
    (hk : ∀ {o : Nat} {w : UInt64}, 16 ≤ o → o + 8 ≤ 72 →
      NativeRustcVm.WordAt d (off (fbA m0) o) w → NativeRustcVm.WordAt d' (off (fbA m0) o) w) :
    ArgLocals m0 d' :=
  ⟨hk (by decide) (by decide) h.out, hk (by decide) (by decide) h.seg,
    hk (by decide) (by decide) h.ip, hk (by decide) (by decide) h.ov,
    hk (by decide) (by decide) h.il, hk (by decide) (by decide) h.wp⟩

variable [Host] {inst segment outputWeights : Array EW} {m0 : MachineData} {k : Nat}

/-- The instance point's memory is outside the writable regions. -/
theorem inst_keep (h : PreOk inst segment outputWeights m0) {d : DataMem}
    (hs : NativeRustcVm.SameOutside m0.dmem d (Out m0)) :
    NativeRustcVm.EWsAt d (reg m0 .rsi) inst.toList := by
  have hn := nums h
  have := hn.i; have := hn.oi; have := hn.wi; have := hn.si; have := hn.r1
  have hl : (inst.toList.flatMap NativeRustcVm.ewBytes).length = 16 * inst.size := by
    rw [ews_len, Array.length_toList]
  exact keep_in h hs (by rw [hl]; omega) (by rw [hl]; omega) (by rw [hl]; omega)
    (by rw [hl]; omega) h.instAt

/-- `b17`–`b19`: zero the buffer and compute the kernel of the first four instance coordinates. -/
theorem mu (hp : Placed code k) (hpre : FirstClaimPre inst segment outputWeights m0)
    (heq : Spec (Labels.label NativeRustcVmX64.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b17Offset)) (hI : WDone m0 outputWeights st.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b20Offset) ∧
      MDone m0 inst outputWeights s'.data) st := by
  have h := preOk hpre
  have hn := nums h
  have hr1 := hn.r1
  have hi := hn.i
  have hsi := hn.si
  have hge := h.ge4
  have hfmap := frame_mapped h.st (F := 896) (by rw [stack_eq]; decide)
  have hwf := wf_body h hI.body.frame.kept (d := st.data) (vars := fun _ ↦ 0) (ret := 0)
  refine exec_at (infix_of b17_in_code (by simp [b17]) hp) exit_b17 hwf nofun hpc
    (match_callS hI.body.frame) fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hmid1, hwi1, hrbx1⟩ := ok_b17
  have hf1 := Frame.of_block hI.body.frame hwf hm1 hmid1 slots_le'
  have hs1 := sameOutside_touch hwf hm1 (r := 0) rfl (by decide) (within_spec hwi1)
  have hb1 := block_body h hI.body hf1 (by decide) hs1
  have ha1 := hI.args.keep fun hlo hhi hw ↦ keep_touch h hs1
    (by rw [NativeRustcVm.length_wordBytes]; omega) (by rw [NativeRustcVm.length_wordBytes]; omega) hw
  have hlen : (frameEnv m0 st.data 896 [(argA m0, 32)] (fun _ ↦ 0) 0).load 0 56 8 = reg m0 .rdx :=
    load_frame hI.args.il
  have hc1 : sizeTest.eval (frameEnv m0 st.data 896 [(argA m0, 32)] (fun _ ↦ 0) 0) = false := by
    show CmpOp.apply .ult .W64 (Env.load _ 0 56 8) 4#64 = false
    rw [hlen]
    simp [CmpOp.apply, BitVec.ult, ← h.sz, Nat.not_lt_of_ge hge]
  simp only [PcOk, hc1, Bool.false_eq_true, ite_false] at hpc1
  let hret := (Host.addrOf (k + b18Offset + b18.length)).toBitVec
  have hwf1 := wf_body h hb1.frame.kept (d := st1.data) (vars := fun _ ↦ 0) (ret := hret)
  refine exec_at (infix_of b18_in_code (by simp [b18]) hp) exit_b18 hwf1 (fun _ _ ↦ rfl)
    (hpc1.trans (by rw [Nat.add_assoc]; exact congrArg (fun j ↦ Host.addrOf (k + j)) b17_next))
    (match_callS hb1.frame) fun st2 hm2 hpc2 ↦ ?_
  obtain ⟨hmid2, hwi2, hrdi, hrsi, hrdx, hrcx, hat2⟩ := ok_b18
  have hf2 := Frame.of_block hb1.frame hwf1 hm2 hmid2 slots_le'
  have hs2 := sameOutside_touch hwf1 hm2 (r := 0) rfl (by decide) (within_spec hwi2)
  have hsp2 : rspOf st2.data = fbA m0 := by rw [hf2.sp, off_zero]
  have hso2 : NativeRustcVm.SameOutside m0.dmem st2.data.dmem (Out m0) := fun q hq ↦
    (hs2 q fun ht ↦ hq (touch_out h (fun _ hj ↦ by omega) ht)).trans (hb1.same q hq)
  have e7 : reg st2.data .rdi = reg m0 .rsi := (hm2.regs .rdi _ hrdi).trans (load_frame ha1.ip)
  have e6 : (reg st2.data .rsi).toNat = 4 := by rw [show reg st2.data .rsi = _ from hm2.regs .rsi _ hrsi]; rfl
  have e2 : reg st2.data .rdx = off (fbA m0) 104 := (hm2.regs .rdx _ hrdx).trans (eval_ptr0 104)
  have e1 : (reg st2.data .rcx).toNat = 16 := by rw [show reg st2.data .rcx = _ from hm2.regs .rcx _ hrcx]; rfl
  have hsb2 : (stackBelow st2.data eqKernelStack).toNat = (rspOf m0).toNat - 1152 := by
    have hek : eqKernelStack = 256 := rfl
    rw [stackBelow_callee hsp2 (by rw [hek]; omega), stackBelow_toNat (by rw [hek]; omega), hek]
  have hek : eqKernelStack = 256 := rfl
  have hf104 := fb_off h (j := 104) (by decide)
  have him : NativeRustcVm.Mapped m0.dmem (reg m0 .rsi) (16 * inst.size) :=
    rd_mapped h (r := ewsRegion (reg m0 .rsi) inst.size) List.mem_cons_self
  have hpre2 : EqKernelPre st2.data := by
    unfold EqKernelPre SliceOk Readable OffStack
    rw [e7, e2, e6, e1]
    refine ⟨stackOk_callee h.st hf2.kept hsp2 (by rw [stack_eq, hek]), by decide,
      ⟨⟨Mapped.keeps (fun i hi ↦ him i (by omega)) hf2.kept, by show _ + _ ≤ _; omega⟩, ?_⟩,
      ⟨⟨Mapped.keeps (mapped_off hfmap (by decide)) hf2.kept, by show _ + _ ≤ _; rw [hf104]; omega⟩,
        ?_⟩, ?_⟩
    · show _ ∨ _; rw [hsb2, hek]; omega
    · show _ ∨ _; rw [hf104, hsb2, hek]; omega
    · show _ ∨ _; rw [hf104]; omega
  refine call_then hpc2 heq hpre2 fun st3 hpc3 hrsp3 ⟨hpost, hch, hsv3⟩ ↦ ?_
  rw [e6, e1, ite_eq_left (by decide)] at hpost
  obtain ⟨hr0, hrdx3, hker⟩ := hpost
  have hsli : slice st2.data (reg st2.data .rdi) (reg st2.data .rsi) = inst.extract 0 4 := by
    unfold slice
    have ht := NativeRustcVm.ewsOf_of_ewsAt ((inst_keep h hso2).take 4)
    rw [List.length_take, Array.length_toList, Nat.min_eq_left hge] at ht
    rw [e7, e6, ht, extract_zero]
  rw [hsli, e2] at hker
  unfold Changes at hch
  rw [e2, e1, hek] at hch
  obtain ⟨hb3, hch3⟩ := call_body h hf2 hso2 hsv3 hrsp3 (s := 256) (by decide) hch
    (frame_D h (o := 104) (n := 16 * 16) (by decide))
  have ha3 : ArgLocals m0 st3.data.dmem := ha1.keep fun hlo hhi hw ↦
    keep_fcall h hch3 (by rw [NativeRustcVm.length_wordBytes]; omega) (by decide)
      (by rw [NativeRustcVm.length_wordBytes]; omega)
      (keep_touch h hs2 (by rw [NativeRustcVm.length_wordBytes]; omega)
        (by rw [NativeRustcVm.length_wordBytes]; omega) hw)
  have hwf3 := wf_body h hb3.frame.kept (d := st3.data) (vars := fun _ ↦ 0) (ret := 0)
  refine exec_at (infix_of b19_in_code (by simp [b19]) hp) exit_b19 hwf3 nofun
    (hpc3.trans (by rw [Nat.add_assoc]; exact congrArg (fun j ↦ Host.addrOf (k + j)) b18_next))
    (match_callS hb3.frame) fun st4 hm4 hpc4 ↦ ?_
  obtain ⟨hmid4, hmem4, hat4⟩ := ok_tailTest b19 (by simp)
  have hd4 := hm4.dmem_eq hwf3 hmem4
  have hb4 := hb3.of_mem (Frame.of_block hb3.frame hwf3 hm4 hmid4 slots_le') hd4
  have hc4 : muTest.eval (frameEnv m0 st3.data 896 [(argA m0, 32)] (fun _ ↦ 0) 0) = false := by
    show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (reg st3.data .rax) 1#64) 0#64 = false
    rw [hr0]; decide
  simp only [PcOk, hc4, Bool.false_eq_true, ite_false] at hpc4
  have hw1 := w_keep h hs1 (stk_w h fun _ hq ↦ touch_stk h (fun _ hj ↦ by omega) hq) hI.w
  have hw2 := w_keep h hs2 (stk_w h fun _ hq ↦ touch_stk h (fun _ hj ↦ by omega) hq) hw1
  have hw3 := w_keep h hch3 (stk_w h fun _ hq ↦ hq.elim (fd_stk h (by decide)) (low_stk h)) hw2
  refine .done _ ⟨hpc4.trans (by rw [Nat.add_assoc]; exact congrArg (fun j ↦ Host.addrOf (k + j)) b19_next),
    ⟨⟨hb4, hd4 ▸ hw3, hd4 ▸ ha3⟩, hd4 ▸ hker, ?_, ?_⟩⟩
  · have hdx : reg st4.data .rdx = reg st3.data .rdx := atoms_eq hm4 hat4 (by simp)
    rw [hdx, hrdx3, mu_size inst hge]; rfl
  · exact (atoms_eq hm4 hat4 (by simp)).trans ((hsv3.1 .rbx rfl).trans
      ((atoms_eq hm2 hat2 (by simp)).trans ((hm1.regs .rbx _ hrbx1).trans hlen)))

end

end NativeRustcVmX64.KeccakGkr.FirstClaim
