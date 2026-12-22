module

public import Bridge.NativeRustcVmArm.Code.Vm.EWMul.Names
public import NativeRustcVmArm.Arrays.EqKernel.Basic

/-! The exact ARM kernel's exit, round setup and pair update. -/

namespace NativeRustcVmArm.Arrays.EqKernel

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.EqKernel NativeVm.Model
open NativeRustcVm (ewsOf EWsAt EWAt WordAt half1)

public section

variable [Host] {k : Nat}

/-- The shared epilogue, for successful and short-output calls alike. -/
theorem finish (hp : Placed code k) {m0 : MachineData} (hpre : EqKernelPre m0)
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + b11Offset)) (hb : B m0 s.data)
    (hr : if 2 ^ np m0 ≤ len m0 then
      s.data.regs.X23 = 1 ∧ s.data.regs.X19.toNat = 2 ^ np m0 ∧
        EWsAt s.data.dmem (out m0) (K m0 (np m0)) else s.data.regs.X23 = 0) :
    Eventually (step1 Host.exe) (Post m0) s := by
  obtain ⟨hwf, hm⟩ := hb.exit_match hpre.1 (by native_decide) rfl
  refine exec_at (hb11 hp) run_b11 hwf hpc hm fun s' hm' hpc' ↦ .done _ ?_
  obtain ⟨hsaved, hx30, hdm⟩ := hb.saved hm' hwf
    (List.mem_map.mpr ⟨(40, .X30), by simp [slots], rfl⟩) (after_eq run_b11 ▸ b11_restores) rfl
  have e0 : s'.data.regs.X0 = s.data.regs.X23 := by
    apply UInt64.toBitVec_inj.mp
    exact hm'.regs .X0 _ rfl
  have e1 : s'.data.regs.X1 = s.data.regs.X19 := by
    apply UInt64.toBitVec_inj.mp
    exact hm'.regs .X1 _ rfl
  refine ⟨?_, ?_, fun p hp' ↦ by rw [hdm]; exact hb.same p hp', hsaved⟩
  · simp only [PcOk] at hpc'
    rw [hpc']
    simp only [retOf, hx30]
  · rw [e0, e1, hdm, ← K_np]
    exact hr

omit [Host] in
theorem scale24 (x : BitVec 64) : x * (24 : UInt64).toBitVec = BitVec.ofNat 64 (24 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, Nat.mul_comm]

/-- The capacity tests never truncate a round of an adequately sized output. -/
theorem round (hp : Placed code k) {m0 : MachineData}
    (hle : 2 ^ np m0 ≤ len m0) {i : Nat} {s : MachineState} (hpc : s.pc = Host.addrOf (k + b5Offset))
    (hI : OInv m0 i s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b8Offset) ∧ IInv m0 i 0 s'.data) s := by
  obtain ⟨hpos, hpow⟩ := pow_facts hle hI.lt
  have a20 : (s.data.regs.getXReg .X20).toBitVec.toNat = len m0 :=
    (congrArg UInt64.toNat hI.regs.capacity)
  have a27 : (s.data.regs.getXReg .X27).toBitVec.toNat = 2 ^ i := hI.regs.width
  refine exec_at (hb5 hp) run_b5 (Env.wf_nil _) hpc (match_nil _) fun s5 hm5 hpc5 ↦ ?_
  have bd5 := hI.body.of_block (match_nil _) hm5 (Env.wf_nil _) rfl (after_eq run_b5 ▸ b5_keeps)
  have hdm5 : s5.data.dmem = s.data.dmem := hm5.dmem_eq (Env.wf_nil _) rfl
  simp only [PcOk, b5_length, b5Length] at hpc5
  sym_simp at hpc5
  have hpc5 := (pc_cond hpc5).2 (by
    simp only [Env.ofMachine_regs, BitVec.ult_iff_lt, BitVec.lt_def, a20, a27]
    omega)
  have a8 : (s5.data.regs.getXReg .X8).toBitVec.toNat = len m0 - 2 ^ i := by
    have h := hm5.regs .X8 _ rfl
    sym_simp at h
    simp only [Env.ofMachine_regs] at h
    rw [h, BitVec.toNat_sub, a20, a27]
    omega
  have e5 (r : XReg) (hr : calleeSaved r = true) : s5.data.regs.getXReg r = s.data.regs.getXReg r := by
    cases r <;> first | contradiction | exact Match.reg_eq (match_nil _) hm5 rfl rfl
  refine exec_at (hb6 hp) run_b6 (Env.wf_nil _) hpc5 (match_nil _) fun s6 hm6 hpc6 ↦ ?_
  have bd6 := bd5.of_block (match_nil _) hm6 (Env.wf_nil _) rfl (after_eq run_b6 ▸ b6_keeps)
  have hdm6 : s6.data.dmem = s.data.dmem := (hm6.dmem_eq (Env.wf_nil _) rfl).trans hdm5
  simp only [PcOk, b6_length, b6Length] at hpc6
  sym_simp at hpc6
  have hpc6 := (pc_cond hpc6).2 (by
    simp only [Env.ofMachine_regs, beq_iff_eq]
    intro h
    have h' := congrArg BitVec.toNat h
    rw [e5 .X20 rfl, e5 .X27 rfl, a20, a27] at h'
    omega)
  have a28 : (s6.data.regs.getXReg .X28).toNat = 2 ^ i := by
    have h := hm6.regs .X28 _ rfl
    sym_simp at h
    simp only [Env.ofMachine_regs] at h
    have hc : (s5.data.regs.getXReg .X8).toBitVec.ult (s5.data.regs.getXReg .X27).toBitVec = false := by
      simp only [BitVec.ult, decide_eq_false_iff_not, a8, e5 .X27 rfl, a27]
      omega
    change (s6.data.regs.getXReg .X28).toBitVec.toNat = _
    rw [h]
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    rw [e5 .X27 rfl, a27]
  have e6 : ∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X25, .X26, .X27],
      s6.data.regs.getXReg r = s.data.regs.getXReg r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (Match.reg_eq (match_nil _) hm6 rfl rfl).trans (e5 _ rfl)
  have rg6 := hI.regs.keep e6
  refine exec_at (hb7 hp) run_b7 (Env.wf_nil _) hpc6 (match_nil _) fun s7 hm7 hpc7 ↦ ?_
  have bd7 := bd6.of_block (match_nil _) hm7 (Env.wf_nil _) rfl (after_eq run_b7 ▸ b7_keeps)
  have hdm7 : s7.data.dmem = s.data.dmem := (hm7.dmem_eq (Env.wf_nil _) rfl).trans hdm6
  have rg7 := rg6.keep (fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Match.reg_eq (match_nil _) hm7 rfl rfl)
  simp only [PcOk, b7_length, b7Length] at hpc7
  refine .done _ ⟨hpc7, bd7, hI.lt, hpos, rg7, ?_, ?_, ?_, ?_, ?_⟩
  · change (s7.data.regs.getXReg .X28).toNat = _
    simpa only [Nat.sub_zero] using (congrArg UInt64.toNat
      (Match.reg_eq (r := .X28) (match_nil _) hm7 rfl rfl)).trans a28
  · have h := hm7.regs .X24 _ rfl
    change (s7.data.regs.getXReg .X24).toBitVec = _
    simp only [Sym.eval, Env.ofMachine_regs] at h
    rw [h, show (s6.data.regs.getXReg .X21).toBitVec = out m0 from rg6.output]
    exact (BitVec.add_zero _).symm
  · have h := hm7.regs .X29 _ rfl
    sym_simp at h
    simp only [Env.ofMachine_regs] at h
    change (s7.data.regs.getXReg .X29).toBitVec = _
    rw [h, show s6.data.regs.getXReg .X26 = 24 from rg6.stride, scale24,
      show (s6.data.regs.getXReg .X27).toBitVec.toNat = 2 ^ i from rg6.width,
      show (s6.data.regs.getXReg .X21).toBitVec = out m0 from rg6.output, BitVec.add_comm, Nat.add_zero]
  · rw [NativeRustcVm.half1_zero, hdm7]; exact hI.ker
  · exact NativeRustcVm.ewsAt_nil _ _

omit [Host] in
private theorem mul_stack_base {m0 st : MachineData} (hb : B m0 st) (hS : StackOk m0 eqKernelStack) :
    (stackBelow st ewMulStack).toNat = m0.regs.SP.toBitVec.toNat - eqKernelStack := by
  have hs : eqKernelStack ≤ m0.regs.SP.toBitVec.toNat := hS.2.1
  have hf : 128 ≤ m0.regs.SP.toBitVec.toNat := by rw [eqKernelStack_eq] at hs; omega
  unfold stackBelow
  rw [hb.sp, toNat_sub_ofNat (show ewMulStack ≤ (fb m0).toNat by
    rw [toNat_sub_ofNat hf]
    change 592 ≤ _
    rw [eqKernelStack_eq] at hs
    omega), toNat_sub_ofNat hf, eqKernelStack_eq]
  change _ - 128 - 592 = _
  omega

omit [Host] in
private theorem elem_off_stack {m0 st : MachineData} (hb : B m0 st) (hS : StackOk m0 eqKernelStack)
    {a : BitVec 64} {n i : Nat} (hoff : OffStack m0 a (24 * n) eqKernelStack)
    (hn : NoWrap a (24 * n)) (hi : i < n) :
    OffStack st (a + BitVec.ofNat 64 (24 * i)) 24 ewMulStack := by
  unfold OffStack Apart at *
  rw [mul_stack_base hb hS]
  unfold stackBelow at hoff
  rw [toNat_sub_ofNat hS.2.1] at hoff
  change a.toNat + 24 * n ≤ 2 ^ 64 at hn
  rw [toNat_add_ofNat' (by omega)]
  rw [eqKernelStack_eq] at *
  have he : ewMulStack = 592 := rfl
  omega

omit [Host] in
private theorem call_writes {m0 st st' : MachineData} (hb : B m0 st) (hS : StackOk m0 eqKernelStack)
    (hx : st.regs.X0.toBitVec = tmp m0) (hpost : EWMulPost st st') {p : BitVec 64}
    (hp : ¬InRange (stackBelow m0 eqKernelStack) eqKernelStack p) :
    st'.dmem.get? p = st.dmem.get? p := by
  refine hpost.2.1 _ fun h ↦ hp (h.elim (fun h ↦ frame_to_stack hS (tmp_to_frame (hx ▸ h))) ?_)
  intro h
  unfold stackBelow at h
  rw [hb.sp] at h
  exact inRange_stack (F := 128) (by native_decide) hS.2.1 h

omit [Host] in
private theorem mul_body {m0 st st' : MachineData} (hb : B m0 st) (hS : StackOk m0 eqKernelStack)
    (hx : st.regs.X0.toBitVec = tmp m0) (hpost : EWMulPost st st') : B m0 st' := by
  obtain ⟨hvalue, hchange, hsave⟩ := hpost
  have hn : (fb m0).toNat + 128 ≤ 2 ^ 64 := (frame_ok hS (show 128 ≤ eqKernelStack by native_decide)).2.1
  refine ⟨hsave.2.1 ▸ hb.sp, ?_, ?_, ?_, fun p hp ↦ hsave.2.2 p (hb.kept p hp)⟩
  · intro p hp j hj
    have hj' : j < 8 := by simpa using hj
    rw [hchange _ ?_]
    · exact hb.frame p hp j hj
    · rw [hx, NativeRustcVm.addr_add]
      have hlo : 32 ≤ p.1 := (show ∀ q ∈ slots, 32 ≤ q.1 by native_decide) p hp
      have hhi := slots_le p hp
      refine fun h ↦ h.elim ?_ ?_
      · intro h
        change InRange (tmp m0) 24 (fb m0 + BitVec.ofNat 64 (p.1 + j)) at h
        rw [inRange_iff (show NoWrap (tmp m0) 24 by
          change (fb m0 + BitVec.ofNat 64 8).toNat + 24 ≤ 2 ^ 64
          rw [toNat_add_ofNat' (by omega)]; omega),
          show tmp m0 = fb m0 + BitVec.ofNat 64 8 from rfl,
          toNat_add_ofNat' (by omega), toNat_add_ofNat' (by omega)] at h
        omega
      · intro h
        unfold stackBelow at h
        rw [hb.sp] at h
        exact not_inRange_below (n := ewMulStack) (j := p.1 + j) (by change 592 + _ < _; omega) h
  · intro r hr hn
    exact absurd (all_slotted r hr) hn
  · intro p hp
    rw [call_writes hb hS hx ⟨hvalue, hchange, hsave⟩ (fun h ↦ hp (Or.inr h))]
    exact hb.same p hp

/-- The pair writes all three limbs of the product, and adds them to the low entry. -/
theorem pair (hp : Placed code k) (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {m0 : MachineData} (hpre : EqKernelPre m0) (hle : 2 ^ np m0 ≤ len m0) {i j : Nat}
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.EqKernel.b8Offset)) (hI : IInv m0 i j s.data) :
    Eventually (step1 Host.exe) (fun s' ↦
      (s'.pc = Host.addrOf (k + NativeRustcVmArm.Vm.EqKernel.b8Offset) ∧ IInv m0 i (j + 1) s'.data) ∨
      (s'.pc = Host.addrOf (k + NativeRustcVmArm.Vm.EqKernel.b10Offset) ∧ RInv m0 i s'.data)) s := by
  obtain ⟨hS, h64, ⟨⟨hmP, hnP⟩, hoP⟩, ⟨⟨hmO, hnO⟩, hoO⟩, hap⟩ := id hpre
  obtain ⟨hpos, hpow⟩ := pow_facts hle hI.lt
  have hjl := hI.jlt
  have hnO' : (out m0).toNat + 24 * len m0 ≤ 2 ^ 64 := hnO
  have hKlen : (K m0 i).length = 2 ^ i := length_K m0 (Nat.le_of_lt hI.lt)
  have hjK : j < (K m0 i).length := by omega
  have hjL : j < len m0 := by omega
  have hj2 : 2 ^ i + j < len m0 := by omega
  have lA : (((K m0 i).take j).map (· * (1 + rr m0 i))).length = j := by
    simp only [List.length_map, List.length_take]; omega
  have lB : (((K m0 i).take j).map (· * rr m0 i)).length = j := by
    simp only [List.length_map, List.length_take]; omega
  have hlo := hI.lo
  rw [NativeRustcVm.half1_split _ _ hjK, NativeRustcVm.ewsAt_append, NativeRustcVm.ewsAt_append,
    NativeRustcVm.ewsAt_singleton, lA, List.length_singleton, NativeRustcVm.addr_add] at hlo
  obtain ⟨hloA, hloB, hloC⟩ := hlo
  let lo := out m0 + BitVec.ofNat 64 (24 * j)
  let hi := out m0 + BitVec.ofNat 64 (24 * (2 ^ i + j))
  let a := pt m0 + BitVec.ofNat 64 (24 * i)
  refine exec_at (hb8 hp) run_b8 (Env.wf_nil _) hpc (match_nil _) fun s8 hm8 hpc8 ↦ ?_
  have bd8 := hI.body.of_block (match_nil _) hm8 (Env.wf_nil _) rfl (after_eq run_b8 ▸ b8_keeps)
  have hdm8 : s8.data.dmem = s.data.dmem := hm8.dmem_eq (Env.wf_nil _) rfl
  have x0 : s8.data.regs.X0.toBitVec = tmp m0 := by
    have h := hm8.regs .X0 _ rfl
    change (s8.data.regs.getXReg .X0).toBitVec = _
    rw [h]
    sym_simp
    change s.data.regs.SP.toBitVec + 8#64 = _
    rw [hI.body.sp]
  have x1 : s8.data.regs.X1.toBitVec = lo := (hm8.regs .X1 _ rfl).trans hI.low
  have x2 : s8.data.regs.X2.toBitVec = a := (hm8.regs .X2 _ rfl).trans hI.regs.coord
  have h128 : 128 ≤ eqKernelStack := by native_decide
  have ⟨hmF, hnF, heF⟩ := frame_ok hS h128
  change (fb m0).toNat + 128 ≤ 2 ^ 64 at hnF
  have hmTmp : ∀ {st : MachineData}, Kept m0.dmem st.dmem → Readable st (tmp m0) 24 := by
    intro st hk
    refine ⟨fun t ht ↦ hk _ ?_, ?_⟩
    · change (m0.dmem.get? (fb m0 + BitVec.ofNat 64 8 + BitVec.ofNat 64 t)).isSome = true
      rw [NativeRustcVm.addr_add]
      exact hmF _ (by omega)
    · show (fb m0 + BitVec.ofNat 64 8).toNat + 24 ≤ 2 ^ 64
      rw [toNat_add_ofNat' (by omega)]
      omega
  have hmulpre : EWMulPre s8.data := by
    refine ⟨bd8.stackOk hS (by native_decide) (by native_decide), ?_⟩
    rw [x0, x1, x2]
    refine ⟨hmTmp bd8.kept, ?_, elem_mapped ⟨hmO, hnO⟩ bd8.kept hjL,
      elem_off_stack bd8 hS hoO hnO hjL, elem_mapped ⟨hmP, hnP⟩ bd8.kept hI.lt,
      elem_off_stack bd8 hS hoP hnP hI.lt⟩
    unfold OffStack Apart
    rw [mul_stack_base bd8 hS]
    right
    show _ ≤ (fb m0 + BitVec.ofNat 64 8).toNat
    rw [toNat_add_ofNat' (by omega), heF]
    have hs : eqKernelStack ≤ m0.regs.SP.toBitVec.toNat := hS.2.1
    rw [eqKernelStack_eq] at *
    change _ - 720 + 592 ≤ _
    omega
  simp only [b8_length, b8Length] at hpc8
  refine call_then hpc8 hmul hmulpre fun s9 hpc9 hpost ↦ ?_
  have bd9 := mul_body bd8 hS x0 hpost
  have call_keep : ∀ p : BitVec 64, InRange (out m0) (24 * len m0) p →
      s9.data.dmem.get? p = s.data.dmem.get? p := by
    intro p hp
    rw [← hdm8]
    refine call_writes bd8 hS x0 hpost fun hs ↦ ?_
    rw [inRange_iff hnO] at hp
    rw [inRange_iff (stack_noWrap hS)] at hs
    unfold OffStack Apart at hoO
    omega
  have hR : EWAt s8.data.dmem a (rr m0 i) := by
    obtain ⟨hm, -⟩ := elem_mapped ⟨hmP, hnP⟩ bd8.kept hI.lt
    have he := elem_of_apart bd8.same hS hnP hoP hap hnO hI.lt
    rw [← rr_eq m0 hI.lt] at he
    rw [← he]
    exact NativeRustcVm.ewAt_of_mapped hm
  have hprod : EWAt s9.data.dmem (tmp m0) ((K m0 i)[j] * rr m0 i) := by
    have h := hpost.1 (K m0 i)[j] (rr m0 i) (by rw [x1, hdm8]; exact hloB) (by rwa [x2])
    rwa [x0] at h
  have e8 (r : XReg) (hr : calleeSaved r = true) : s9.data.regs.getXReg r = s.data.regs.getXReg r := by
    refine (hpost.2.2.1 r hr).trans ?_
    cases r <;> first | contradiction | exact Match.reg_eq (match_nil _) hm8 rfl rfl
  obtain ⟨hmLo, hnLo⟩ := elem_mapped ⟨hmO, hnO⟩ bd9.kept hjL
  obtain ⟨hmHi, hnHi⟩ := elem_mapped ⟨hmO, hnO⟩ bd9.kept hj2
  have hmFrame : Mapped s9.data.dmem (fb m0) 32 := fun t ht ↦ bd9.kept _ (hmF t (by omega))
  have apart_frame {n : Nat} (hn : n < len m0) : Apart (out m0 + BitVec.ofNat 64 (24 * n)) 24 (fb m0) 32 := by
    have hs : 720 ≤ m0.regs.SP.toBitVec.toNat := hS.2.1
    unfold Apart OffStack at *
    rw [toNat_add_ofNat' (by omega), heF]
    unfold Apart stackBelow at hoO
    rw [toNat_sub_ofNat hS.2.1, eqKernelStack_eq] at hoO
    change (out m0).toNat + 24 * len m0 ≤ m0.regs.SP.toBitVec.toNat - 720 ∨
      m0.regs.SP.toBitVec.toNat - 720 + 720 ≤ (out m0).toNat at hoO
    omega
  have apart_lo_hi : Apart lo 24 hi 24 := by
    unfold Apart lo hi
    rw [toNat_add_ofNat' (by omega), toNat_add_ofNat' (by omega)]
    omega
  let rs := [(lo, 24), (hi, 24), (fb m0, 32)]
  have hwf9 : (Env.ofMachine s9.data rs).WF := by
    refine Env.wf_of ⟨⟨hmLo, hnLo⟩, ⟨hmHi, hnHi⟩,
      ⟨hmFrame, show (fb m0).toNat + 32 ≤ 2 ^ 64 by omega⟩, trivial⟩ ?_
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons nofun .nil))
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact apart_lo_hi
      · exact apart_frame hjL
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst e
      exact apart_frame hj2
  have hm9 : Match (Env.ofMachine s9.data rs) pairS s9.data :=
    match_ofMachine ⟨rfl, nofun, rfl, nofun, rfl, fun _ ↦ frame_aligned hS h128 rfl, trivial⟩
      (by rw [hpost.2.2.2.1, bd8.sp]; exact (BitVec.add_zero _).symm)
      ⟨by
        change (s9.data.regs.getXReg .X24).toBitVec = lo + BitVec.ofInt 64 0
        rw [e8 .X24 rfl]
        exact hI.low.trans (BitVec.add_zero lo).symm,
       by
        change (s9.data.regs.getXReg .X29).toBitVec = hi + BitVec.ofInt 64 0
        rw [e8 .X29 rfl]
        exact hI.high.trans (BitVec.add_zero hi).symm, trivial⟩ trivial trivial trivial
  refine exec_at (hb9 hp) run_b9 hwf9 hpc9 hm9 fun s10 hm10 hpc10 ↦ ?_
  obtain ⟨hsp10, hw10, hw0a, hw0b, hw0c, hw1a, hw1b, hw1c⟩ := after_eq run_b9 ▸ b9_facts
  have hsame10 := BufEW.same_of_regions01 hm10 hwf9 hw10
  have keep : ∀ t, t < 24 * len m0 → (t < 24 * j ∨ 24 * j + 24 ≤ t) →
      (t < 24 * (2 ^ i + j) ∨ 24 * (2 ^ i + j) + 24 ≤ t) →
      s10.data.dmem.get? (out m0 + BitVec.ofNat 64 t) =
        s.data.dmem.get? (out m0 + BitVec.ofNat 64 t) := by
    intro t ht h0 h1
    rw [hsame10 _ (not_in_elem hnO' ht hjL h0) (not_in_elem hnO' ht hj2 h1), call_keep _ (inRange_add hnO ht)]
  have hsame : ∀ p, ¬InRange (out m0) (24 * len m0) p →
      s10.data.dmem.get? p = s9.data.dmem.get? p := fun p hp ↦
    hsame10 p (fun h ↦ hp (inRange_mono h (by omega))) (fun h ↦ hp (inRange_mono h (by omega)))
  have bd10 : B m0 s10.data := B.of_out hpre bd9 (Match.sp_eq hm9 hm10 hsp10) hsame (hm10.kept hwf9)
  have hlo9 : EWAt s9.data.dmem lo (K m0 i)[j] := by
    refine bytesAt_congr hloB fun t ht ↦ ?_
    exact call_keep _ (inRange_mono (c := 24 * j) (n := 24) (inRange_add hnLo ht) (by omega))
  obtain ⟨l0, l1, l2⟩ := NativeRustcVm.ewAt_iff.mp hlo9
  obtain ⟨p0, p1, p2⟩ := NativeRustcVm.ewAt_iff.mp hprod
  have g0 := load_word (rs := rs) (r := 0) (o := 0) rfl (by rw [add_ofNat_zero]; exact l0)
  have g1 := load_word (rs := rs) (r := 0) (o := 8) rfl l1
  have g2 := load_word (rs := rs) (r := 0) (o := 16) rfl l2
  have t0 := load_word (rs := rs) (r := 2) (o := 8) rfl p0
  have t1 := load_word (rs := rs) (r := 2) (o := 16) rfl (st := s9.data)
    (by change WordAt _ (fb m0 + BitVec.ofNat 64 (8 + 8)) _; rw [← NativeRustcVm.addr_add]; exact p1)
  have t2 := load_word (rs := rs) (r := 2) (o := 24) rfl (st := s9.data)
    (by change WordAt _ (fb m0 + BitVec.ofNat 64 (8 + 16)) _; rw [← NativeRustcVm.addr_add]; exact p2)
  have nB : EWAt s10.data.dmem lo ((K m0 i)[j] + (K m0 i)[j] * rr m0 i) := by
    rw [NativeRustcVm.ewAt_iff]
    have a0 := BufEW.wordAt_of_writeSym hm10 (r := 0) (o := 0) rfl (by native_decide) hw0a
    have a1 := BufEW.wordAt_of_writeSym hm10 (r := 0) (o := 8) rfl (by native_decide) hw0b
    have a2 := BufEW.wordAt_of_writeSym hm10 (r := 0) (o := 16) rfl (by native_decide) hw0c
    simp only [Sym.eval, g0, g1, g2, t0, t1, t2, BinOp.apply, Sym.low_W64, Sym.ext_W64, add_ofNat_zero] at a0 a1 a2
    have xorWord (x y : UInt64) : UInt64.ofBitVec (x.toBitVec ^^^ y.toBitVec) = y ^^^ x := by
      rw [BitVec.xor_comm]
      rfl
    rw [xorWord] at a0 a1 a2
    exact ⟨a0, a1, a2⟩
  have nH : EWAt s10.data.dmem hi ((K m0 i)[j] * rr m0 i) := by
    rw [NativeRustcVm.ewAt_iff]
    have a0 := BufEW.wordAt_of_writeSym hm10 (r := 1) (o := 0) rfl (by native_decide) hw1a
    have a1 := BufEW.wordAt_of_writeSym hm10 (r := 1) (o := 8) rfl (by native_decide) hw1b
    have a2 := BufEW.wordAt_of_writeSym hm10 (r := 1) (o := 16) rfl (by native_decide) hw1c
    simp only [Sym.eval, t0, t1, t2, UInt64.ofBitVec_toBitVec, add_ofNat_zero] at a0 a1 a2
    exact ⟨a0, a1, a2⟩
  have nlo : EWsAt s10.data.dmem (out m0) (half1 (K m0 i) (rr m0 i) (j + 1)) := by
    rw [NativeRustcVm.half1_succ_split _ _ hjK, NativeRustcVm.ewsAt_append,
      NativeRustcVm.ewsAt_append, NativeRustcVm.ewsAt_singleton, lA, List.length_singleton,
      NativeRustcVm.addr_add]
    refine ⟨?_, nB, ?_⟩
    · have h := ewsAt_keep (c := 0) (d' := s10.data.dmem) (by rw [add_ofNat_zero]; exact hloA)
        fun t _ ht ↦ by
          rw [lA] at ht
          exact keep t (by omega) (Or.inl (by omega)) (Or.inl (by omega))
      rwa [add_ofNat_zero] at h
    · refine ewsAt_keep hloC fun t h1 h2 ↦ ?_
      rw [List.length_drop, hKlen] at h2
      exact keep t (by omega) (Or.inr (by omega)) (Or.inl (by omega))
  have nhi : EWsAt s10.data.dmem (out m0 + BitVec.ofNat 64 (24 * 2 ^ i))
      (((K m0 i).take (j + 1)).map (· * rr m0 i)) := by
    rw [NativeRustcVm.half2_succ _ _ hjK, NativeRustcVm.ewsAt_append, NativeRustcVm.ewsAt_singleton,
      lB, NativeRustcVm.addr_add, show 24 * 2 ^ i + 24 * j = 24 * (2 ^ i + j) by omega]
    refine ⟨ewsAt_keep hI.hi fun t h1 h2 ↦ ?_, nH⟩
    rw [lB] at h2
    exact keep t (by omega) (Or.inr (by omega)) (Or.inl (by omega))
  have rg10 := hI.regs.keep (fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (Match.reg_eq hm9 hm10 rfl rfl).trans (e8 _ rfl))
  have count9 : (s9.data.regs.getXReg .X28).toBitVec.toNat = 2 ^ i - j := by
    rw [e8 .X28 rfl]; exact hI.count
  simp only [PcOk, b9_length, b9Length] at hpc10
  sym_simp at hpc10
  have hpc10' := pc_ne hpc10
  by_cases hlast : j + 1 = 2 ^ i
  · have hpc := hpc10'.2 (by
      show (s9.data.regs.getXReg .X28).toBitVec = 1#64
      apply BitVec.eq_of_toNat_eq
      rw [count9]
      simp only [BitVec.toNat_ofNat]
      omega)
    refine .done _ (Or.inr ⟨hpc, bd10, hI.lt, rg10, ?_⟩)
    have e1 : j + 1 = (K m0 i).length := by omega
    rw [e1, NativeRustcVm.half1_len] at nlo
    rw [e1, List.take_of_length_le (Nat.le_refl _)] at nhi
    rw [K_succ m0 hI.lt, NativeRustcVm.ewsAt_append, List.length_map, hKlen]
    exact ⟨nlo, nhi⟩
  · have hpc := hpc10'.1 (fun h ↦ by
      have h' := congrArg BitVec.toNat h
      change (s9.data.regs.getXReg .X28).toBitVec.toNat = _ at h'
      rw [count9] at h'
      simp only [BitVec.toNat_ofNat] at h'
      omega)
    refine .done _ (Or.inl ⟨hpc.trans (lbl_8 hp), bd10, hI.lt, by omega, rg10, ?_, ?_, ?_, nlo, nhi⟩)
    · have h := hm10.regs .X28 _ rfl
      sym_simp at h
      simp only [Env.ofMachine_regs] at h
      change (s10.data.regs.getXReg .X28).toBitVec.toNat = _
      rw [h, BitVec.toNat_sub, count9, BitVec.toNat_ofNat]
      omega
    · have h := hm10.regs .X24 _ rfl
      change (s10.data.regs.getXReg .X24).toBitVec = _
      change _ = lo + BitVec.ofNat 64 24 at h
      rw [h, NativeRustcVm.addr_add]
      congr 2
    · have h := hm10.regs .X29 _ rfl
      change (s10.data.regs.getXReg .X29).toBitVec = _
      change _ = hi + BitVec.ofNat 64 24 at h
      rw [h, NativeRustcVm.addr_add]
      congr 2

/-- **A round's pairs**: from `.LEqKernel_8` with no pair done to the round done. -/
theorem inner (hp : Placed code k) (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {m0 : MachineData} (hpre : EqKernelPre m0) (hle : 2 ^ np m0 ≤ len m0) {i : Nat}
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.EqKernel.b8Offset)) (hI : IInv m0 i 0 s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + NativeRustcVmArm.Vm.EqKernel.b10Offset) ∧ RInv m0 i s'.data) s :=
  Sym.loop (fun n s ↦ s.pc = Host.addrOf (k + NativeRustcVmArm.Vm.EqKernel.b8Offset) ∧ ∃ j, 2 ^ i - j = n ∧ IInv m0 i j s.data)
    (fun _ _ ⟨hpc, j, hn, hI⟩ ↦ Eventually.mono (pair hp hmul hpre hle hpc hI) fun s' h ↦ by
      rcases h with ⟨hpc', hI'⟩ | h
      · exact Or.inr ⟨2 ^ i - (j + 1), by have := hI'.jlt; omega, hpc', j + 1, rfl, hI'⟩
      · exact Or.inl h)
    ⟨hpc, 0, rfl, hI⟩

end

end NativeRustcVmArm.Arrays.EqKernel
