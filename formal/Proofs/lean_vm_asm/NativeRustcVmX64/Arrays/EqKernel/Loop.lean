module

public import NativeRustcVmX64.Arrays.EqKernel.Basic
public import Bridge.NativeRustcVmX64.Code.Vm.EWMul.Names

namespace NativeRustcVmX64.Arrays.EqKernel

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.EqKernel NativeVm.Model
  NativeRustcVmX64.Field
open NativeRustcVm (ewsOf ewOf EWsAt EWAt WordAt half1)

set_option linter.concreteInstances false

public section

section
variable [Labels] {env : Env}

theorem eval_cmp_ult (a b : Sym) :
    (SBool.cmp .ult .W64 a b).eval env = decide ((a.eval env).toNat < (b.eval env).toNat) := by
  simp only [SBool.eval, CmpOp.apply, low_W64]
  rfl

private theorem eval_sub (a b : Sym) : (Sym.bin .sub .W64 a b).eval env = a.eval env - b.eval env := by
  simp [Sym.eval, BinOp.apply]

end

private theorem add24 (a : BitVec 64) (i : Nat) :
    BitVec.ofNat 64 24 + (a + BitVec.ofNat 64 (24 * i)) = a + BitVec.ofNat 64 (24 * (i + 1)) := by
  rw [BitVec.add_comm, addr_add, show 24 * i + 24 = 24 * (i + 1) by omega]

private theorem mul8 (x : BitVec 64) : x * 8#64 = x <<< 3 := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]; rfl

private theorem sub_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_sub_of_le, toNat_ofNat_lt ha, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
  rw [toNat_ofNat_lt ha, toNat_ofNat_lt (by omega)]
  exact hb

/-- `EWsAt` in `out` kept where memory is unchanged. -/
private theorem ewsAt_keep {d d' : DataMem} {O : BitVec 64} {c : Nat} {xs : List EW}
    (h : EWsAt d (O + BitVec.ofNat 64 c) xs)
    (he : ∀ t, c ≤ t → t < c + 24 * xs.length →
      d'.get? (O + BitVec.ofNat 64 t) = d.get? (O + BitVec.ofNat 64 t)) :
    EWsAt d' (O + BitVec.ofNat 64 c) xs :=
  ewsAt_congr h fun t ht ↦ by rw [addr_add]; exact he _ (by omega) (by omega)

variable [Host] {k : Nat}

/-- The guarded setup computes `min(|out| - 2^i, 2^i) = 2^i` and the two output offsets. -/
theorem start (hp : Placed code k) {m0 : MachineData} (hpre : EqKernelPre m0)
    (hle : 2 ^ np m0 ≤ len m0) {i : Nat} {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + b6Offset)) (hI : OInv m0 i s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b9Offset) ∧ IInv m0 i 0 s'.data) s := by
  obtain ⟨hpos, hpow⟩ := pow_facts hle hI.lt
  have hL : (NativeRustcX64.reg m0 .rcx).toNat = len m0 := rfl
  have hlen : len m0 < 2 ^ 64 := (reg m0 .rcx).isLt
  have hi64 : 2 ^ i < 2 ^ 64 := by omega
  have hS := hpre.1
  have h112 : 112 ≤ eqKernelStack := by native_decide
  refine exec_at (hb6 hp) run_b6 (Env.wf_nil _) (by intro l h; cases h) hpc (match_nil _)
    fun s6 hm6 hpc6 ↦ ?_
  obtain ⟨hk6, hr156⟩ := after_eq run_b6 ▸ b6_facts
  obtain ⟨bd6, hdm6, e6⟩ := B.of_regs hpre hI.body hm6 hk6
  have hr86 := (e6 .r8 (by simp)).trans hI.r8
  have hr146 := (e6 .r14 (by simp)).trans hI.r14
  simp only [PcOk, NativeRustcVmX64.Vm.EqKernel.b6_length] at hpc6
  rw [eval_cmp_ult, eval_reg, eval_reg] at hpc6
  change s6.pc = (if decide ((reg s.data .r8).toNat < (reg s.data .r14).toNat) = true then _ else _) at hpc6
  rw [hI.r8, hI.r14, toNat_ofNat_lt hi64, hL] at hpc6
  have hpc6 := (pc_cond hpc6).2 (by simp; omega)
  have hr156' : reg s6.data .r15 = BitVec.ofNat 64 (len m0 - 2 ^ i) := by
    rw [show reg s6.data .r15 = _ from hm6.regs .r15 _ hr156, eval_sub, eval_reg, eval_reg]
    change reg s.data .r8 - reg s.data .r14 = _
    have hword : NativeRustcX64.reg m0 .rcx = BitVec.ofNat 64 (len m0) := by
      rw [← hL, BitVec.ofNat_toNat]; rfl
    rw [hI.r8, hI.r14, hword, sub_ofNat hlen (by omega)]
  refine exec_at (hb7 hp) run_b7 (Env.wf_nil _) (by intro l h; cases h) hpc6 (match_nil _)
    fun s7 hm7 hpc7 ↦ ?_
  obtain ⟨hk7, hr157⟩ := after_eq run_b7 ▸ b7_facts
  obtain ⟨bd7, hdm7, e7⟩ := B.of_regs hpre bd6 hm7 hk7
  have hr157' : reg s7.data .r15 = BitVec.ofNat 64 (2 ^ i) := by
    have hc : ¬ (len m0 - 2 ^ i < 2 ^ i) := by omega
    rw [show reg s7.data .r15 = _ from hm7.regs .r15 _ hr157]
    simp only [Sym.eval, eval_cmp_ult, eval_not]
    change (if (!decide ((reg s6.data .r15).toNat < (reg s6.data .r14).toNat)) = true
      then reg s6.data .r14 else reg s6.data .r15) = _
    rw [hr156', hr146, toNat_ofNat_lt (by omega), toNat_ofNat_lt hi64, decide_eq_false hc]
    rfl
  simp only [PcOk, NativeRustcVmX64.Vm.EqKernel.b7_length] at hpc7
  rw [eval_cmp_eq, eval_reg, eval_reg] at hpc7
  change s7.pc = (if (reg s6.data .r8 == reg s6.data .r14) = true then _ else _) at hpc7
  rw [hr86, hr146, beq_ofNat _ hi64, hL] at hpc7
  have hpc7 := (pc_cond hpc7).2 (by simp; omega)
  have hwf8 := bd7.wf (vars := fun _ ↦ 0) (ret := 0) hS h112
  refine exec_at (hb8 hp) run_b8 hwf8 (by intro l h; cases h) hpc7 bd7.mid_match
    fun s8 hm8 hpc8 ↦ .done _ ?_
  obtain ⟨hk8, hbx8, h128⟩ := after_eq run_b8 ▸ b8_facts
  obtain ⟨hk8r, hk8m⟩ := Bool.and_eq_true_iff.mp hk8
  have bd8 := bd7.of_block bd7.mid_match hm8 hwf8 rfl (by
    rw [freeRegs_slots, ← after_eq run_b8]; native_decide)
  have hdm8 : s8.data.dmem = s7.data.dmem := hm8.dmem_eq hwf8 (List.isEmpty_iff.mp hk8m)
  have e8 := regs_eq_of bd7.mid_match hm8 hk8r
  have hl7 : Loc m0 s7.data.dmem := by rw [hdm7, hdm6]; exact hI.loc
  have hr147 := (e7 .r14 (by simp)).trans hr146
  refine ⟨hpc8, ⟨⟨bd8, by rw [hdm8]; exact hl7, hI.lt, ?_, ?_, ?_⟩,
    hpos, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (e8 .rbp (by simp)).trans ((e7 .rbp (by simp)).trans ((e6 .rbp (by simp)).trans hI.rbp))
  · exact (e8 .r13 (by simp)).trans ((e7 .r13 (by simp)).trans ((e6 .r13 (by simp)).trans hI.r13))
  · exact (e8 .r14 (by simp)).trans hr147
  · rw [show reg s8.data .rbx = _ from hm8.regs .rbx _ hbx8, halfBytes,
      eval_add, eval_mul, eval_mul, eval_mul, eval_reg, eval_lit, eval_lit]
    change (reg s7.data .r14 * 8#64) + (reg s7.data .r14 * 8#64) * 2#64 = _
    rw [mul8, ewBytesOffset, hr147, toNat_ofNat_lt hi64]
  · rw [show reg s8.data .r12 = _ from (hm8.regs .r12 _ h128).trans (load_fw hl7.outw)]
    simp
  · simpa using (e8 .r15 (by simp)).trans hr157'
  · rw [NativeRustcVm.half1_zero, hdm8, hdm7, hdm6]; exact hI.ker
  · simp only [List.take_zero, List.map_nil]; exact NativeRustcVm.ewsAt_nil _ _

/-- One pair: multiply into the stack slot at offset 40, copy to the upper half, and XOR into
 the lower half. -/
theorem pair (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {m0 : MachineData} (hpre : EqKernelPre m0) (hle : 2 ^ np m0 ≤ len m0) {i j : Nat}
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + b9Offset)) (hI : IInv m0 i j s.data) :
    Eventually (step1 Host.exe) (fun s' ↦
      (s'.pc = Host.addrOf (k + b9Offset) ∧ IInv m0 i (j + 1) s'.data) ∨
      (s'.pc = Host.addrOf (k + b11Offset) ∧ RInv m0 i s'.data)) s := by
  have hpre' := hpre
  obtain ⟨hS, h64, hP, hO, hap⟩ := hpre
  obtain ⟨hpos, hpow⟩ := pow_facts hle hI.lt
  have hjl := hI.jlt
  have hnO : NoWrap (out m0) (24 * len m0) := hO.1.2
  have hnO' : (out m0).toNat + 24 * len m0 ≤ 2 ^ 64 := hnO
  have hlen : len m0 < 2 ^ 64 := (reg m0 .rcx).isLt
  have h112 : 112 ≤ eqKernelStack := by native_decide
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
    NativeRustcVm.ewsAt_singleton, lA, List.length_singleton, addr_add] at hlo
  obtain ⟨hloA, hloB, hloC⟩ := hlo
  let A := out m0 + BitVec.ofNat 64 (24 * j)
  let U := pt m0 + BitVec.ofNat 64 (24 * i)
  let D := out m0 + BitVec.ofNat 64 (24 * (2 ^ i + j))
  let ret := (Host.addrOf (k + b10Offset)).toBitVec
  have hwf9 := hI.body.wf (vars := fun _ ↦ 0) (ret := ret) hS h112
  refine exec_at (hb9 hp) run_b9 hwf9 (fun _ _ ↦ rfl) hpc hI.body.mid_match fun s9 hm9 hpc9 ↦ ?_
  obtain ⟨hsp9, hw9, hdi9, hsi9, hdx9, hk9⟩ := after_eq run_b9 ▸ b9_facts
  have e9 := regs_eq_of hI.body.mid_match hm9 hk9
  have dst9 : reg s9.data .rdi = fb m0 + BitVec.ofNat 64 40 := (hm9.regs .rdi _ hdi9).trans hI.rbp
  have lhs9 : reg s9.data .rsi = A := (hm9.regs .rsi _ hsi9).trans hI.r12
  have rhs9 : reg s9.data .rdx = U := (hm9.regs .rdx _ hdx9).trans hI.r13
  have sp9 : rspOf s9.data = fb m0 := by
    rw [show rspOf s9.data = _ from hm9.regs .rsp _ hsp9]
    simp [Sym.eval]
  have hnF : (fb m0).toNat + 120 ≤ 2 ^ 64 := frame_noWrap (stackOk_mono hS h112)
  have hdeep : ∀ p, InRange (stackBelow s9.data ewMulStack) ewMulStack p →
      InRange (stackBelow m0 eqKernelStack) eqKernelStack p := by
    intro p hp'
    unfold stackBelow at hp'
    rw [sp9] at hp'
    exact inRange_stack (n := ewMulStack) (k := 0) hS.1 (by rfl) (by native_decide) (by simpa using hp')
  have push_write : ∀ p, Written (frameEnv m0 s.data 112 (fun _ ↦ 0) ret)
      (after b9 (midS 112)) p → InRange (fb m0) 8 p :=
    fun _ h ↦ written_region0 rfl hwf9 (by native_decide) hw9 h
  have push_stack : ∀ p, InRange (fb m0) 8 p → InRange (stackBelow m0 eqKernelStack) eqKernelStack p :=
    fun _ h ↦ inRange_stack (F := 112) (n := 0) (k := 8) hS.1 h112 (by native_decide) (by simpa using h)
  have same9 : Changes m0 s9.data eqKernelStack (out m0) (24 * len m0) := by
    intro p hp'
    rw [hm9.get?_mem0 hwf9 (fun h ↦ hp' (Or.inr (push_stack _ (push_write _ (after_eq run_b9 ▸ h)))))]
    exact hI.body.same p hp'
  have hnS : NoWrap (stackBelow m0 eqKernelStack) eqKernelStack := by
    have hsNat := hS.1
    unfold NoWrap; rw [stackBelow_toNat hsNat]; have := (rspOf m0).isLt; omega
  have out_not_stack : ∀ t < 24 * len m0,
      ¬InRange (stackBelow m0 eqKernelStack) eqKernelStack (out m0 + BitVec.ofNat 64 t) :=
    fun _ ht ↦ not_inRange_of_apart (apart_mono hO.2 (Nat.le_add_right _ 8)) hnO hnS ht
  have lhs_val : ewOf s9.data.dmem A = (K m0 i)[j] := by
    rw [← NativeRustcVm.ewOf_of_ewAt hloB]
    apply NativeRustcVm.ewOf_congr
    intro t ht
    rw [show A + BitVec.ofNat 64 t = out m0 + BitVec.ofNat 64 (24 * j + t) from addr_add ..]
    exact hm9.get?_mem0 hwf9 fun h ↦ out_not_stack _ (by omega)
      (push_stack _ (written_region0 rfl hwf9 (by native_decide) hw9 h))
  have rhs_val : ewOf s9.data.dmem U = rr m0 i :=
    (elem_of_apart same9 hS hP.1.2 hP.2 hap hnO hI.lt).trans (rr_eq m0 hI.lt).symm
  refine Body.callEW (C := ewMulStack) (L := 64) hmul hI.body hS (by rfl) (by native_decide)
    (by native_decide) slots_ok hwf9 hI.body.mid_match hm9 hpc9 (keepsRegs_free _ _) hsp9
    (fun w h ↦ ⟨(hw9 w h).1, by have := (hw9 w h).2; omega⟩) ?_ ?_
    (fun _ h ↦ frame_not_out hpre' h) fun s10 hpc10 bd10 hprod hsv hout ↦ ?_
  · intro hs hk hc
    refine ⟨hc, ?_, ?_, ?_⟩
    · rw [dst9]; exact ewArgOk_local hS (by rfl) (by native_decide) (by native_decide) hs hk
    · rw [lhs9]; exact ewArgOk_offStack hS (by rfl) (by native_decide) hs hk
        (elem_mapped hO.1 (fun _ h ↦ h) hjL) (elem_offStack hO.1 hO.2 hjL)
    · rw [rhs9]; exact ewArgOk_offStack hS (by rfl) (by native_decide) hs hk
        (elem_mapped hP.1 (fun _ h ↦ h) hI.lt) (elem_offStack hP.1 hP.2 hI.lt)
  · intro p hp'
    rw [dst9] at hp'
    exact Or.inl (inRange_sub (show NoWrap (fb m0) 64 by unfold NoWrap; omega) (by native_decide) hp')
  rw [dst9, lhs9, rhs9, lhs_val, rhs_val] at hprod
  have q : ∀ r ∈ calleeRegs, reg s10.data r = reg s.data r :=
    fun r hr ↦ (hsv.1 r (by cases r <;> simp_all [calleeRegs, calleeSaved])).trans (e9 r hr)
  have out10 : ∀ t < 24 * len m0, s10.data.dmem.get? (out m0 + BitVec.ofNat 64 t) =
      s.data.dmem.get? (out m0 + BitVec.ofNat 64 t) := by
    intro t ht
    rw [hout _ (fun h ↦ h.elim (fun h' ↦ ?_) (fun h' ↦ out_not_stack t ht (hdeep _ h')))]
    · exact hm9.get?_mem0 hwf9 fun h' ↦ out_not_stack t ht
        (push_stack _ (written_region0 rfl hwf9 (by native_decide) hw9 h'))
    · rw [dst9] at h'
      exact (not_inRange_of_apart (apart_symm (offStack_apart_frame hS h112 hO.2)) hnO hnF ht)
        (inRange_sub hnF (by native_decide) h')
  have frame10 : ∀ t, 8 ≤ t → t < 40 → s10.data.dmem.get? (fb m0 + BitVec.ofNat 64 t) =
      s.data.dmem.get? (fb m0 + BitVec.ofNat 64 t) := by
    intro t ht ht'
    rw [hout _ (fun h ↦ h.elim (fun h' ↦ ?_) (fun h' ↦ ?_))]
    · exact frame_above hm9 hwf9 hw9 t ht (by omega)
    · rw [dst9, Sym.inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
        toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at h'
      omega
    · have hsmall := (callStackOk hS (show 112 + ewMulStack ≤ eqKernelStack by rfl)
          (by native_decide) sp9 (fun p h ↦ hm9.kept hwf9 p (hI.body.kept p h))).1
      rw [sp9] at hsmall
      unfold stackBelow at h'
      rw [sp9] at h'
      exact not_inRange_below hsmall (by omega) h'
  let env := Env.ofMachine s10.data [(fb m0, 120), (A, 24), (D, 24)]
  have hwf10 : env.WF := by
    refine Env.wf_of ⟨⟨fun t ht ↦ bd10.kept _ ((stackOk_mono hS h112).2.2 t ht), hnF⟩,
      elem_mapped hO.1 bd10.kept hjL, elem_mapped hO.1 bd10.kept hj2, trivial⟩ ?_
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons nofun .nil))
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact elem_apart_frame hS h112 hO.1 hO.2 hjL
      · exact elem_apart_frame hS h112 hO.1 hO.2 hj2
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst he
      show Apart A 24 D 24
      unfold A D Apart
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
      omega
  have hm10 : Match env storeS s10.data := by
    refine match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨bd10.rsp, trivial⟩ trivial trivial ⟨?_, ?_, trivial⟩
    · change reg s10.data .r12 = A + 0#64
      rw [q .r12 (by simp [calleeRegs]), hI.r12, BitVec.add_zero]
    · change reg s10.data .r12 + reg s10.data .rbx = D + 0#64
      rw [q .r12 (by simp [calleeRegs]), q .rbx (by simp [calleeRegs]), hI.r12, hI.rbx,
        BitVec.add_zero, addr_add]
      exact addr_eq (by omega)
  refine exec_at (hb10 hp) run_b10 hwf10 (by intro l h; cases h) hpc10 hm10 fun s11 hm11 hpc11 ↦ ?_
  obtain ⟨hk10, h1210, h1510, hw10, hw1a, hw1b, hw1c, hw2a, hw2b, hw2c⟩ := after_eq run_b10 ▸ b10_facts
  have e10 := regs_eq_of hm10 hm11 hk10
  have hsame10 := same12 hm11 hwf10 hw10
  have hsame : ∀ p, ¬InRange (out m0) (24 * len m0) p → s11.data.dmem.get? p = s10.data.dmem.get? p :=
    fun p hp' ↦ hsame10 p (fun h ↦ hp' (in_out hnO hjL h)) (fun h ↦ hp' (in_out hnO hj2 h))
  have bd11 := B.of_out hpre' bd10 (e10 .rsp (by simp)) hsame (hm11.kept hwf10)
  have loc11 : Loc m0 s11.data.dmem := hI.loc.congr fun t h1 h2 ↦ by
    rw [hsame _ (frame_not_out hpre' (by omega)), frame10 t h1 h2]
  have keep : ∀ t, t < 24 * len m0 → (t < 24 * j ∨ 24 * j + 24 ≤ t) →
      (t < 24 * (2 ^ i + j) ∨ 24 * (2 ^ i + j) + 24 ≤ t) →
      s11.data.dmem.get? (out m0 + BitVec.ofNat 64 t) = s.data.dmem.get? (out m0 + BitVec.ofNat 64 t) := by
    intro t ht h0 h1
    rw [hsame10 _ (not_in_elem hnO' ht hjL h0) (not_in_elem hnO' ht hj2 h1), out10 t ht]
  have hpval : ewArg (env.load 0 40 8) (env.load 0 48 8) (env.load 0 56 8) = (K m0 i)[j] * rr m0 i := by
    rw [← ewOf_loads env 0 40]
    exact NativeRustcVm.ewOf_of_ewAt hprod
  have hAval : ewArg (env.load 1 0 8) (env.load 1 8 8) (env.load 1 16 8) = (K m0 i)[j] := by
    rw [← ewOf_loads env 1 0, add_ofNat_zero, ← NativeRustcVm.ewOf_of_ewAt hloB]
    apply NativeRustcVm.ewOf_congr
    intro t ht
    change s10.data.dmem.get? (A + BitVec.ofNat 64 t) = s.data.dmem.get? (A + BitVec.ofNat 64 t)
    rw [show A + BitVec.ofNat 64 t = out m0 + BitVec.ofNat 64 (24 * j + t) from addr_add ..]
    exact out10 _ (by omega)
  have nB : EWAt s11.data.dmem A ((K m0 i)[j] + (K m0 i)[j] * rr m0 i) := by
    have a := ewAt_of_writes hm11 (r := 1) (o := 0) rfl (by native_decide) hw1a hw1b hw1c
    simpa only [add_ofNat_zero, eval_xor, eval_load, ewArg_xor, hAval, hpval] using a
  have nH : EWAt s11.data.dmem D ((K m0 i)[j] * rr m0 i) := by
    have a := ewAt_of_writes hm11 (r := 2) (o := 0) rfl (by native_decide) hw2a hw2b hw2c
    simpa only [add_ofNat_zero, eval_load, hpval] using a
  have nlo : EWsAt s11.data.dmem (out m0) (half1 (K m0 i) (rr m0 i) (j + 1)) := by
    rw [NativeRustcVm.half1_succ_split _ _ hjK, NativeRustcVm.ewsAt_append,
      NativeRustcVm.ewsAt_append, NativeRustcVm.ewsAt_singleton, lA, List.length_singleton, addr_add]
    refine ⟨?_, nB, ?_⟩
    · exact ewsAt_congr hloA fun t ht ↦ by
        rw [lA] at ht
        exact keep t (by omega) (Or.inl (by omega)) (Or.inl (by omega))
    · refine ewsAt_keep hloC fun t h1 h2 ↦ ?_
      rw [List.length_drop, hKlen] at h2
      exact keep t (by omega) (Or.inr (by omega)) (Or.inl (by omega))
  have nhi : EWsAt s11.data.dmem (out m0 + BitVec.ofNat 64 (24 * 2 ^ i))
      (((K m0 i).take (j + 1)).map (· * rr m0 i)) := by
    rw [NativeRustcVm.half2_succ _ _ hjK, NativeRustcVm.ewsAt_append, NativeRustcVm.ewsAt_singleton,
      lB, addr_add, show 24 * 2 ^ i + 24 * j = 24 * (2 ^ i + j) by omega]
    refine ⟨ewsAt_keep hI.hi fun t h1 h2 ↦ ?_, nH⟩
    rw [lB] at h2
    exact keep t (by omega) (Or.inr (by omega)) (Or.inl (by omega))
  have nr : remaining.eval env = BitVec.ofNat 64 (2 ^ i - (j + 1)) := by
    rw [remaining, eval_sub, eval_reg, eval_lit]
    change reg s10.data .r15 - BitVec.ofNat 64 1 = _
    rw [q .r15 (by simp [calleeRegs]), hI.r15, sub_ofNat (by omega) (by omega)]
    exact congrArg _ (by omega)
  have round11 : Round m0 i s11.data := ⟨bd11, loc11, hI.lt,
    (e10 .rbp (by simp)).trans ((q .rbp (by simp [calleeRegs])).trans hI.rbp),
    (e10 .r13 (by simp)).trans ((q .r13 (by simp [calleeRegs])).trans hI.r13),
    (e10 .r14 (by simp)).trans ((q .r14 (by simp [calleeRegs])).trans hI.r14)⟩
  simp only [PcOk, NativeRustcVmX64.Vm.EqKernel.b10_length] at hpc11
  rw [eval_not, eval_cmp_eq, show (Sym.bin .sub .W64 (.reg .r15) (.lit 1)).eval env = _ from nr,
    eval_lit, ofNat_beq (by omega) (by native_decide)] at hpc11
  obtain ⟨hT, hFl⟩ := pc_cond hpc11
  by_cases hlast : j + 1 = 2 ^ i
  · refine .done _ (Or.inr ⟨hFl (by simp; omega), round11, ?_⟩)
    have e1 : j + 1 = (K m0 i).length := by omega
    rw [e1, NativeRustcVm.half1_len] at nlo
    rw [e1, List.take_of_length_le (Nat.le_refl _)] at nhi
    rw [K_succ m0 hI.lt, NativeRustcVm.ewsAt_append, List.length_map, hKlen]
    exact ⟨nlo, nhi⟩
  · refine .done _ (Or.inl ⟨(hT (by simp; omega)).trans (lbl_9 hp), round11, by omega,
      (e10 .rbx (by simp)).trans ((q .rbx (by simp [calleeRegs])).trans hI.rbx), ?_,
      (hm11.regs .r15 _ h1510).trans nr, nlo, nhi⟩)
    rw [show reg s11.data .r12 = _ from hm11.regs .r12 _ h1210, eval_add, eval_lit, eval_reg]
    change BitVec.ofNat 64 24 + reg s10.data .r12 = _
    rw [q .r12 (by simp [calleeRegs]), hI.r12, add24]

/-- Iterate over the pairs of one round. -/
theorem inner (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {m0 : MachineData} (hpre : EqKernelPre m0) (hle : 2 ^ np m0 ≤ len m0) {i : Nat}
    {s : MachineState} (hpc : s.pc = Host.addrOf (k + b9Offset)) (hI : IInv m0 i 0 s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b11Offset) ∧ RInv m0 i s'.data) s :=
  Sym.loop (fun n s ↦ s.pc = Host.addrOf (k + b9Offset) ∧ ∃ j, 2 ^ i - j = n ∧ IInv m0 i j s.data)
    (fun _ _ ⟨hpc, j, hn, hI⟩ ↦ Eventually.mono (pair hp hmul hpre hle hpc hI) fun s' h ↦ by
      rcases h with ⟨hpc', hI'⟩ | h
      · exact Or.inr ⟨2 ^ i - (j + 1), by have := hI'.jlt; omega, hpc', j + 1, rfl, hI'⟩
      · exact Or.inl h)
    ⟨hpc, 0, rfl, hI⟩

private theorem finish (hp : Placed code k) {m0 : MachineData} (hpre : EqKernelPre m0)
    (hle : 2 ^ np m0 ≤ len m0) {s : MachineState} (hpc : s.pc = Host.addrOf (k + b14Offset))
    (hb : B m0 s.data) (hl : Loc m0 s.data.dmem)
    (hker : EWsAt s.data.dmem (out m0) (K m0 (np m0))) :
    Eventually (step1 Host.exe) (Post m0) s := by
  have hS := hpre.1
  have h64 : np m0 < 64 := hpre.2.1
  have h112 : 112 ≤ eqKernelStack := by native_decide
  refine exec_at (hb1415 hp) run_b1415 (hb.wf (vars := fun _ ↦ 0) (ret := 0) hS h112)
    (by intro l h; cases h) hpc hb.mid_match fun s' hm' hpc' ↦ .done _ ?_
  obtain ⟨hres, hmem, hax, hdx⟩ := after_eq run_b1415 ▸ b1415_facts
  obtain ⟨hpc'', hrsp, hdm, hsaved⟩ := hb.done hS h112 hm' hpc' hres hmem
    (ret_not_in hS hpre.2.2.2.1.1.2 hpre.2.2.2.1.2)
  refine ⟨hpc'', hrsp, ?_, fun p hp' ↦ by rw [hdm]; exact hb.same p hp', hsaved⟩
  split
  rotate_left
  · rename_i hn; exact absurd hle hn
  refine ⟨hm'.regs .rax _ hax, ?_, ?_⟩
  · rw [show reg s'.data .rdx = _ from (hm'.regs .rdx _ hdx).trans (load_fw hl.size),
      UInt64.toBitVec_ofBitVec, toNat_ofNat_lt (Nat.pow_lt_pow_right (by native_decide) h64)]
  · rw [hdm, ← K_np]; exact hker

/-- Advance the coordinate pointer and double the half size, or return when at the end. -/
theorem next (hp : Placed code k) {m0 : MachineData} (hpre : EqKernelPre m0)
    (hle : 2 ^ np m0 ≤ len m0) {i : Nat} {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + b11Offset)) (hR : RInv m0 i s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ Post m0 s' ∨
      (s'.pc = Host.addrOf (k + b6Offset) ∧ OInv m0 (i + 1) s'.data)) s := by
  have hS := hpre.1
  have hnP : 24 * np m0 < 2 ^ 64 := lt_of_offStack hpre.2.2.1.1.2 hpre.2.2.1.2
  have hilt := hR.lt
  have h112 : 112 ≤ eqKernelStack := by native_decide
  refine exec_at (hb11 hp) run_b11 (Env.wf_nil _) (by intro l h; cases h) hpc (match_nil _)
    fun s11 hm11 hpc11 ↦ ?_
  obtain ⟨bd11, hdm11, e11⟩ := B.of_regs hpre hR.body hm11 b11_keeps
  have loc11 : Loc m0 s11.data.dmem := by rw [hdm11]; exact hR.loc
  have hwf5 := bd11.wf (vars := fun _ ↦ 0) (ret := 0) hS h112
  refine exec_at (hb5 hp) run_b5 hwf5 (by intro l h; cases h) (hpc11.trans (lbl_10 hp))
    bd11.mid_match fun s5 hm5 hpc5 ↦ ?_
  obtain ⟨hk5, h135, h145, hr85⟩ := after_eq run_b5 ▸ b5_facts
  obtain ⟨hk5r, hk5m⟩ := Bool.and_eq_true_iff.mp hk5
  have bd5 := bd11.of_block bd11.mid_match hm5 hwf5 rfl (by
    rw [freeRegs_slots, ← after_eq run_b5]; native_decide)
  have hdm5 : s5.data.dmem = s11.data.dmem := hm5.dmem_eq hwf5 (List.isEmpty_iff.mp hk5m)
  have e5 := regs_eq_of bd11.mid_match hm5 hk5r
  have hpt' : stepPoint.eval (frameEnv m0 s11.data 112) = pt m0 + BitVec.ofNat 64 (24 * (i + 1)) := by
    rw [stepPoint, eval_add, eval_lit, eval_reg]
    change BitVec.ofNat 64 24 + reg s11.data .r13 = _
    rw [e11 .r13 (by simp), hR.r13, add24]
  have loc5 : Loc m0 s5.data.dmem := by rw [hdm5]; exact loc11
  have ker5 : EWsAt s5.data.dmem (out m0) (K m0 (i + 1)) := by rw [hdm5, hdm11]; exact hR.ker
  simp only [PcOk, NativeRustcVmX64.Vm.EqKernel.b5_length] at hpc5
  rw [eval_cmp_eq, show (Sym.bin .add .W64 (.lit 24) (.reg .r13)).eval _ = _ from hpt',
    eval_load, load_fw loc11.pend, UInt64.toBitVec_ofBitVec, beq_add_left,
    ofNat_beq (by omega) (by omega)] at hpc5
  obtain ⟨hT, hFl⟩ := pc_cond hpc5
  by_cases hlast : i + 1 = np m0
  · refine Eventually.mono (finish hp hpre hle ((hT (by simp; omega)).trans (lbl_11 hp)) bd5 loc5
      (hlast ▸ ker5)) fun _ h ↦ Or.inl h
  · refine .done _ (Or.inr ⟨hFl (by simp; omega), ⟨bd5, loc5, by omega,
      (e5 .rbp (by simp)).trans ((e11 .rbp (by simp)).trans hR.rbp),
      (hm5.regs .r13 _ h135).trans hpt', ?_⟩, ?_, ker5⟩)
    · rw [show reg s5.data .r14 = _ from hm5.regs .r14 _ h145, eval_add, eval_reg]
      change reg s11.data .r14 + reg s11.data .r14 = _
      rw [e11 .r14 (by simp), hR.r14, ← BitVec.ofNat_add, Nat.pow_succ]
      exact congrArg _ (by omega)
    · exact (hm5.regs .r8 _ hr85).trans ((load_fw loc11.lenw).trans (UInt64.toBitVec_ofBitVec _))

end

end NativeRustcVmX64.Arrays.EqKernel
