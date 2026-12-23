module

public import NativeRustcVmX64.Arrays.EqKernel.Loop
public import Bridge.NativeRustcVmX64.Code.Vm.EWMul.Names
public import Bridge.NativeRustcVmX64.Code.Vm.EqKernel.Names

/-!
# `eq_kernel` on x86-64

The capacity check and empty-point case return without opening a frame. The nonempty case
opens a 112-byte frame including the pending call's return-address slot. Each round fills
one half of the kernel with products and XORs those products into the other half. `EW::mul`
writes its three limbs into the frame; each pair then writes exactly two 24-byte elements.
-/

namespace NativeRustcVmX64.Arrays.EqKernel

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.EqKernel NativeVm.Model
  NativeRustcVmX64.Field
open NativeRustcVm (EWsAt)

set_option linter.concreteInstances false

public section

private theorem shiftCount_of_lt (y : BitVec 64) (h : y.toNat < 64) : shiftCount .W64 y = y.toNat := by
  unfold shiftCount shiftMask
  rw [toNat_low, show Width.W8.bits = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 6) (by omega)

private theorem one_shl (y : BitVec 64) (hy : y.toNat < 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 1) y = BitVec.ofNat 64 (2 ^ y.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64, shiftCount_of_lt y hy]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, toNat_ofNat_lt (by native_decide), Nat.one_mul,
    toNat_ofNat_lt (Nat.pow_lt_pow_right (by native_decide) hy)]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by native_decide) hy)

variable [Host] {k : Nat}

/-- The two frameless paths share the same `ret`, with their result registers already set. -/
private theorem short_return (hp : Placed code k) {m0 : MachineData} {s : MachineState}
    (hpre : EqKernelPre m0) (hpc : s.pc = Host.addrOf (k + b12Offset))
    (hr : rspOf s.data = rspOf m0)
    (hpost : EqKernelPost m0 s.data) : Eventually (step1 Host.exe) (Post m0) s := by
  obtain ⟨hvalue, hsame, hsv⟩ := hpost
  have hS := hpre.1
  have hf := stackOk_mono hS (Nat.zero_le _)
  have he : ∀ t < 8, s.data.dmem.get? (rspOf m0 + BitVec.ofNat 64 t) =
      m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 t) := by
    intro t ht
    exact hsame _ fun h ↦ h.elim (ret_not_in hS hpre.2.2.2.1.1.2 hpre.2.2.2.1.2 t ht)
      (fun h' ↦ by
        have hsNat := hS.1
        have hrNat := hS.2.1
        rw [Sym.inRange_iff (by rw [stackBelow_toNat hsNat]; omega), stackBelow_toNat hsNat,
          toNat_add_ofNat _ _ (by omega)] at h'
        omega)
  let env := frameEnv m0 s.data 0
  have hwf : env.WF := frame_wf hf hsv.2
  have hm : Match env (frameS 0) s.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    change rspOf s.data = stackBelow m0 0 + 0#64
    rw [hr]; simp [stackBelow]
  refine exec_at (hb12 hp) run_b12 hwf (by intro l h; cases h) hpc hm fun s' hm' hpc' ↦ .done _ ?_
  obtain ⟨hk, hmem, hsp⟩ := after_eq run_b12 ▸ b12_facts
  have e := regs_eq_of hm hm' hk
  have hd : s'.data.dmem = s.data.dmem := hm'.dmem_eq hwf hmem
  refine ⟨hpc'.trans (load_ret hf he), ?_, ?_, ?_, ?_⟩
  · exact (hm'.regs .rsp _ hsp).trans (frame_rsp 0 8)
  · rw [e .rax (by simp), e .rdx (by simp), hd]; exact hvalue
  · intro p h; rw [hd]; exact hsame p h
  · exact ⟨fun r hx ↦ (e r (by simp [mem_calleeRegs hx])).trans (hsv.1 r hx), hd ▸ hsv.2⟩

omit [Host] in
private theorem ewArg_one : ewArg 1#64 0#64 0#64 = 1 := by native_decide

/-- **`eq_kernel` meets its contract.** -/
theorem eqKernel_spec (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost) :
    Spec (Labels.label NativeRustcVmX64.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost := by
  intro m0 hpre
  rw [lbl_entry hp]
  have hpre' := hpre
  obtain ⟨hS, h64, hP, hO, hap⟩ := hpre
  have hL : (NativeRustcX64.reg m0 .rcx).toNat = len m0 := rfl
  have hN : (NativeRustcX64.reg m0 .rsi).toNat = np m0 := rfl
  have hnO : NoWrap (out m0) (24 * len m0) := hO.1.2
  have hp64 : 2 ^ np m0 < 2 ^ 64 := Nat.pow_lt_pow_right (by native_decide) h64
  refine exec_then (hb0 hp) run_b0 (Env.wf_nil _) (by intro l h; cases h) (match_nil _)
    fun s1 hm1 hpc1 ↦ ?_
  obtain ⟨hk0, hax0, hdx0, hcx0, hr80, hr90⟩ := after_eq run_b0 ▸ b0_facts
  obtain ⟨hd1, e1⟩ := regs_only hm1 hk0
  have hshift : (Sym.bin .shl .W64 (.lit 1) (.reg .rsi)).eval (Env.ofMachine m0 []) =
      BitVec.ofNat 64 (2 ^ np m0) := one_shl _ h64
  have hdx1 : reg s1.data .rdx = BitVec.ofNat 64 (2 ^ np m0) := (hm1.regs .rdx _ hdx0).trans hshift
  have hcx1 : reg s1.data .rcx = reg m0 .rsi := hm1.regs .rcx _ hcx0
  have hr81 : reg s1.data .r8 = reg m0 .rcx := hm1.regs .r8 _ hr80
  have hr91 : reg s1.data .r9 = out m0 := hm1.regs .r9 _ hr90
  have hrsp1 : rspOf s1.data = rspOf m0 := e1 .rsp (by simp)
  simp only [PcOk, NativeRustcVmX64.Vm.EqKernel.b0_length] at hpc1
  rw [eval_not, eval_cmp_ult, hshift, eval_reg, show (Env.ofMachine m0 []).regs .rcx =
    NativeRustcX64.reg m0 .rcx from rfl, hL, toNat_ofNat_lt hp64] at hpc1
  obtain ⟨hT, hFl⟩ := pc_cond hpc1
  by_cases hle : 2 ^ np m0 ≤ len m0
  swap
  · refine exec_at (hb1 hp) run_b1 (Env.wf_nil _) (by intro l h; cases h)
      (hFl (by simp; omega)) (match_nil _) fun s2 hm2 hpc2 ↦ ?_
    obtain ⟨hk1, hax1⟩ := after_eq run_b1 ▸ b1_facts
    obtain ⟨hd2, e2⟩ := regs_only hm2 hk1
    refine short_return hp hpre' (hpc2.trans (lbl_2 hp)) ((e2 .rsp (by simp)).trans hrsp1)
      ⟨?_, ?_, ?_⟩
    · rw [ite_eq_right hle]; exact hm2.regs .rax _ hax1
    · intro p _; rw [hd2, hd1]
    · refine ⟨fun r h ↦ (e2 r (by simp [mem_calleeRegs h])).trans (e1 r (by simp [mem_calleeRegs h])), ?_⟩
      rw [hd2, hd1]; exact fun _ h ↦ h
  have hpc1 := (hT (by simp; omega)).trans (lbl_3 hp)
  have h112 : 112 ≤ eqKernelStack := by native_decide
  have h0 : 0 < len m0 := lt_of_lt_of_le (Nat.two_pow_pos _) hle
  let env := Env.ofMachine s1.data [(fb m0, 120), (out m0, 24)]
  have hk1 : Kept m0.dmem s1.data.dmem := by rw [hd1]; exact fun _ h ↦ h
  have hwf : env.WF := by
    have hout := wf_two (m0 := m0) (st := s1.data) (F := 112) (vars := fun _ ↦ 0) (ret := 0)
      (stackOk_mono hS h112) hk1 (elem_mapped hO.1 hk1 h0) (elem_apart_frame hS h112 hO.1 hO.2 h0)
    rw [Nat.mul_zero, add_ofNat_zero] at hout
    exact hout
  have hm : Match env outS s1.data := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · change rspOf s1.data = fb m0 + BitVec.ofInt 64 112
      rw [hrsp1]
      change rspOf m0 = stackBelow m0 112 + BitVec.ofNat 64 (112 + 0)
      simpa only [BitVec.add_zero] using (frame_add (m0 := m0) 112 0).symm
    · change reg s1.data .r9 = out m0 + 0#64
      rw [hr91, BitVec.add_zero]
  refine exec_at (hb2 hp) run_b2 hwf (by intro l h; cases h) hpc1 hm fun s2 hm2 hpc2 ↦ ?_
  obtain ⟨hk2, hw2, w20, w28, w216⟩ := after_eq run_b2 ▸ b2_facts
  simp only [PcOk, NativeRustcVmX64.Vm.EqKernel.b2_length] at hpc2
  rw [eval_test, eval_reg, show env.regs .rcx = reg s1.data .rcx from rfl, hcx1, beq_ofNat _ (by native_decide), hN] at hpc2
  obtain ⟨hT2, hFl2⟩ := pc_cond hpc2
  by_cases hz : np m0 = 0
  · have e2 := regs_eq_of hm hm2 hk2
    refine short_return hp hpre' ((hT2 (decide_eq_true hz)).trans (lbl_2 hp))
      ((e2 .rsp (by simp)).trans hrsp1) ⟨?_, ?_, ?_⟩
    · rw [ite_eq_left hle]
      refine ⟨(e2 .rax (by simp)).trans (hm1.regs .rax _ hax0), ?_, ?_⟩
      · rw [e2 .rdx (by simp), hdx1, toNat_ofNat_lt hp64]
      · rw [← K_np, hz, K_zero, NativeRustcVm.ewsAt_singleton]
        have a := ewAt_of_writes hm2 (r := 1) (o := 0) rfl (by native_decide) w20 w28 w216
        simpa only [add_ofNat_zero, eval_lit, ewArg_one] using a
    · intro p h
      rw [← hd1]
      exact same01 hm2 hwf (k0 := 0) (k1 := 24) (by native_decide) (by native_decide)
        (fun w h' ↦ Or.inr (hw2 w h')) p (fun h' ↦ by unfold InRange at h'; omega)
        (fun h' ↦ h (Or.inl (in_out hnO h0 (by simpa only [Nat.mul_zero, add_ofNat_zero] using h'))))
    · exact ⟨fun r h ↦ (e2 r (by simp [mem_calleeRegs h])).trans (e1 r (by simp [mem_calleeRegs h])),
        fun p h ↦ hm2.kept hwf p (hk1 p h)⟩
  refine exec_at (hb3 hp) (exec_after run_b2 run_b3) hwf (by intro l h; cases h)
    (hFl2 (fun h ↦ hz (of_decide_eq_true h))) hm2 fun s3 hm3 hpc3 ↦ ?_
  obtain ⟨hslots, hmem, hsp3, hbp3, h133, h143, hr83, w8, w16, w24, w32, w30, w38, w316⟩ :=
    after_eq run_b3 ▸ b3_facts
  have bd3 : B m0 s3.data := by
    refine ⟨hm3.regs .rsp _ hsp3, ?_, ?_, ?_, fun p h ↦ hm3.kept hwf p (hk1 p h)⟩
    · intro p hp'
      have h := hm3.bytesAt_write (r := 0) rfl (show p.1 + 8 ≤ 120 by
        have := (slots_ok p hp').2; omega) (hslots p hp')
      rw [eval_reg, show env.regs p.2 = reg s1.data p.2 from rfl, e1 p.2 ?_] at h
      · exact h
      · rcases p with ⟨off, r⟩
        cases r <;> simp_all [slots, calleeRegs]
    · exact fun r h hn ↦ absurd (all_slotted r h) hn
    · intro p h
      rw [← hd1]
      exact same01 hm3 hwf (by native_decide) (by native_decide) hmem p
        (fun h' ↦ h (Or.inr (inRange_stack (F := 112) (n := 0) (k := 112) hS.1 h112 le_rfl
          (by simpa using h'))))
        (fun h' ↦ h (Or.inl (in_out hnO h0 (by simpa only [Nat.mul_zero, add_ofNat_zero] using h'))))
  have loc3 : Loc m0 s3.data.dmem := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have a := fw_write hm3 (by native_decide) w8
      rwa [eval_reg, show env.regs .rdx = reg s1.data .rdx from rfl, hdx1] at a
    · have a := fw_write hm3 (by native_decide) w16
      rwa [eval_reg, show env.regs .r9 = reg s1.data .r9 from rfl, hr91] at a
    · have a := fw_write hm3 (by native_decide) w24
      have he : pointEnd.eval env = pt m0 + BitVec.ofNat 64 (24 * np m0) := by
        simp only [pointEnd, eval_add, eval_mul, eval_lit, eval_reg]
        change reg s1.data .rdi + ((reg s1.data .rcx + reg s1.data .rcx * 2#64) * 8#64) = _
        rw [ewBytesIndex, e1 .rdi (by simp), hcx1]
      rwa [he] at a
    · have a := fw_write hm3 (by native_decide) w32
      rwa [eval_reg, show env.regs .r8 = reg s1.data .r8 from rfl, hr81] at a
  have hI0 : OInv m0 0 s3.data := by
    refine ⟨⟨bd3, loc3, Nat.pos_of_ne_zero hz, hm3.regs .rbp _ hbp3, ?_, hm3.regs .r14 _ h143⟩,
      (hm3.regs .r8 _ hr83).trans hr81, ?_⟩
    · rw [show reg s3.data .r13 = _ from hm3.regs .r13 _ h133, eval_reg,
        show env.regs .rdi = reg s1.data .rdi from rfl, e1 .rdi (by simp), Nat.mul_zero, add_ofNat_zero]
    · rw [K_zero, NativeRustcVm.ewsAt_singleton]
      have a := ewAt_of_writes hm3 (r := 1) (o := 0) rfl (by native_decide) w30 w38 w316
      simpa only [add_ofNat_zero, eval_lit, ewArg_one] using a
  refine Sym.loop (fun n s ↦ s.pc = Host.addrOf (k + b6Offset) ∧ ∃ i, np m0 - i = n ∧ OInv m0 i s.data)
    (fun n s ⟨hpc, i, hn, hI⟩ ↦ ?_) ⟨hpc3.trans (lbl_5 hp), 0, rfl, hI0⟩
  refine Eventually.bind (start hp hpre' hle hpc hI) fun s1 ⟨hpc1, hI1⟩ ↦
    Eventually.bind (inner hp hmul hpre' hle hpc1 hI1) fun s2 ⟨hpc2, hR⟩ ↦
      Eventually.mono (next hp hpre' hle hpc2 hR) fun s' h ↦ ?_
  rcases h with h | ⟨hpc', hI'⟩
  · exact Or.inl h
  · exact Or.inr ⟨np m0 - (i + 1), by have := hI'.lt; have := hI.lt; omega, hpc', i + 1, rfl, hI'⟩

end

end NativeRustcVmX64.Arrays.EqKernel
