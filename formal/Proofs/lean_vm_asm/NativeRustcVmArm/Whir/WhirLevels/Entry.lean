module

public import NativeRustcVmArm.Whir.WhirLevels.Early

/-! Save the dispatcher frame and run the first fold call. -/

namespace NativeRustcVmArm.Whir.WhirLevels

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Ring NativeRustcVm.Whir LeanVM.Parameters NativeRustcVmArm.Layout.Ladder
open NativeRustcVmArm.Vm.WhirLevels

public section

theorem eval_dec [Labels] (env : Env) (r : XReg) :
    ((Sym.ite (.cmp .ult .W64 (.reg r) (.lit 1)) (.lit 0) (.bin .sub .W64 (.reg r) (.lit 1))).eval
      env).toNat = (env.regs r).toNat - 1 := by
  sym_simp
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  split
  · rename_i h
    rw [BitVec.ult_iff_lt, BitVec.lt_def, h1] at h
    simp only [BitVec.toNat_ofNat, Nat.zero_mod]
    omega
  · rename_i h
    rw [BitVec.ult_iff_lt, BitVec.lt_def, h1] at h
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h1]; omega), h1]

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {levels : List Whir.Level} {ba : BasisAddrs}
  {b : BasisW} {claim : EW} {m0 : MachineData} {rate : Nat} {k0 : Nat}

/-- The prologue and initial fold call establish the first rung invariant. -/
theorem entry (hp : Placed code k0) (cs : Callees) (c : Ctx a s0 levels ba b claim m0 rate) :
    Eventually (step1 Host.exe) (Goal a s0 levels b claim m0) ⟨m0, Host.addrOf (k0 + b0Offset)⟩ := by
  have hv := stack_val.1
  have hN := c.hN
  have hn := c.len_le.1
  have hlen := c.len
  let env0 := Env.ofMachine m0 [(base m0 112, 112)]
  have hwf0 : env0.WF := Env.wf_of ⟨⟨frame_mapped c.stack (by omega), base_noWrap (by omega)⟩,
    trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match env0 entryS m0 := by
    refine match_ofMachine ⟨rfl, fun _ ↦ ?_, trivial⟩ ?_ trivial trivial trivial trivial
    · have hbase := base_toNat (m0 := m0) (F := 112) (by omega)
      have := c.stack.1
      show (base m0 112).toNat % 16 = 0
      omega
    · simp only [Sym.eval, Env.base_ofMachine_eq]
      show m0.regs.SP.toBitVec = base m0 112 + BitVec.ofInt 64 112
      rw [show BitVec.ofInt 64 112 = BitVec.ofNat 64 112 from rfl, base_add_eq]
  refine exec_then (inf hp b0_in_code (by simp [b0])) run_b0 hwf0 hm0 fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨oks, okm, oksp, ok29⟩ := after_eq run_b0 ▸ ok_b0
  have hf1 : WFr m0 st1.data := Fr.ofPrologue (rs := []) hN (by omega) hm1 hwf0 oksp oks slots_le
    okm fun r hr ↦ by
      simp only [keep, List.mem_singleton] at hr
      subst r
      exact ok29
  simp only [PcOk] at hpc1
  rw [eval_cmp_eq _ _ (by native_decide)] at hpc1
  have hx5 : ¬(env0.regs .X5).toNat = 0 := fun h ↦ by
    have : m0.regs.X5.toNat = 0 := h
    omega
  simp only [hx5, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
  rw [Nat.add_assoc, b0_next] at hpc1
  have hmem1 := NativeRustcVm.SameOutside.mono (hm1.sameOutside hwf0) fun _ hq ↦
    written_r0 hwf0 rfl okm hq
  obtain ⟨hts, hws⟩ := no_stack_write c (hm1.kept hwf0) hmem1 c.ts0 c.ws0
  have hk1 : ∀ r : XReg, r ≠ .X8 → r ≠ .X24 → st1.data.regs.getXReg r = m0.regs.getXReg r :=
    fun r h8 h24 ↦ reg_of hm1 (v := .reg r) (by cases r <;> first | rfl | exact absurd rfl h8 |
      exact absurd rfl h24) rfl
  have hwf1 := fold_wf c hf1 (n := 24) (by unfold levelBytes; omega)
  have hinit := fold_match (n := 24) (congrArg UInt64.toBitVec (hk1 .X4 (by native_decide) (by native_decide)))
    (congrArg UInt64.toBitVec (hk1 .X6 (by native_decide) (by native_decide)))
  refine exec_at (inf hp b1_in_code (by simp [b1])) run_b1 hwf1 hpc1 hinit fun st2 hm2 hpc2 ↦ ?_
  have hf2 := Fr.ofBlock hf1 hinit hm2 hwf1 rfl rfl rfl fun r hr ↦ by
    simp only [keep, List.mem_singleton] at hr
    subst r
    exact ⟨_, rfl, rfl⟩
  have hd := hm2.dmem_eq hwf1 rfl
  have hlevels : (Sym.ptr 0 0).eval (foldEnv m0 st1.data 24) = lvA m0 :=
    (eval_ptr rfl 0).trans (off_zero _)
  have hwork : (Sym.ptr 1 0).eval (foldEnv m0 st1.data 24) = pA m0 :=
    (eval_ptr rfl 0).trans (off_zero _)
  have hr2 : Regs m0 levels.length st2.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact UInt64.toBitVec_inj.mp ((reg_val hm2 (r := .X19) rfl).trans hwork)
    · exact (reg_of hm2 (r := .X20) (v := .reg .X0) rfl rfl).trans (hk1 .X0 (by native_decide) (by native_decide))
    · exact (reg_of hm2 (r := .X21) (v := .reg .X3) rfl rfl).trans (hk1 .X3 (by native_decide) (by native_decide))
    · exact (reg_of hm2 (r := .X22) (v := .reg .X2) rfl rfl).trans (hk1 .X2 (by native_decide) (by native_decide))
    · exact UInt64.toBitVec_inj.mp ((reg_val hm2 (r := .X23) rfl).trans hlevels)
    · have h24 := congrArg BitVec.toNat (reg_val hm1 (r := .X24) rfl)
      rw [eval_dec] at h24
      rw [Match.reg_eq hinit hm2 (r := .X24) rfl rfl]
      exact h24.trans (congrArg (· - 1) hlen.symm)
    · exact (reg_of hm2 (r := .X25) (v := .reg .X1) rfl rfl).trans (hk1 .X1 (by native_decide) (by native_decide))
  let w0 : WhirStateW := ⟨claim, #[], #[]⟩
  have hh0 : Head a s0 levels b claim m0 0 s0 w0 st2.data :=
    ⟨hf2, hr2, hd.symm ▸ hts, hd.symm ▸ hws, by omega, rfl, rfl, by simp [w0],
      by simpa using c.roots0, c.open0, by rw [List.drop_zero]⟩
  have e0 : st2.data.regs.X0 = m0.regs.X0 :=
    (reg_of hm2 (r := .X0) (v := .reg .X0) rfl rfl).trans (hk1 .X0 (by native_decide) (by native_decide))
  have e1 : st2.data.regs.X1.toNat = foldAt 0 :=
    (congrArg BitVec.toNat (reg_val hm2 (r := .X1) (v := .load 0 0 8) rfl)).trans
      (load_level c hf1 (k := 0) (r := 0) rfl (by omega)).1
  have e2 : st2.data.regs.X2 = m0.regs.X6 := UInt64.toBitVec_inj.mp
    ((reg_val hm2 (r := .X2) rfl).trans hwork)
  have e26 : (st2.data.regs.getXReg .X26).toNat = alphasAt 0 :=
    (congrArg BitVec.toNat (reg_val hm2 (r := .X26) (v := .load 1 24 8) rfl)).trans
      (load_alphas hws (r := 1) rfl)
  have e27 : X27Ok m0 levels.length 0 st2.data :=
    congrArg UInt64.toNat ((reg_of hm2 (r := .X27) (v := .reg .X5) rfl rfl).trans
      (hk1 .X5 (by native_decide) (by native_decide))) |>.trans hlen.symm
  have epc : st2.pc = Labels.label NativeRustcVmArm.Vm.FoldRounds.entryLabel ∧
      retOf st2.data = Host.addrOf (k0 + b2Offset) :=
    ⟨hpc2.1, by rw [hpc2.2, Nat.add_assoc, b1_next]⟩
  refine fold_call cs.fr c hh0 epc e0 e1 e2 e26 e27 fun m3 hf3 hres ↦ ?_
  exact fold_cbz hp c b2_in_code hf3 rfl hres fun st' hpc' _ _ hm' ↦ level0 hp cs c hm' hpc'

end

end NativeRustcVmArm.Whir.WhirLevels
