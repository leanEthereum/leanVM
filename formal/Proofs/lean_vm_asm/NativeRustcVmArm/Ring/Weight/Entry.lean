module

public import Bridge.Elf.Arm.Spec.Mem
public import Bridge.NativeRustcVmArm.Code.Vm.Memset.Names
public import NativeRustcVmArm.Ring.Weight.Step
public meta import NativeRustcVmArm.Ring.Frame
public meta import NativeRustcVmArm.Ring.Weight.Basic

/-! `ring_weight` saves its arguments, initializes the power buffer, and branches on `|r|`. -/

namespace NativeRustcVmArm.Ring.Weight

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Vm.RingWeight

set_option linter.concreteInstances false

@[expose] public section

abbrev MemsetSpec [Host] := Spec (Labels.label NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost

structure Base (m0 m : MachineData) : Prop where
  fr : WFr m0 m
  x20 : m.regs.X20 = m0.regs.X5
  x22 : m.regs.X22 = m0.regs.X4
  x23 : m.regs.X23 = m0.regs.X2
  x24 : m.regs.X24 = m0.regs.X1

end

public section

variable [Host] {k : Nat} {m0 : MachineData}

/-- The prologue's `memset` writes only to the 36 power slots. -/
theorem stepEntry (hp : Placed code k) (h : RingWeightPre m0) (hms : MemsetSpec)
    {R : MachineState → Prop}
    (cont : ∀ m, Base m0 m → Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k+b1Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m0, Host.addrOf (k+b0Offset)⟩ := by
  have hwf : (Env.ofMachine m0 [(fb m0,1088)]).WF :=
    win_wf1 ⟨frame_mapped h.1 (by native_decide), fbw h⟩
  have hm : Match (Env.ofMachine m0 [(fb m0,1088)]) entryS m0 :=
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned h.1 (by native_decide) (by native_decide), trivial⟩
      (by change m0.regs.SP.toBitVec = fb m0 + BitVec.ofNat 64 1088; rw [base_add_eq])
      trivial trivial trivial trivial
  refine exec_then (hb b0_in_code (by simp [b0]) hp) run_b0 hwf hm fun st hs hpc ↦ ?_
  have hf : WFr m0 st.data := Fr.ofPrologue (hN h) (by native_decide) hs hwf rfl
    (by native_decide) slots_le (by native_decide) (fun _ h ↦ False.elim (List.not_mem_nil h))
  have hx0 : st.data.regs.X0.toBitVec = atF m0 40 := hs.regs .X0 (.ptr 0 40) rfl
  have hx2 : st.data.regs.X2.toNat = 864 := congrArg BitVec.toNat (hs.regs .X2 (.lit 864) rfl)
  have hpre : MemsetPre st.data := by
    unfold MemsetPre; rw [hx0,hx2]; exact frame_win h hf (by native_decide) (by native_decide)
  refine Fr.leafIn hf (hN h) (N' := 0) (lo := 40) (n := 864) (by native_decide) (by native_decide)
    keep_nil (by native_decide) (fun _ h ↦ h.elim) hms hpc hpre ?_ fun m hf' _ hcs ↦ ?_
  · intro _ hq
    refine ⟨NativeRustcVm.SameOutside.mono hq.2.2.1 fun _ hq ↦ .inr (.inl ?_), hq.2.2.2⟩
    simpa only [hx0,hx2] using hq
  rw [show k+b0Offset+b0.length = k+b1Offset by rw [Nat.add_assoc,b0_next]]
  refine cont m ⟨hf', ?_, ?_, ?_, ?_⟩
  · change m.regs.getXReg .X20 = _
    rw [hcs .X20 rfl]; exact reg_of hs (v := .reg .X5) rfl rfl
  · change m.regs.getXReg .X22 = _
    rw [hcs .X22 rfl]; exact reg_of hs (v := .reg .X4) rfl rfl
  · change m.regs.getXReg .X23 = _
    rw [hcs .X23 rfl]; exact reg_of hs (v := .reg .X2) rfl rfl
  · change m.regs.getXReg .X24 = _
    rw [hcs .X24 rfl]; exact reg_of hs (v := .reg .X1) rfl rfl

/-- With `r` empty the machine jumps directly to the sum of coefficients. -/
theorem stepBranch (hp : Placed code k) {m : MachineData} (hB : Base m0 m)
    {R : MachineState → Prop}
    (zero : ∀ m', Base m0 m' → nR m0 = 0 →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k+b19Offset)⟩)
    (some : ∀ m', Base m0 m' → 0 < nR m0 →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k+b2Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k+b1Offset)⟩ := by
  refine exec_then (hb b1_in_code (by simp [b1]) hp) run_b1 (Env.wf_nil m) (match_regs m)
    fun st hm hpc ↦ ?_
  have hB' : Base m0 st.data := ⟨regs_fr hB.fr hm rfl rfl,
    (reg_of hm (r := .X20) (v := .reg .X20) rfl rfl).trans hB.x20,
    (reg_of hm (r := .X22) (v := .reg .X22) rfl rfl).trans hB.x22,
    (reg_of hm (r := .X23) (v := .reg .X23) rfl rfl).trans hB.x23,
    (reg_of hm (r := .X24) (v := .reg .X24) rfl rfl).trans hB.x24⟩
  have hreg : (Env.ofMachine m []).regs .X23 = BitVec.ofNat 64 (nR m0) := by
    rw [Env.ofMachine_regs]; change m.regs.X23.toBitVec = _; rw [hB.x23]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt m0.regs.X2.toNat_lt]
    rfl
  have hc : (SBool.cmp .eq .W64 (.reg .X23) (.lit 0)).eval (Env.ofMachine m []) =
      decide (nR m0 = 0) := by
    simp only [SBool.eval,CmpOp.apply,low_W64,Sym.eval,hreg]
    exact beq_nat m0.regs.X2.toNat_lt (by decide : 0 < 2 ^ 64)
  simp only [PcOk,hc,decide_eq_true_eq] at hpc
  by_cases hz : nR m0 = 0
  · rw [ite_eq_left hz, hp.label (j := b19Offset) label_13_at] at hpc
    exact at_pc hpc (zero _ hB' hz)
  · rw [ite_eq_right hz, show k+b1Offset+b1.length = k+b2Offset by rw [Nat.add_assoc,b1_next]] at hpc
    exact at_pc hpc (some _ hB' (by omega))

end

end NativeRustcVmArm.Ring.Weight
