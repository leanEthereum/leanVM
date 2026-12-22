module

public import NativeRustcVmX64.Whir.BasisWEval.ColW

/-! Consume the claims in their packed order. Absent placements do not consume scales. -/

namespace NativeRustcVmX64.Whir.BasisWEval

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Whir
open NativeRustcVmX64.Transcript NativeRustcVmX64.Vm.BasisWEval
open NativeRustcVmX64.KeccakGkr (label_of_infix)
open NativeRustcVm.Transcript (off off_off)

public section

variable [Host] {k : Nat} {m0 : MachineData} {ba : BasisAddrs} {b : BasisW} {v : Vals}

private theorem b10_step (hp : Placed code k) (h : In m0 ba b v) {i : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b10Offset)) (ha : Mid m0 ba b v i (i + 1) st.data)
    {R : MachineState → Prop}
    (hloop : ∀ st' : MachineState, st'.pc = Host.addrOf (k + b11Offset) → Mid m0 ba b v (i + 1) (i + 1) st'.data →
      Eventually (step1 Host.exe) R st')
    (hend : ∀ st' : MachineState, st'.pc = Host.addrOf (k + b22Offset) → End m0 ba b v st'.data →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hf := ha.outer.base.fr
  have hle : v.cs.size ≤ 160 := h.claims.len_le
  have hi := ha.ilt
  obtain ⟨mid, mem, hk, hr12, hr14⟩ := ok_b10
  let env := envB m0 st.data [] 0
  have wf : env.WF := h.wf0 hf
  refine at_pc hpc (h.block hf wf (inf hp b10_in_code (by simp [b10])) exit_b10 nofun
    (match_body hf ⟨rfl, trivial⟩) mid (h0_of_nil mem) fun st1 hm1 hc1 hf1 ↦ ?_)
  have he : r1210.eval env = BitVec.ofNat 64 (904 * (v.cs.size - (i + 1))) := by
    change 18446744073709550712#64 + reg st.data .r12 = _
    rw [ha.r12]
    have ht : 904 * (v.cs.size - (i + 1)) + 904 = 904 * (v.cs.size - i) := by omega
    rw [← ht, BitVec.ofNat_add, ← BitVec.add_assoc 18446744073709550712#64]
    rw [BitVec.add_comm 18446744073709550712#64, BitVec.add_assoc]
    rw [show 18446744073709550712#64 + 904#64 = 0#64 from rfl, BitVec.add_zero]
  have hc : c10.eval (envB m0 st.data [] 0) = decide (i + 1 = v.cs.size) := by
    change CmpOp.apply .eq .W64 (r1210.eval env) 0#64 = _
    rw [he]
    simp only [CmpOp.apply, low_W64, bv_beq_toNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 904 * (v.cs.size - (i + 1)) < 2 ^ 64)]
    change decide (904 * (v.cs.size - (i + 1)) = 0) = _
    have hz : (904 * (v.cs.size - (i + 1)) = 0) = (i + 1 = v.cs.size) := propext (by omega)
    simp [hz]
  simp only [PcOk, hc] at hc1
  have out := ha.outer.nil hf1 wf hm1 mem
  have acc : Acc m0 ba b (ws v (xpt m0) (i + 1)) st1.data :=
    ⟨ha.acc.w56.nil wf hm1 mem, (keeps_reg hm1 hk (by simp)).trans ha.acc.r15,
      (keeps_reg hm1 hk (by simp)).trans ha.acc.r13, (keeps_reg hm1 hk (by simp)).trans ha.acc.rbp⟩
  have ecx := (keeps_reg hm1 hk (by simp)).trans ha.rcx
  by_cases e : i + 1 = v.cs.size
  · simp only [e, decide_true, ite_true] at hc1
    exact hend st1 (hc1.trans (label_of_infix hp b22_in_code rfl)) ⟨out, e ▸ acc, ecx⟩
  · simp only [e, decide_false, Bool.false_eq_true, ite_false] at hc1
    refine hloop st1 (hc1.trans (by rw [Nat.add_assoc, b10_next]))
      ⟨out, acc, by omega, (reg_eval hm1 hr12).trans he, ?_,
        (keeps_reg hm1 hk (by simp)).trans ha.rsi, ecx⟩
    rw [reg_eval hm1 hr14]
    change 904#64 + reg st.data .r14 = _
    rw [ha.r14, BitVec.add_comm]
    change off (off (cA ba i) 16) 904 = off (cA ba (i + 1)) 16
    rw [off_off, cA, cA, off_off, off_off]
    have hh : 8 + 904 * i + (16 + 904) = 8 + 904 * (i + 1) + 16 := by omega
    rw [hh]

/-- The termination measure is the number of packed claims left to process. -/
theorem loop_run (hp : Placed code k) (h : In m0 ba b v)
    (hcw : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.ColumnWeight.entryLabel) ColumnWeightPre ColumnWeightPost)
    (hmul : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost) {R : MachineState → Prop}
    (hend : ∀ st' : MachineState, st'.pc = Host.addrOf (k + b22Offset) → End m0 ba b v st'.data →
      Eventually (step1 Host.exe) R st') :
    ∀ {n i : Nat} {st : MachineState}, n = v.cs.size - i → st.pc = Host.addrOf (k + b11Offset) →
      Mid m0 ba b v i i st.data → Eventually (step1 Host.exe) R st := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i st hn hpc hm
    have hi := hm.ilt
    have next : ∀ st' : MachineState, st'.pc = Host.addrOf (k + b10Offset) →
        Mid m0 ba b v i (i + 1) st'.data → Eventually (step1 Host.exe) R st' := fun st' hpc' hm' ↦
      b10_step hp h hpc' hm'
        (fun st'' hpc'' hm'' ↦ ih (v.cs.size - (i + 1)) (by omega) rfl hpc'' hm'') hend
    exact col_head hp h hpc hm next fun st' _ hpc' ha ↦ col_weight hp h hcw hmul hpc' ha next

end

end NativeRustcVmX64.Whir.BasisWEval
