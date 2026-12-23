module

public import NativeRustcVmArm.Whir.WhirLevels.Late

/-! The first three rungs. The ladder's minimum length rules out early final calls. -/

namespace NativeRustcVmArm.Whir.WhirLevels

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmArm.Ring NativeRustcVm.Whir LeanVM.Parameters NativeRustcVmArm.Layout.Ladder
open NativeRustcVmArm.Vm.WhirLevels

public section

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {levels : List Whir.Level} {ba : BasisAddrs}
  {b : BasisW} {claim : EW} {m0 : MachineData} {rate : Nat} {k0 : Nat}

/-- Rung 2 calls the final check or advances to rung 3. -/
theorem level2 (hp : Placed code k0) (cs : Callees) (c : Ctx a s0 levels ba b claim m0 rate)
    {s : TState} {w : WhirStateW} {st : MachineState}
    (hh : Head a s0 levels b claim m0 2 s w st.data) (hc : (st.data.regs.getXReg .X27).toNat = levels.length)
    (hpc : st.pc = Host.addrOf (k0 + b15Offset)) :
    Eventually (step1 Host.exe) (Goal a s0 levels b claim m0) st := by
  refine rung hp cs c b15_in_code (by simp [b15]) (b15_next ▸ cbz_b16 ▸ b16_in_code)
    run_b15 (after_eq run_b15 ▸ ok_b15) (by native_decide) (by native_decide)
    b17_in_code (by simp [b17]) run_b17 (after_eq run_b17 ▸ ok_b17) hh hc hpc ?_ ?_
  · intro st' s' w' hm hmu hk hpc'
    exact final_stage hp cs.fl c b18_in_code (by simp [b18]) run_b18 (after_eq run_b18 ▸ ok_b18)
      (last_addr hm.regs (k := 2)) hm hk hmu (by rw [hpc', Nat.add_assoc, b17_next])
  · intro st' s' w' hm hmu hk hpc'
    rw [hp.label (j := b19Offset) label_13_at] at hpc'
    exact advance hp cs c b19_in_code (by simp [b19]) run_b19 (after_eq run_b19 ▸ ok_b19)
      (by native_decide) b19_next b20_in_code (by simp [b20]) (b20_next ▸ cbz_b21 ▸ b21_in_code)
      run_b20 (after_eq run_b20 ▸ ok_b20) hm hmu hk hpc'
      fun st'' hpc'' _ _ hh' hc' ↦ level3 hp cs c hh' hc' (by
        rw [b20_next] at hpc''; exact hpc'')

/-- Rung 1 cannot be final: the ladder has at least three rungs. -/
theorem level1 (hp : Placed code k0) (cs : Callees) (c : Ctx a s0 levels ba b claim m0 rate)
    {s : TState} {w : WhirStateW} {st : MachineState}
    (hh : Head a s0 levels b claim m0 1 s w st.data) (hc : (st.data.regs.getXReg .X27).toNat = levels.length)
    (hpc : st.pc = Host.addrOf (k0 + b8Offset)) :
    Eventually (step1 Host.exe) (Goal a s0 levels b claim m0) st := by
  refine rung hp cs c b8_in_code (by simp [b8]) (b8_next ▸ cbz_b9 ▸ b9_in_code)
    run_b8 (after_eq run_b8 ▸ ok_b8) (by native_decide) (by native_decide)
    b10_in_code (by simp [b10]) run_b10 (after_eq run_b10 ▸ ok_b10) hh hc hpc ?_ ?_
  · intro _ _ _ _ _ hk _
    have := c.len_le.1
    omega
  · intro st' s' w' hm hmu hk hpc'
    rw [hp.label (j := b12Offset) label_8_at] at hpc'
    exact advance hp cs c b12_in_code (by simp [b12]) run_b12 (after_eq run_b12 ▸ ok_b12)
      (by native_decide) b12_next b13_in_code (by simp [b13]) (b13_next ▸ cbz_b14 ▸ b14_in_code)
      run_b13 (after_eq run_b13 ▸ ok_b13) hm hmu hk hpc'
      fun st'' hpc'' _ _ hh' hc' ↦ level2 hp cs c hh' hc' (by
        rw [b13_next] at hpc''; exact hpc'')

/-- Rung 0 after its initial fold call. It compares the count, not the last index. -/
theorem level0 (hp : Placed code k0) (cs : Callees) (c : Ctx a s0 levels ba b claim m0 rate)
    {s : TState} {w : WhirStateW} {st : MachineState}
    (hm : Mid a s0 levels b claim m0 rate 0 s w st.data) (hpc : st.pc = Host.addrOf (k0 + b3Offset)) :
    Eventually (step1 Host.exe) (Goal a s0 levels b claim m0) st := by
  refine w_stage hp c b3_in_code (by simp [b3]) run_b3 (after_eq run_b3 ▸ ok_b3) hm hpc
    fun st1 hm1 hmu hpc1 ↦ ?_
  have hcount : (st.data.regs.getXReg .X27).toBitVec.toNat = levels.length := hm.x27
  have hn := c.len_le.1
  have e : (SBool.not (.cmp .eq .W64 (.reg .X27) (.lit 1))).eval
      (Env.ofMachine st.data [(pA m0, 32)]) = true := by
    change (!(SBool.cmp .eq .W64 (.reg .X27) (.lit 1)).eval _) = _
    rw [eval_cmp_eq _ _ (by native_decide)]
    simp only [Env.ofMachine_regs, hcount, show levels.length ≠ 1 by omega, decide_false, Bool.not_false]
  simp only [PcOk, e, ↓reduceIte] at hpc1
  rw [hp.label (j := b6Offset) label_4_at] at hpc1
  refine next_stage hp cs.nl c b6_in_code (by simp [b6]) run_b6 (after_eq run_b6 ▸ ok_b6)
    (by native_decide) hm1 (by omega) hmu hpc1 fun st' hpc' hf' hc' hres ↦ ?_
  rw [Nat.add_assoc, b6_next] at hpc'
  exact cbz_next hp c (cbz_b7 ▸ b7_in_code) hf' hc' hpc' hres fun st'' hpc'' _ _ hh'' hc'' ↦
    level1 hp cs c hh'' hc'' hpc''

end

end NativeRustcVmArm.Whir.WhirLevels
