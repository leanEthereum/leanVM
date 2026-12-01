module

public import X86.Cfg.PoolSegW4
public import X86.Cfg.PoolRelWords

/-!
# The workers' segments: the task call

`step_callReg`: `callq *%r12`, one Kraken step. `seg_wClaim` (after the claim's `xadd`, to the task's entry or `fin`).
-/

namespace X86.Conc.Rel

open Std X86.Sym X86.End X86.Conc.Pool X86.Code.F.Stable_parallel_worker_main_b52f9916

@[expose] public section

variable [Host]

/-- **`callq *%r12`**: RSP less 8, the return address stored there, the jump to `r12`. -/
theorem step_callReg {k : Nat} {p : Program}
    (hdp : (.instr (.regular .W64 .W64 (.call (.reg (.low .r12 .W64)))) :: p).IsInfixAt Host.prog k)
    {m : MachineData} (hb : (Mem.loadInt m.dmem (m.regs.get64 .rsp - 8#64) 8).isSome) {P : MachineState → Prop}
    (hP : P ⟨{ m with
        regs := m.regs.set64 .rsp (m.regs.get64 .rsp - 8#64)
        dmem := Mem.storeInt m.dmem (m.regs.get64 .rsp - 8#64) 8 (Host.addrOf (k + 1)).toBitVec.toInt },
      Int64.ofBitVec (m.regs.get64 .r12)⟩) :
    step1 Host.exe ⟨m, Host.addrOf k⟩ P := by
  refine step1_op hdp ?_
  simp only [OpAll, Operation.interp, RelRegOrMem.interp]
  have e1 : Width.W64.bytesv = 8#64 := rfl
  have e3 : m.regs.get (Reg.low .r12 .W64) = m.regs.get64 .r12 := by
    apply BitVec.eq_of_toNat_eq
    simp [Reg64s.get, Reg.base, Reg.offset, BitVec.drop, BitVec.take]
  simp only [e1, e3]
  exact store_all hb hP

end

end X86.Conc.Rel
