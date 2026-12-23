module

public import Elf.X64.Sym.Div
import all Kraken.X64.Semantics
import all Kraken.X64.OmniSemantics

open Kraken.X64 (Operation)

/-!
# A 16-bit `div` beside the symbolic executor

`FlatMap<…build_leaves…>::next` divides `TASK_LEAVES` by a group's size with `divw %bp`. `step_divw`: as
`step_div` (`Elf.X64.Sym.Div`) at width 16, with the high half of the dividend (DX) zero and the divisor nonzero: one
step reaches the next directive, RAX and RDX their values with the low 16 bits the quotient and the remainder, the
variables `i` and `j` of the environment.
-/

namespace ProverAsm.Bus.X64.BalanceCallees.TasksNext

open NativeRustcX64 NativeRustcX64.Sym

public section

variable [Host] {env : Env} {S : SState} {m : MachineData}

/-- **`divw r`**, DX zero, the divisor nonzero and the quotient below `2^16`: RAX and RDX, their low 16 bits the
quotient and the remainder, are the variables `i` and `j` of the environment. -/
theorem step_divw {r : Reg64} {k : Nat} (hk : [divDir .W16 r].IsInfixAt Host.prog k) (hm : Match env S m)
    (hrdx : low .W16 (m.regs.get64 .rdx) = 0) (hb : low .W16 (m.regs.get64 r) ≠ 0)
    (hq : (low .W16 (m.regs.get64 .rax)).toNat / (low .W16 (m.regs.get64 r)).toNat < 2 ^ 16) {i j : Nat}
    (hi : env.vars i = (m.regs.get64 .rax).replaceLow
      (BitVec.ofNat 16 ((low .W16 (m.regs.get64 .rax)).toNat / (low .W16 (m.regs.get64 r)).toNat)))
    (hj : env.vars j = (m.regs.get64 .rdx).replaceLow
      (BitVec.ofNat 16 ((low .W16 (m.regs.get64 .rax)).toNat % (low .W16 (m.regs.get64 r)).toNat))) :
    Eventually (step1 Host.exe) (fun st => st.pc = Host.addrOf (k + 1) ∧ Match env (afterDiv i j S) st.data)
      ⟨m, Host.addrOf k⟩ := by
  apply Host.eventually_of_interp hk
  simp only [Directive.interp, Instr.interp, Operation.interp, RegOrMem.interp, Kraken.Effects.All, get_low, hrdx]
  split
  · rename_i h
    exfalso
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · exact hb (by simpa using h)
    · simp [Width.bits] at h
      omega
  · intro st
    refine ⟨rfl, ?_⟩
    exact ((hm.set64 .rax (x := _) fun u hu => by cases hu; rw [Sym.eval, hi]; simp [Width.bits]).set64 .rdx (x := _)
      fun u hu => by
        cases hu
        rw [Sym.eval, hj]
        simp only [MachineData.setReg, Reg64s.set, get64_set64_ne _ _ (show Reg64.rax ≠ .rdx by decide)]
        simp [Width.bits]).setFlags _ (flagsOk_unknown st)

end

end ProverAsm.Bus.X64.BalanceCallees.TasksNext
