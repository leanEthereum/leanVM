module

public import Elf.X64.Sym
import all Kraken.X64.Semantics
import all Kraken.X64.OmniSemantics

open Kraken.X64 (Operation)

/-!
# `pdep` by a register, beside the symbolic executor (x86-64)

The symbolic executor does not follow `pdep`. `step_pdep`: at a placed 64-bit `pdep dst, src, mask`
(the mask a register), one step reaches the next directive, where the state is described by the one
before with `dst` the environment's variable `i`, given as Kraken's `BitVec.pdep` of the source and
the mask. The flags are kept.
-/

namespace ProverX64V3Clmul.Pool

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- `pdep dst, src, mask` at 64 bits, the mask a register. -/
abbrev pdepDir (dst src mask : Reg64) : Directive :=
  .instr (.regular .W64 .W64 (.pdep (.low dst .W64) (.low src .W64) (.reg (.low mask .W64))))

end

public section

variable [Host] {env : Env} {S : SState} {m : MachineData}

/-- **`pdep dst, src, mask`**: `dst` the variable `i` of the environment, Kraken's `pdep`. The step accesses no memory,
so it is within any `Rd` and `Wr`. -/
theorem step_pdep {Rd Wr : BitVec 64 → Prop} {dst src mask : Reg64} {k : Nat}
    (hk : [pdepDir dst src mask].IsInfixAt Host.prog k) (hm : Match env S m) {i : Nat}
    (hv : env.vars i = BitVec.pdep (m.regs.get64 src) (m.regs.get64 mask)) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st => st.pc = Host.addrOf (k + 1) ∧
      Match env (S.setReg dst (some (.var i))) st.data) ⟨m, Host.addrOf k⟩ := by
  refine Eventually.accMono (Rd := ({ env with regions := [] } : Env).Rd)
    (Wr := ({ env with regions := [] } : Env).Wr) (fun _ ⟨_, _, _, h, _⟩ => by simp at h)
    (fun _ ⟨_, _, _, h, _⟩ => by simp at h) ?_
  apply Host.eventually_of_interpE hk
  simp only [Directive.interp, Instr.interp, Operation.interp, RegOrMem.interp,
    Kraken.Effects.AllAcc, get_low]
  refine ⟨trivial, ?_⟩
  exact hm.set64 dst fun u hu ↦ by cases hu; rw [Sym.eval, hv, low_W64, low_W64]

end

end ProverX64V3Clmul.Pool
