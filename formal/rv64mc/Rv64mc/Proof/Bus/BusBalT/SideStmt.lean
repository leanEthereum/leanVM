/-
  Rv64mc.Proof.Bus.BusBalT.SideStmt

  The statement of `verify_bus_balance`'s side loop (program counters 954 to 1686, template labels 477 to 843),
  fixed so that the function's `total` can take it as a hypothesis while the loop is proved apart: from `LInv 0`
  at the loop's head the run reaches `OInv` at the loop's exit, or ends in the guest's abort (`AbortStop`: an
  allocation's `handle_error`, a bounds check's panic). The loop's calls (`alloc`, `reserve`, `eq_above`, `dot`,
  `constant`, `add_scaled` through `AddScaledFreshT`, `padding_weight`, `E::mul`, `Form::evaluate`, `E::sum`'s
  chain, `grow_one`, the panics) are the hypotheses of the theorem that proves it, not of the statement.

  ## Main definitions

  * `SideLoopT`
-/

import Rv64mc.Proof.Bus.BusBalT.Cuts

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime

/-- **The side loop of `verify_bus_balance`**, function `i` of `p`, with `need` bytes of stack: from `LInv 0` at
    instruction 477 (pc 954), `OInv` at instruction 843 (pc 1686) or the guest's abort. -/
def SideLoopT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState},
    (∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩) →
    env.stackLimit.toNat + need ≤ top.toNat → top.toNat % 16 = 0 → Windows env top m → Ctx env top regs m →
    (∀ R M, OInv env ret top regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1686, ret, top⟩ :: rest, R, M⟩) →
    ∀ R M, LInv env ret top regs m 0 R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 954, ret, top⟩ :: rest, R, M⟩

end Rv64mc.Proof.Bus.BusBalT
