/-
  Rv64mc.Proof.WalkT.Exit

  `walk`'s epilogue (template labels 201 to 215): from `X201` the thirteen saved registers reloaded from their slots,
  the stack pointer restored, the return, with `HoldsT`'s postcondition (`PostT` is `True`).

  ## Main results

  * `ret_ok`
-/

import Rv64mc.Proof.WalkT.Cuts
import Rv64mc.Gen.Tmpl.Verifier.Walk

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

/-- **The epilogue**: from `X201` at pc 402, the run returns with `walk`'s postcondition. -/
theorem ret_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1264 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) :
    Goes env p i Q ret top rest regs m 402 X201 := by
  intro R M hI
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨hR, hF, hc, hst, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, -⟩ := hI
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR
  rv_introT hR'
  rv_symT hp with [hlim]

end Rv64mc.Proof.WalkT
