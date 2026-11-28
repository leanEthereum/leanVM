/-
  Rv64mc.Proof.MainT.Exit

  `main`'s epilogue (template labels 254 to 268): from `X254` the thirteen saved registers reloaded from their slots,
  the stack pointer restored, the return with `a0` the verdict, `MainPostT`.

  ## Main results

  * `ret_ok`
-/

import Rv64mc.Proof.MainT.Cuts

namespace Rv64mc.Proof.MainT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.WalkT (Inv Goes)
open Rv64mc.Gen.Main (Link tmpl)

/-- **The epilogue**: from `X254` at pc 508, the run returns with `main`'s postcondition. -/
theorem ret_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env MainPostT (fun _ _ _ => False) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 416 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) :
    Goes env p i Q ret top rest regs m 508 X254 := by
  intro R M hI
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  obtain ⟨hR, ⟨hF, hc, hst, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, -⟩, hv⟩ := hI
  have hR' : R .x2 = top + 18446744073709551200#64 := hR
  clear hR
  rv_introT hR'
  rv_symT hp with [hlim]

end Rv64mc.Proof.MainT
