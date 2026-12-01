/-
  Rv64mc.Proof.WalkW.Exit

  `walk`'s epilogue (template labels 201 to 215) for its functional contract: from `X201W` the thirteen saved
  registers reloaded, the stack pointer restored, the return, with `PostF` (`WalkT.ret_ok`'s run; `PostC` from the
  exit's `RetW` by `postC_of_retW`, the epilogue storing nothing).

  ## Main results

  * `ret_okW`
-/

import Rv64mc.Proof.WalkW.Defs
import Rv64mc.Proof.WalkT.Exit

namespace Rv64mc.Proof.WalkW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Rv64mc.Proof.WalkT
open Rv64mc.Spec.Walk.Execution (PostC)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

/-- **The epilogue**: from `X201W` at pc 402, the run returns with `walk`'s functional postcondition. -/
theorem ret_okW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostF env bc pi pf) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1264 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) :
    Goes env p i Q ret top rest regs m 402 (X201W bc pi pf) := by
  intro R M hI
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨hR, hF, hc, hst, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, -⟩, hRet⟩ := hI
  have hPC : ∀ r', PostC bc pi pf regs m r' M := fun _ => postC_of_retW hRet
  clear hRet
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR
  rv_introT hR'
  rv_symT hp with [hlim]
  exact hPC R

end Rv64mc.Proof.WalkW

/-- info: 'Rv64mc.Proof.WalkW.ret_okW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkW.ret_okW
