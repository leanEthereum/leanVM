/-
  Rv64mc.Proof.Whir.VerifyWhirT.Exit

  The shared exit of `verify_whir::<verify_stacked_opening::{closure#1}>` (template steps 625 to 640, program
  counter 1250): the result `x25` into `a0`, the thirteen saved registers reloaded, the return. Every path of the
  body that returns (the `Ok`, each error, the missing terminal level) joins it with `BaseM` alone.

  ## Main results

  * `exit_ok`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.Defs

namespace Rv64mc.Proof.Whir.VerifyWhirT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-- **The exit** (step 625): from `BaseM` at the stack pointer `top - 704`, the return with `PostT`. -/
theorem exit_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 704 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m)
    (hre : regs .x2 = top) :
    ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB⟩
  have hM := hB.1
  have hT := hB.2.1
  have hO := hB.2.2.1
  have hP := hB.2.2.2
  have hc0 := hM.2.1
  have hn0 := hM.1.1
  rv_introT hR
  rv_introT hM
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  rv_symT hp with [hlim]
  all_goals
    obtain ⟨⟨s1, s2, s3, s4⟩, t1, t2, t3, t4, t5⟩ := hT
    obtain ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩ := hO
    (try rw [hre]); assumption

end Rv64mc.Proof.Whir.VerifyWhirT
