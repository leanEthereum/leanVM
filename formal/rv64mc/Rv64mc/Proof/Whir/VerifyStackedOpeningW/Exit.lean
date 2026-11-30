/-
  Rv64mc.Proof.Whir.VerifyStackedOpeningW.Exit

  The exit of `verify_stacked_opening` (66) with values (step 89, pc 178), `VerifyStackedOpeningT.exit_ok` with the
  result word: the epilogue keeps `a0` and the memory, so `SPost` at the exit's `a0` holds at the return.

  ## Main results

  * `exit_okF`
-/

import Rv64mc.Proof.Whir.VerifyStackedOpeningW.Defs
import Rv64mc.Proof.Whir.VerifyStackedOpeningT.Loop

namespace Rv64mc.Proof.Whir.VerifyStackedOpeningW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Whir.VerifyStackedOpeningT (BaseM)
open Rv64mc.Gen.Verifier.VerifyStackedOpening (Link tmpl)

/-- **The exit with values** (step 89): from `BaseM` at the stack pointer `top - 128` and `SPost` at `a0`, the
    return with `PostS`. -/
theorem exit_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {t : Model.TState} {root : List (BitVec 8)} {cs : List (Model.StackWeightRust × E)}
    (hk : ∀ r' m', HoldsT.post env (PostS env t root cs) VerifyStackedOpeningT.Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 128 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (hre : regs .x2 = top) :
    ∀ R M, ((R .x2 = top + 18446744073709551488#64 ∧ R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧
      R .x27 = regs .x27) ∧ BaseM env ret top regs m M) ∧ SPost env t root cs regs (R .x10) M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 178, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB⟩, hX⟩
  have hM := hB.1
  have hT := hB.2.1
  have hO := hB.2.2.1
  have hP := hB.2.2.2
  have hc0 := hM.2.1
  have hn0 := hM.1.1
  rv_introT hR
  rv_introT hM
  have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
  rv_symT hp with [hlim]
  all_goals
    obtain ⟨⟨s1, s2, s3, s4⟩, t1, t2, t3, t4, t5⟩ := hT
    obtain ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩ := hO
    (try rw [hre]); assumption

end Rv64mc.Proof.Whir.VerifyStackedOpeningW
