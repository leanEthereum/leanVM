/-
  Rv64mc.Proof.Whir.VerifyWhirW.Exit

  The shared exit of `verify_whir::<verify_stacked_opening::{closure#1}>` with values (template steps 625 to 640,
  program counter 1250), the twin of `VerifyWhirT.exit_ok`: from `XF` (the result `x25` the run's), the return with
  `VerifyWhirT.PostT` and `StackedOpening.WhirPost`.

  ## Main results

  * `exit_okF`
-/

import Rv64mc.Proof.Whir.VerifyWhirW.Defs

namespace Rv64mc.Proof.Whir.VerifyWhirW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Whir.VerifyWhirT (BaseM PostT Out)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-- `XF`'s result is `WhirPost`'s at any return whose `a0` is `x25` and whose memory is the exit's. -/
theorem whirPost_of_xf {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}
    {t : Model.TState} {target : E} {root : List (BitVec 8)} {cs : List (Model.StackWeightRust × E)}
    {scales : List E} {R : Reg → Word} (hG : True → XF env ret top regs m (runOf t target root cs scales regs) R M)
    (r' : Reg → Word) (hr : r' .x10 = R .x25) :
    StackedOpening.WhirPost env t target root cs scales regs m r' M := by
  have hX := (hG trivial).2.2
  unfold runOf at hX
  unfold StackedOpening.WhirPost StackedOpening.StepPost StackedOpening.UnitRet
  revert hX
  rcases (Model.verifyWhirRust (regs .x11).toNat (regs .x12).toNat target root
    (StackedOpening.basisRust cs scales)).run t with _ | ⟨⟨⟩, t'⟩
  · intro hX; simpa [hr] using hX
  · intro hX; simpa [hr] using hX

/-- **The exit with values** (step 625): from `XF` at the stack pointer `top - 704`, the return with `PostT` and
    `WhirPost`. -/
theorem exit_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {t : Model.TState} {target : E} {root : List (BitVec 8)}
    {cs : List (Model.StackWeightRust × E)} {scales : List E} {G : Option (Unit × Model.TState)}
    (hGr : G = runOf t target root cs scales regs)
    (hk : ∀ r' m', HoldsT.post env (fun regs m r' m' => PostT env regs m r' m' ∧
        StackedOpening.WhirPost env t target root cs scales regs m r' m') Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 704 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m)
    (hre : regs .x2 = top) :
    ∀ R M, XF env ret top regs m G R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hX
  subst hGr
  have hR := hX.1
  have hB := hX.2.1
  have hWP : True → ∀ r' : Reg → Word, r' .x10 = R .x25 →
      StackedOpening.WhirPost env t target root cs scales regs m r' M :=
    fun _ => whirPost_of_xf (fun _ => hX)
  clear hX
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
    first
      | exact hWP trivial _ rfl
      | ((try rw [hre]); assumption)

end Rv64mc.Proof.Whir.VerifyWhirW
