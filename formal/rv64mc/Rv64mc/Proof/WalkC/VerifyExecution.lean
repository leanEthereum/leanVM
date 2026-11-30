/-
  Rv64mc.Proof.WalkC.VerifyExecution

  `verify_execution` (214) is a tail call of `walk` (42), so it has `walk`'s combined contract `WalkC.FnC`
  (`totalVE`): none of `PreC`, `PostF` or `Out` reads `t1`, which the call writes (`WalkT.VerifyExecutionT.tail_totalS`
  with no stopping set).

  ## Main results

  * `totalVE`, `specAlCWB_of`

  ## Main definitions

  * `specAlCWB`: the windowed form of `FnC`, over `PreAl ∧ PreT ∧ CtxB ∧ CtxF` to `Execution.PostC` (what `main`
    takes of `walk` and `verify_execution`; a contract over `PreAl` alone is false: `PreAl` reads `bc.len`
    only modulo `2^64`).
-/

import Rv64mc.Proof.WalkC.Defs
import Rv64mc.Proof.WalkT.VerifyExecutionT

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Proof.Runtime

variable {env : Env}

/-- **`walk`'s (and `verify_execution`'s) two-sided windowed contract**, over `PreAl`, `PreT`, `CtxB`, `CtxF`. -/
def specAlCWB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ bc pi pf, HoldsW env p i need
    (fun regs m => Spec.Walk.Execution.PreAl env bc pi pf regs m ∧ WalkT.PreT env regs m ∧
      WalkB.CtxB env (regs .x2) regs m ∧ WalkW.CtxF bc)
    (Spec.Walk.Execution.PostC bc pi pf) WalkT.Out

/-- `FnC` gives `specAlCWB`. -/
theorem specAlCWB_of {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnC env p i need) : specAlCWB env p i need :=
  fun _ _ _ => postCW_of h

/-- **`verify_execution` functionally and with no abort**, with `walk`'s combined contract. -/
theorem totalVE (p : Lprog (Op Reg) Reg) (i : Nat) (L : Gen.Verifier.VerifyExecution.Link)
    (hp : p[i]? = some (Gen.Verifier.VerifyExecution.tmpl L)) (hL : L.WF p) {need : Nat}
    (hwalk : FnC env p L.walk.idx need) : FnC env p i need := fun bc pi pf =>
  WalkT.VerifyExecutionT.tail_totalS hp rfl hL.walk hL.s0 (hwalk bc pi pf)
    (fun _ _ h => ⟨⟨⟨h.1.1.wS, h.1.1.aS, h.1.1.hS, h.1.1.bc, h.1.1.wI, h.1.1.oI, h.1.1.pT, h.1.1.pO, h.1.1.pM⟩,
      ⟨h.1.2.st, h.1.2.bc, h.1.2.pos, h.1.2.fit⟩⟩, by simpa [Spec.Walk.Execution.PreAl, Spec.Walk.Execution.Pre,
        updReg_apply] using h.2.1, h.2.2⟩)
    (fun _ _ _ _ h => by simpa [WalkW.PostF, WalkT.PostT, Spec.Walk.Execution.PostC, updReg_apply] using h)
    (fun _ _ _ h => h) (fun _ _ _ _ h => h)

end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.totalVE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.totalVE

/-- info: 'Rv64mc.Proof.WalkC.specAlCWB_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.specAlCWB_of
