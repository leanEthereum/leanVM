/-
  Rv64mc.Proof.WalkT.S10Finish

  `Transcript::finish` is safe from what `walk` knows of its transcript (`finishSafe`): from the transcript's `360`
  bytes and its proof's address (at `+ 0x148`) in windows and 8-byte aligned, it returns writing nothing outside its
  stack. `FinishT.specT` asks the transcript's model state (`TranscriptAt`), which `walk`'s safety invariants
  (`TranscriptAtT`) do not give.

  ## Main definitions

  * `FinPre`

  ## Main results

  * `finishSafe`
-/

import Rv64mc.Proof.Transcript.FinishT

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Proof.Runtime.MemsetT (InWin)

/-- `Transcript::finish`'s safety precondition: the transcript and its proof's address in windows, aligned. -/
def FinPre (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  InWin env (regs .x10) Layouts.Transcript.byteSize ∧ (regs .x10).toNat % 8 = 0 ∧
    InWin env (m.getMem (regs .x10 + 0x148#64)) Layouts.Proof.byteSize ∧
    (m.getMem (regs .x10 + 0x148#64)).toNat % 8 = 0

/-- **`Transcript::finish` is safe**, writing nothing outside its stack. -/
theorem finishSafe (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Gen.Verifier.Transcript.Transcript.Finish.Link)
    (hp : p[i]? = some (Gen.Verifier.Transcript.Transcript.Finish.tmpl L)) (need : Nat) :
    HoldsT env p i need (FinPre env) (fun _ _ _ _ => True) := by
  rv_autoT hp

end Rv64mc.Proof.WalkT

/-- info: 'Rv64mc.Proof.WalkT.finishSafe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkT.finishSafe
