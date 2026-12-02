/-
  Rv64mcFaithful.ProofF.Layout.Pending

  **Frozen statements of other tracks that wave B1's proofs call but that its base does not have yet** (`WFcommon.md`
  7, the brief's rule: stated here and flagged for reconciliation). Each is copied verbatim from its owner's branch at the commit named;
  at the merge the lead replaces every use by the owner's declaration and deletes this module.

  * `ClmulC`: track F's (`formal/rv64mc-faithful-wf1`, `Rv64mcFaithful/ProofF/Shared/Contracts/Field.lean`, commit
    `ed4b1d0c9`), `verifier::field::clmul(a, b) -> u128`, `Model.clmul`'s words, writing only its stack.
-/

import Rv64mc.CoreH.HoldsT
import Rv64mc.Spec.Field.Clmul

namespace Rv64mc.ProofF.Layout.Pending

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Field

/-- **`clmul(a, b)`** (track F's `Shared.Contracts.ClmulC`, verbatim): the carry-less product `Model.clmul a b`, low
word in `a0`, high word in `a1`; it writes only its stack and never stops. -/
def ClmulC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsTH env p i need (fun _ _ => True) Clmul.Post (fun regs _ a => StackW env (regs .x2) (fun _ => False) a)

end Rv64mc.ProofF.Layout.Pending
