/-
  Rv64mcFaithful.ProofF.Whir.Pending

  **Cross-track callee contracts that wave W1 takes as hypotheses, restated here until their owners' modules land**
  (`WFcommon.md` section 7, the brief's rule for statements not yet in Lean). Each is to be reconciled by the lead:
  replaced by the owner's `def` and every use re-pointed. Until then they live in this namespace so that merging the
  owners' modules causes no clash.

  * `ClmulC`, `MemmoveGH`: were restated here until tracks F and T merged; now imported from
    `Shared/Contracts/Field.lean` and `Shared/Contracts/Mem.lean` (faithful `f05762829`).
  * `DuplexC` (owner T2): **not yet stated by its owner.** Written here from the legacy contract
    (`Spec/Transcript/Duplex.lean`, whose `SpongeAt` is reused unchanged: it is Env-free and `GenF.Layouts.Sponge`
    equals the legacy layout) in the plain no-heap shape: the sponge at `a0`, in the heap or the caller's stack
    (`DstOk`), becomes `Model.SpongeRust.duplex`; it writes its stack and the sponge's 328 bytes and never stops.

  ## Main definitions

  * `DuplexC`
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Mem
import Rv64mc.Spec.Transcript.Repr
import Rv64mc.GenF.Layouts

namespace Rv64mc.ProofF.Whir.Pending

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.ProofF.Shared

/-- **`Sponge::duplex(&mut self)`** (proposed for T2): the sponge `r` at `a0` (8-aligned, in the heap or the
caller's stack) becomes `r.duplex`; it writes its stack and the sponge's bytes, and never stops. -/
def DuplexC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ r : Model.SpongeRust, HoldsTH env p i need
    (fun regs m => Rv64mc.Spec.Transcript.SpongeAt m (regs .x10) r ∧
      DstOk env (regs .x2) (regs .x10) GenF.Layouts.Sponge.byteSize)
    (fun regs _ _ m' => Rv64mc.Spec.Transcript.SpongeAt m' (regs .x10) r.duplex)
    (fun regs _ a => StackW env (regs .x2)
      (fun a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.Sponge.byteSize) a)

end Rv64mc.ProofF.Whir.Pending
