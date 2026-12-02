/-
  Rv64mcFaithful.ProofF.Whir.Pending

  **Cross-track callee contracts that wave W1 takes as hypotheses, restated here until their owners' modules land**
  (`WFcommon.md` section 7, the brief's rule for statements not yet in Lean). Each is to be reconciled by the lead:
  replaced by the owner's `def` and every use re-pointed. Until then they live in this namespace so that merging the
  owners' modules causes no clash.

  * `ClmulC` (owner F1): **verbatim** the statement of `Shared/Contracts/Field.lean` on track F's branch
    (`formal/rv64mc-faithful-wf1`, commit `ed4b1d0c9`), proved there as `Field.Clmul.total_image`.
  * `MemmoveGH` (owner T1): **verbatim** the statement of `ProofF/Mem/Defs.lean` on track T's branch (commit
    `346e62c79`).
  * `DuplexC` (owner T2): **not yet stated by its owner.** Written here from the legacy contract
    (`Spec/Transcript/Duplex.lean`, whose `SpongeAt` is reused unchanged: it is Env-free and `GenF.Layouts.Sponge`
    equals the legacy layout) in the plain no-heap shape: the sponge at `a0`, in the heap or the caller's stack
    (`DstOk`), becomes `Model.SpongeRust.duplex`; it writes its stack and the sponge's 328 bytes and never stops.

  ## Main definitions

  * `ClmulC`, `MemmoveGH`, `DuplexC`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Cut
import Rv64mc.Spec.Field.Clmul
import Rv64mc.Spec.Transcript.Repr
import Rv64mc.GenF.Layouts

namespace Rv64mc.ProofF.Whir.Pending

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Field
open Rv64mc.ProofF.BytecodeNew (ReadOk DstOk)

/-- **`clmul(a, b)`** (F1's `ClmulC`, verbatim): the carry-less product `Model.clmul a b`, low word in `a0`, high
word in `a1`; it writes only its stack and never stops. -/
def ClmulC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsTH env p i need (fun _ _ => True) Clmul.Post (fun regs _ a => StackW env (regs .x2) (fun _ => False) a)

/-- **`memmove(dst, src, n)`** (T1's `MemmoveGH`, verbatim): every byte of `[dst, dst + n)` the byte of
`[src, src + n)` at the same offset before the call, every other byte outside its stack kept; it writes its stack and
the doublewords from `dst` rounded down to `dst + n`, and never stops. -/
def MemmoveGH (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsTH env p i need
    (fun regs _ => ReadOk env (regs .x2) (regs .x11) (regs .x12).toNat ∧
      DstOk env (regs .x2) (regs .x10) (regs .x12).toNat)
    (fun regs m _ m' => (∀ k, k < (regs .x12).toNat →
        m'.getByte (regs .x10 + BitVec.ofNat 64 k) = m.getByte (regs .x11 + BitVec.ofNat 64 k)) ∧
      ∀ a : Word, ¬ ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + (regs .x12).toNat) →
        ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (regs .x2).toNat) → m'.getByte a = m.getByte a)
    (fun regs _ a => StackW env (regs .x2)
      (fun a => (regs .x10).toNat / 8 * 8 ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + (regs .x12).toNat) a)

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
