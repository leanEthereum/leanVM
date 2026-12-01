/-
  Rv64mc.Spec.Runtime.ErrPay

  An `Err`'s payload apart from `Ok`'s niche. A `Result<T, VerifierError>` whose `Ok` holds a `Vec` (or starts with
  one) is niche-encoded: its first word is the `Err` tag `usize::MAX` there, a capacity otherwise, and its
  `VerifierError` is the word after. `verify_whir` returns a callee's `VerifierError` as its own
  `Result<(), VerifierError>`, whose `Ok` is that same niche value, so a caller's `Err` differs from its `Ok` only where
  the payload is not `usize::MAX` (finding F1 of track P7). `ResultEAt none` (`Spec/Transcript/Repr.lean`) already
  says this of `Result<E, VerifierError>`; `NotOk` says it of the niche-encoded slots.

  ## Main definitions

  * `ErrPay.NotOk`
-/

import Rv64mc.Core.Repr

namespace Rv64mc.Spec.Runtime.ErrPay

open RiscvZkvm.Rv64

/-- **A niche-encoded slot's `Err` payload is not `Ok`'s niche**: where the word at `a` is the `Err` tag
    (`usize::MAX`), the `VerifierError` at `a + 8` is not `Result<(), VerifierError>`'s `Ok` tag. -/
def NotOk (M : MachineState) (a : Word) : Prop :=
  M.getMem a = 18446744073709551615#64 → M.getMem (a + 8#64) ≠ BitVec.ofNat 64 Layouts.ResultUnit.Ok.tag

end Rv64mc.Spec.Runtime.ErrPay
