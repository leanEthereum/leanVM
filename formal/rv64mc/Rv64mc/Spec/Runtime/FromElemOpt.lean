/-
  Rv64mc.Spec.Runtime.FromElemOpt

  The values of `<Option<E> as SpecFromElem>::from_elem` (`vec![elem; n]`), as compiled: `sret` in `a0`, the
  element's address in `a1`, the count `n` in `a2`. The element is an `Option<E>` (`OptionEAt`), a caller's object
  (`Env.Owned`: allocated before the call, or in a frame at or above its stack pointer); the result's buffer holds
  `n` copies of it (`Sumcheck.OptionsAt` of `List.replicate n o`). The vector's header, its length `n` and its
  buffer's freshness are the safety half's (`FromElemOptT`'s `ClonePostT`).

  A copy of `none` is its tag only: the template stores stale registers as its payload, which `OptionEAt none`
  does not read.

  ## Main definitions

  * `Pre`, `Post`
-/

import Rv64mc.Spec.Transcript.Sumcheck

namespace Rv64mc.Spec.Runtime.FromElemOpt

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript

/-- The element at `a1` is `o`, a caller's object. -/
def Pre (env : Env) (o : Option E) (regs : Reg → Word) (m : MachineState) : Prop :=
  OptionEAt m (regs .x11) o ∧ env.Owned m (regs .x2) (regs .x11) Layouts.OptionE.byteSize

/-- The result's buffer holds `n` copies of `o`. -/
def Post (o : Option E) (regs : Reg → Word) (_m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  Sumcheck.OptionsAt m' (vecPtr m' (regs .x10)) (List.replicate (regs .x12).toNat o)

end Rv64mc.Spec.Runtime.FromElemOpt
