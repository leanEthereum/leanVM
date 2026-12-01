/-
  Rv64mc.Spec.Runtime.MemsetOwned

  `memset`'s contract with its destination owned (`MemsetSpecO`). `MemsetSpec` asks only that `[dst, dst + n)` not
  wrap (`SetPre`), but `Holds`' postcondition keeps `NEXT` growing (`Env.Frame`) and the static data (`env.Static`),
  and `memset(env.nextAddr, 0, 8)` would zero `NEXT` (an address the machine accepts: it lies in the stack window),
  and a destination in the static data would overwrite it: false of the template, as `memcpy`'s was before
  `CopyApart` (`Table/MemsetScratch.memset_next_false` refutes it by a concrete run). The corrected precondition
  adds that a nonempty destination is owned (`Env.Owned`: below `NEXT` or at or above the stack pointer), which
  every call site meets (a fresh block, or a slot of the caller's frame). The first contract implies the second
  (`memsetSpecO_of_spec`).

  ## Main definitions

  * `MemsetSpecO`

  ## Main results

  * `memsetSpecO_of_spec`
-/

import Rv64mc.Spec.Runtime.Mem

namespace Rv64mc.Spec.Runtime

open RiscvZkvm.Rv64 Lprog Lprog.RiscV

/-- **`memset`'s contract, its destination owned unless empty.** -/
def MemsetSpecO (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  Holds env p i need
    (fun regs m => SetPre regs m ∧ ((regs .x12).toNat = 0 ∨ env.Owned m (regs .x2) (regs .x10) (regs .x12).toNat))
    SetPost CopyOut

theorem memsetSpecO_of_spec {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : MemsetSpec env p i need) :
    MemsetSpecO env p i need :=
  fun G n Q ret top rest regs m ⟨he, hs, hst, hn, ⟨hP, _⟩, hal⟩ hk =>
    h G n Q ret top rest regs m ⟨he, hs, hst, hn, hP, hal⟩ hk

end Rv64mc.Spec.Runtime
