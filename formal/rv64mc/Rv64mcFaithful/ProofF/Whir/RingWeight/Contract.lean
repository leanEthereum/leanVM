/-
  Rv64mcFaithful.ProofF.Whir.RingWeight.Contract

  **`RingWeight::evaluate`'s contract** (`ring_weight` inlined), drafted in wave W2 for closure 1 of
  `verify_stacked_opening` (`Closure1C`, `Whir/Callees.lean`), its only caller: `StackWeight::evaluate`'s `Ring(w)`
  arm calls it on the whole point, its `PlacedRing(pl, w)` arm on `&x[..variables]`. A `ScopedXTH` (`scoped`: it
  allocates `r.to_vec()` and frees it, owns nothing, returns with the live set it was given); its value is
  `Model.RingWeightRust.evaluate`'s, its stop exactly the Model's `none` (`assert_eq!` of the lengths) or no `Room`
  for `ringEvalP` (W1's convention: the call's one allocation, `alignSize`-charged).

  ## Main definitions

  * `RingEvalPre`, `RingEvalC`
-/

import Rv64mcFaithful.ProofF.Whir.Callees

namespace Rv64mc.ProofF.Whir

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff LeanVM.Parameters Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (ESliceH)

/-- **`RingWeight::evaluate`'s arguments**: the weight `w` at `a0`, 8-aligned and readable (its header is read
before the allocation), owning blocks in use in the heap (`RingWeightOwnsH`); the opening point `x` at `(a1, a2)`,
readable and kept (it is read after the allocation). -/
def RingEvalPre (env : EnvH) (w : Model.RingWeightRust) (x : List E) (live : List Hole) (_τ : Nat)
    (regs : Reg → Word) (m : MachineState) : Prop :=
  (regs .x10).toNat % 8 = 0 ∧ ReadOk env (regs .x2) (regs .x10) GenF.Layouts.RingWeight.byteSize ∧
    (∃ bs, RingWeightOwnsH m (regs .x10) w bs ∧ ∀ b ∈ bs, b ∈ live ∧ InHeapB env b) ∧
    ESliceH env (regs .x2) (regs .x11) (regs .x12) x m ∧
    KeptH env live [] (regs .x2) (regs .x11) (GenF.Layouts.E.byteSize * x.length)

/-- **`RingWeight::evaluate(&self, r_prime) -> E`**, for every weight `w` and point `x`: where
`Model.RingWeightRust.evaluate w x` has a value, its limbs in `a0`, `a1`; it stops only without `Room` for
`ringEvalP w` or where the Model is `none` (`assert_eq!` of the lengths). It writes its stack, the allocator's static
and the heap outside the blocks in use. -/
def RingEvalC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ (w : Model.RingWeightRust) (x : List E), ScopedXTH env p i need (RingEvalPre env w x)
    (fun _ _ _ _ r' _ => ∃ v, w.evaluate x = some v ∧ r' .x10 = (Model.limbs v).1 ∧ r' .x11 = (Model.limbs v).2)
    (fun _ _ _ => False) (fun _ _ => ringEvalP w) (fun _ _ _ _ => w.evaluate x = none)

end Rv64mc.ProofF.Whir
