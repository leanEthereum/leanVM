/-
  Rv64mcFaithful.ProofF.Field.ScaledMul.Defs

  **The contract of `<verifier::field::Scaled>::mul(&self, a)`** (`ScaledMulC`), adapted from the legacy
  `Spec.Field.Scaled.mulSpec`. `Scaled` is a `Vec<E>` of `Model.scaledNew r`'s `2 * 11` tables of `64` entries
  (`1408` in all); the image passes it as a slice, the pointer in `a0` and the length in `a1` (`ESliceH`, over
  `GenF.Layouts.E`), and `a`'s limbs in `a2`, `a3`. It returns `Model.scaledMul`'s limbs in `a0`, `a1`
  (`Spec.Field.Scaled.MulPost`, reused: it is Env-free).

  Every one of the 22 lookups is bounds-checked against the length (`panic_bounds_check` on a miss); the largest
  index the code can form is `1407`, so a table of at least `1408` entries is never missed. The precondition asks
  for that (`Scaler::new` builds exactly `1408`, the callers `eq_kernel` and `multilinear_eval<E>` hold its `Vec`),
  so the contract has no stop, and `Model.scaledMul`'s `getD` default is never read.

  ## Main definitions

  * `ScaledMulPre`, `ScaledMulC`
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Multilinear
import Rv64mc.Spec.Field.Scaled

namespace Rv64mc.ProofF.Field.ScaledMul

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.ProofF.Shared.Contracts

/-- **`Scaled::mul`'s arguments**: the tables `tabs` as a slice at `(a0, a1)` (`ESliceH`), at least `1408` of them. -/
def ScaledMulPre (env : EnvH) (tabs : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  ESliceH env (regs .x2) (regs .x10) (regs .x11) tabs m ∧ 1408 ≤ tabs.length

/-- **`<Scaled>::mul(&self, a)`**: from `ScaledMulPre`, `Model.scaledMul` of the tables' limbs and `(a2, a3)` in
`a0`, `a1`; it writes only its stack and never stops. -/
def ScaledMulC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ tabs, HoldsTH env p i need (ScaledMulPre env tabs) (Spec.Field.Scaled.MulPost (tabs.map Model.limbs))
    (fun regs _ a => StackW env (regs .x2) (fun _ => False) a)

end Rv64mc.ProofF.Field.ScaledMul
