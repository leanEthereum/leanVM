/-
  Rv64mcFaithful.ProofF.Shared.Contracts.Field

  **The frozen contracts of track F's field kernels** (`waves.md` 2.3), over `HoldsTH`: none reaches the allocator,
  so each is the plain shape of `MemsetH` (`WFcommon.md` section 2): it writes only its own stack and never stops.

  * `ClmulC`: `verifier::field::clmul(a, b) -> u128`, `Model.clmul` (`Spec.Field.Clmul.Post`, reused);
  * `EMulC`: `<E as Mul>::mul`, `Model.eMul` on the limbs (`Spec.Field.EMul.Post`, reused);
  * `EPowC`: `E::pow(self, exponent)`, `Model.ePow` of `self`'s limbs. Unlike the legacy image's `GEN.pow`
    (`Spec.Field.EPow`), the faithful image's `pow` takes `self` (`a0`, `a1`) and the exponent (`a2`).

  The owner's theorems: `Field.Clmul.total_image`, `Field.EMul.total_image`, `Field.EPow.total_image`, each at the
  image's function for every `need` at least its `GenF.Needs` value.

  ## Main definitions

  * `ClmulC`, `EMulC`, `EPowPost`, `EPowC`
-/

import Rv64mc.CoreH.HoldsT
import Rv64mc.Spec.Field.EMul

namespace Rv64mc.ProofF.Shared.Contracts

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Field

/-- **`clmul(a, b)`**: the carry-less product `Model.clmul a b`, low word in `a0`, high word in `a1`; it writes only
its stack and never stops. -/
def ClmulC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsTH env p i need (fun _ _ => True) Clmul.Post (fun regs _ a => StackW env (regs .x2) (fun _ => False) a)

/-- **`<E as Mul>::mul(self, rhs)`**: `self`'s limbs in `a0`, `a1`, `rhs`'s in `a2`, `a3`; `Model.eMul`'s limbs in
`a0`, `a1`; it writes only its stack and never stops. -/
def EMulC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsTH env p i need (fun _ _ => True) EMul.Post (fun regs _ a => StackW env (regs .x2) (fun _ => False) a)

/-- `E::pow`'s result: `Model.ePow` of `self`'s limbs (`a0`, `a1`) and the exponent (`a2`), in `a0`, `a1`. -/
def EPowPost (regs : Reg → Word) (_m : MachineState) (r' : Reg → Word) (_m' : MachineState) : Prop :=
  r' .x10 = (Model.ePow (regs .x10, regs .x11) (regs .x12)).1 ∧
    r' .x11 = (Model.ePow (regs .x10, regs .x11) (regs .x12)).2

/-- **`E::pow(self, exponent)`**: `Model.ePow`'s limbs (`EPowPost`); it writes only its stack and never stops. -/
def EPowC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsTH env p i need (fun _ _ => True) EPowPost (fun regs _ a => StackW env (regs .x2) (fun _ => False) a)

end Rv64mc.ProofF.Shared.Contracts
