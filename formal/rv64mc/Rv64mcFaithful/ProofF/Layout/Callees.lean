/-
  Rv64mcFaithful.ProofF.Layout.Callees

  **The frozen contracts of other tracks that wave L1's proofs take as hypotheses**, transcribed exactly from their
  owners' branches because they are not yet in this wave's base (`waves.md` 2.3, `WFcommon.md` section 7). Each is a
  verbatim copy of its owner's `def` (statement and docstring), in this module's namespace so that the merge sees no
  clash; at the merge the lead replaces each by the owner's and deletes this module (**flagged for reconciliation**):

  * `ClmulC`, `EPowC` (and `EPowPost`): track F, `ProofF/Shared/Contracts/Field.lean` on
    `formal/rv64mc-faithful-wf1` (`ed4b1d0c9`);
  * `MemmoveGH`, `MemcmpH`: track T, `ProofF/Mem/Defs.lean` on `formal/rv64mc-faithful-wt1` (`e5e08df55`).

  `MemcpyGH` is batch I's (`BytecodeNew/Cut.lean`) and is imported, not copied.

  ## Main definitions

  * `ClmulC`, `EPowPost`, `EPowC`, `MemmoveGH`, `MemcmpH`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Cut
import Rv64mc.Spec.Field.EMul
import Rv64mc.Spec.Runtime.Mem

namespace Rv64mc.ProofF.Layout.Hyp

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Field
open Rv64mc.ProofF.BytecodeNew (ReadOk DstOk)
open Rv64mc.Spec.Runtime (memcmpVal bytesFrom)

/-- **`clmul(a, b)`**: the carry-less product `Model.clmul a b`, low word in `a0`, high word in `a1`; it writes only
its stack and never stops. -/
def ClmulC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsTH env p i need (fun _ _ => True) Clmul.Post (fun regs _ a => StackW env (regs .x2) (fun _ => False) a)

/-- `E::pow`'s result: `Model.ePow` of `self`'s limbs (`a0`, `a1`) and the exponent (`a2`), in `a0`, `a1`. -/
def EPowPost (regs : Reg → Word) (_m : MachineState) (r' : Reg → Word) (_m' : MachineState) : Prop :=
  r' .x10 = (Model.ePow (regs .x10, regs .x11) (regs .x12)).1 ∧
    r' .x11 = (Model.ePow (regs .x10, regs .x11) (regs .x12)).2

/-- **`E::pow(self, exponent)`**: `Model.ePow`'s limbs (`EPowPost`); it writes only its stack and never stops. -/
def EPowC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsTH env p i need (fun _ _ => True) EPowPost (fun regs _ a => StackW env (regs .x2) (fun _ => False) a)

/-- **`memmove(dst, src, n)`**: every byte of `[dst, dst + n)` the byte of `[src, src + n)` at the same offset before
the call (the ranges may overlap), every other byte outside its stack kept; it writes its stack and the doublewords
from `dst` rounded down to `dst + n`, and never stops. Its arguments: `src` readable, `dst` in the heap or the
caller's stack. -/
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

/-- **`memcmp(a, b, n)`**: `a0` is `memcmpVal` of the `n` bytes from `a` and the `n` bytes from `b` (the difference
of the first two that differ, as `u8`s widened, or zero); it writes at most its stack (it writes nothing), in
`StackW`'s form so that a caller's `call_keep` matches it, and never stops. Its arguments: both
strings readable. -/
def MemcmpH (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsTH env p i need
    (fun regs _ => ReadOk env (regs .x2) (regs .x10) (regs .x12).toNat ∧
      ReadOk env (regs .x2) (regs .x11) (regs .x12).toNat)
    (fun regs m r' _ => r' .x10 =
      memcmpVal (bytesFrom m (regs .x10) (regs .x12).toNat) (bytesFrom m (regs .x11) (regs .x12).toNat))
    (fun regs _ a => StackW env (regs .x2) (fun _ => False) a)

end Rv64mc.ProofF.Layout.Hyp
