/-
  Rv64mcFaithful.ProofF.Shared.Repr.Result

  **`Result<E, VerifierError>` in the faithful image's memory** (`GenF.Layouts.ResultE`: tagged, 24 bytes), for a
  Model function returning `Option E`: `some v` is the `Ok` tag with `v`'s limbs, `none` the `Err` tag.

  The policy for an `Err`'s payload (the `VerifierError` at `Err.f0`): a Model in `Option` does not say which error
  the Rust returns, so `ResultEAtH`'s `none` arm pins the tag only, and a contract's `Err` arm states the payload's
  bound, a variant's discriminant (`ErrWordOk`). That is what a caller forwarding it as its own
  `Result<(), VerifierError>` (niche-encoded, `Ok` the word `2^64 - 1`) needs: the forwarded word is an `Err`
  (`ErrWordOk.ne_ok`). An exact code implies the bound and is optional; no end theorem needs one.

  ## Main definitions

  * `ResultEAtH`, `errVariants`, `ErrWordOk`

  ## Main results

  * `ErrWordOk.ne_ok`
-/

import Rv64mc.Model.Field
import Rv64mc.GenF.Layouts
import Rv64mc.Core.Repr

namespace Rv64mc.ProofF.Shared

open RiscvZkvm.Rv64 LeanVM.Parameters

/-- **A `Result<E, VerifierError>` at `a`** (`GenF.Layouts.ResultE`) for the Model's `Option E`: `Ok` (tag `0`) with
the value's limbs, or the `Err` tag `1` (its payload unconstrained). -/
def ResultEAtH (m : MachineState) (a : Word) : Option E → Prop
  | some v => m.getMem a = BitVec.ofNat 64 GenF.Layouts.ResultE.Ok.tag ∧
      m.getMem (a + BitVec.ofNat 64 GenF.Layouts.ResultE.Ok.f0) = (Model.limbs v).1 ∧
      m.getMem (a + BitVec.ofNat 64 (GenF.Layouts.ResultE.Ok.f0 + 8)) = (Model.limbs v).2
  | none => m.getMem a = BitVec.ofNat 64 GenF.Layouts.ResultE.Err.tag

/-- **`VerifierError`'s variant count**: one past its last variant's index (`BytecodeShape`, `lib.rs`). -/
abbrev errVariants : Nat := GenF.Layouts.VerifierError.BytecodeShape.index + 1

/-- **A `VerifierError` discriminant at `a`** (a `Result`'s `Err.f0` word): it names a variant. A contract's `Err`
arm states this bound; an exact code (`StreamExhausted`, say) implies it and is optional, since the Model names no
error. -/
def ErrWordOk (m : MachineState) (a : Word) : Prop := (m.getMem a).toNat < errVariants

/-- A forwarded discriminant is not `Result<(), VerifierError>`'s `Ok` niche. -/
theorem ErrWordOk.ne_ok {m : MachineState} {a : Word} (h : ErrWordOk m a) :
    m.getMem a ≠ BitVec.ofNat 64 GenF.Layouts.ResultUnit.Ok.tag := by
  intro e
  simp only [ErrWordOk, e] at h
  exact absurd h (by decide)

end Rv64mc.ProofF.Shared
