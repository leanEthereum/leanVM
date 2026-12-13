/-
  Guest.Fast.LogReaders

  The decoder's readers written over a discrete logarithm `dl`, on the field alone.
-/

module

public import Spec.Common.Field
import Mathlib.Data.Nat.Notation

/-!
# The readers over a logarithm

`gLogWith dl`, B1's exponent of a power of `g` below `2^34`, and `cursorLenWith dl`, `verify_sub`'s
cursor length: definitions only, which the decoder runs and the tests run compiled. Their equations
with the guest's (`gLogWith_eq`, `Located/ReplayFast.lean`; `cursorLenWith_eq`,
`Fast/DiscreteLog.lean`) are proved where those are.
-/

@[expose] public section

namespace LeanVM.Guest.Located

open Common.Parameters


/-- B1's exponent of a power of `g` below `2^34` (`Functions.Main.gLog`), by the logarithm. -/
def gLogWith (dl : K → Option ℕ) (x : E) : ℕ :=
  match dl (x.limb 0) with
  | some n => if n < 2 ^ 34 then n else 0
  | none => 0

end LeanVM.Guest.Located

namespace LeanVM.Guest.Fast

open Common.Parameters


/-- `q / p` on the first nonzero limb of `p` (`0` when `p = 0`): `g^n` when `q = p · gen^n`. -/
def limbQuot (p q : E) : K :=
  if p.limb 0 ≠ 0 then q.limb 0 * (p.limb 0)⁻¹
  else q.limb 1 * (p.limb 1)⁻¹

/-- **`cursorLen` by a logarithm `dl`**: the logarithm `n` of `a = q / p` (`limbQuot`), kept when
`n ≤ 2^32` and `q = p · a` limb by limb; `0` otherwise. -/
def cursorLenWith (dl : K → Option ℕ) (p q : E) : ℕ :=
  let a := limbQuot p q
  ((dl a).filter fun n ↦
    n ≤ 2 ^ 32 ∧ q = E.ofLimbs (p.limb 0 * a) (p.limb 1 * a)).getD 0

end LeanVM.Guest.Fast

end
