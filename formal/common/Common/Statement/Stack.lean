module

public import Common.Statement.Multilinear
public import Common.Statement.Verifier.Script
public import CompPoly.Multilinear.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# A committed stack and claims on it

The prover of a polynomial IOP commits one stack: a column `q : Column μ` of `2^μ` values in `K`,
the values of a multilinear on the cube. A claim on it (`StackClaim`) is a weight function `w` and
a value `t`, holding of the stack when the weight's values on the cube, paired with the stack, give
the value (`StackClaim.Holds`). A weight is multilinear (`IsMultilinearFn`) when it is the
multilinear extension of its cube values, multiaffine (`IsMultiaffine`) when it is affine in each
coordinate. Nothing here is particular to a commitment scheme: the scheme
(`Pcs/Statement/Scheme.lean`) and the polynomial IOP compiler (`Snark/Statement/Compiler/`) read
them.
-/

@[expose] public section

/-! ## The committed stack -/

namespace LeanVM.Protocol

open LeanVM.Parameters CompPoly

/-- A column of height `2^n`: the values of a `K`-multilinear on the cube, low bit first. A
structure rather than an abbreviation so that its oracle interface (`Snark.Piop.Field`) does not
overlap ArkLib's position-query interface on `Vector`. -/
structure Column (n : ℕ) where
  /-- The value table, CompPoly's hypercube representation. -/
  values : CMlPolynomialEval K n

end LeanVM.Protocol

/-! ## Claims -/

namespace LeanVM.Protocol.Verifier

open LeanVM.Parameters

/-- A claim on the stack: the weight it puts on the stack, and the value it claims for it. -/
abbrev StackClaim : Type := (List E → E) × E

end LeanVM.Protocol.Verifier

namespace LeanVM.Protocol

open LeanVM.Parameters

/-- `Φ` is affine in each coordinate on lists of length `n`. -/
def IsMultiaffine (n : ℕ) (Φ : List E → E) : Prop :=
  ∀ l : List E, l.length = n → ∀ k < n, ∀ X : E,
    Φ (l.set k X) = (1 - X) * Φ (l.set k 0) + X * Φ (l.set k 1)

end LeanVM.Protocol

namespace LeanVM.Protocol.EndToEnd

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile

/-- The cube point of index `x` on `μ` coordinates, bit `0` first, with coordinates `0`/`1`
in `E`. -/
def boolPoint (μ x : ℕ) : List E :=
  (List.range μ).map fun i ↦ if x.testBit i then 1 else 0

/-- The meaning of a stack claim: the weight's values on the cube, paired with the stack, give
the value. -/
def StackClaim.Holds (μ : ℕ) (c : StackClaim) (q : Column μ) : Prop :=
  ∑ x : Fin (2 ^ μ), c.1 (boolPoint μ x) * ofK (q.values.getD x 0) = c.2

/-- A weight function is the multilinear extension of its values on the cube: at every point of
`μ` coordinates it is `Σ_x w(x) · eq(x, point)`. -/
def IsMultilinearFn (μ : ℕ) (w : List E → E) : Prop :=
  ∀ point : List E, point.length = μ →
    w point = ∑ x : Fin (2 ^ μ), w (boolPoint μ x) * eqEval (boolPoint μ x) point

end LeanVM.Protocol.EndToEnd

namespace LeanVM.Protocol.EndToEnd.Front

open LeanVM.Protocol.Compile

/-- The first word of a list of commitments. -/
def firstWordC (cs : List (ℕ × ℕ × Word)) : Option Word := cs.head?.map (·.2.2)

end LeanVM.Protocol.EndToEnd.Front

end
