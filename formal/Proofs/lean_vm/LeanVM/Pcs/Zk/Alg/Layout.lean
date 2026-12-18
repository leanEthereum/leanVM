module

public import LeanVM.Pcs.Zk.Alg.Steer
public import LeanVM.Protocol.Whir.Subspace
public import Spec.Schemes.LeanPcsProver

/-!
# The zero-knowledge layout

The facts of the layout `LeanPcs.Zk` (`dataWord`, `table`, `point`) that the construction of a
cancelling mask reads.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Protocol.Whir

/-- The normalized subspace polynomials `Ŵ_b`, `b < m`, as functions on `K`: the values a lane of
`2^m` cells reads its coefficients with. -/
def hatW (m : ℕ) : Fin m → K → K := fun b y ↦ normVanishingAt b y

end LeanPcs.Zk

end
