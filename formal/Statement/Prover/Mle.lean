module

public import Statement.Verifier.Lib

/-!
# Tables as arrays, and polynomials as coefficient lists

The verifier's list operations on tables (`eqKernel`, `foldPairs`, `multilinearEval`), on arrays,
for every phase of the prover, and a sum as a loop; a round polynomial as its coefficients,
constant first, and the round of a sumcheck on a product of two tables.
-/

@[expose] public section

namespace LeanVM.Prover

open LeanVM.Parameters LeanVM.Protocol.Verifier

/-- `eqKernel point` on an array: the `2^|point|` equality weights, the first coordinate the
lowest bit. -/
def eqTable (point : List E) : Array E :=
  point.foldl (fun out r ↦ out.map (· * (1 + r)) ++ out.map (· * r)) #[1]

/-- `foldPairs r` on an array: adjacent pairs `(a, b)` become `a·(1 + r) + b·r`. -/
def foldPairsA (r : E) (t : Array E) : Array E :=
  Array.ofFn (n := t.size / 2) fun i ↦
    t[2 * i.1]'(by omega) * (1 + r) + t[2 * i.1 + 1]'(by omega) * r

/-- `multilinearEval` on an array: one fold per coordinate; `0` for an empty result. -/
def mleA (t : Array E) (point : List E) : E :=
  (point.foldl (fun cur r ↦ foldPairsA r cur) t).getD 0 0

/-- `mleA` of a table over `K`. -/
def mleK (t : Array K) (point : List E) : E := mleA (t.map ofK) point

/-- `Σ_{i < n} f i`, as a loop. -/
def sumRange (n : Nat) (f : Nat → E) : E := Nat.fold n (fun i _ acc ↦ acc + f i) 0

/-! ## Coefficient lists -/

/-- The sum of two polynomials' coefficients, the shorter list padded with zeros. -/
def addCoeffs : List E → List E → List E
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => (x + y) :: addCoeffs a b

/-- A polynomial's coefficients scaled. -/
def scaleCoeffs (s : E) (a : List E) : List E := a.map (s * ·)

/-- `Σ_{i < n} v i`, from `k` zero coefficients: exactly `k` coefficients when no `v i` has
more. -/
def sumCoeffs (k n : Nat) (v : Nat → List E) : List E :=
  (List.range n).foldl (fun acc i ↦ addCoeffs acc (v i)) (List.replicate k 0)

/-- The coefficients of `(a₀ + a₁·X)·P`. -/
def mulLine (a₀ a₁ : E) (P : List E) : List E :=
  addCoeffs (scaleCoeffs a₀ P) (0 :: scaleCoeffs a₁ P)

/-! ## A sumcheck on a product of two tables -/

/-- The round polynomial of `Σ_x A(x)·B(x)` over the low coordinate: `X ↦ Σ_u A(X, u)·B(X, u)`,
each table affine in `X` between its entries `2u` and `2u + 1`. -/
def prodRound (st : Array E × Array E) : List E :=
  sumCoeffs 3 (st.1.size / 2) fun u ↦
    let al := st.1.getD (2 * u) 0
    let ad := al + st.1.getD (2 * u + 1) 0
    let bl := st.2.getD (2 * u) 0
    let bd := bl + st.2.getD (2 * u + 1) 0
    [al * bl, al * bd + ad * bl, ad * bd]

/-- Both tables with the low coordinate fixed at `r`. -/
def prodFold (st : Array E × Array E) (r : E) : Array E × Array E :=
  (foldPairsA r st.1, foldPairsA r st.2)

end LeanVM.Prover

end
