module

public import LeanCircuitFormal.Spec.VerifierCircuit

/-!
# The verifier's arithmetic on a circuit

What the verifier computes from a circuit at a point, in `E`:

* `Expr.eval`: a polynomial at a row of `E` values (`Expr::eval`);
* `Structure.mleWithKernel`: a structure column's multilinear extension at a point, in closed
  form, its separable terms `O(log height)` each and its registered values a dot product with
  `eq(point, ·)` (`Structure::mle_with_kernel`);
* `Structure.suffixSum`: its weight on the rows from `n` on, `Σ_{z ≥ n} eq(point, z) s(z)`
  (`Structure::suffix_sum`);
* `leaf`: a table row's leaf on a bus block (`verify.rs`'s `leaf`);
* `paddingCorrection`: what a block's padding rows add to the sum its form owes against the
  identity their leaves hold (`padding_correction`).
-/

@[expose] public section

namespace LeanCircuitFormal.Verifier

open LeanVM.Parameters LeanVM.Protocol.Verifier

/-- A word of `K` in `E`. -/
def ew (w : UInt64) : E := ofK (word w)

/-! ## Polynomials -/

/-- A monomial's value at a row whose columns are `column i`. -/
def Monomial.eval (column : ℕ → E) : Monomial → E
  | .one => 1
  | .linear a => column a
  | .quadratic a b => column a * column b

/-- `Expr::eval`: the polynomial's value at a row whose columns are `column i`. -/
def Expr.eval (e : Expr) (column : ℕ → E) : E :=
  sumE (e.terms.map fun (m, c) ↦ m.eval column * ew c)

/-! ## Structure columns -/

/-- A separable term's factor on each coordinate of `point`, weighted by `eq(point, ·)`'s factor
on that bit: `((1 + r_k) f_k(0), r_k f_k(1))`, `f_k = 1` past its factors. -/
def Separable.eqWeighted (s : Separable) (point : List E) : List (E × E) :=
  point.zipIdx.map fun (r, k) ↦
    let (a, b) := s.factors.getD k (1, 1)
    ((1 + r) * ew a, r * ew b)

/-- A separable term's multilinear extension at `point`: `c Π_k ((1 + r_k) f_k(0) + r_k f_k(1))`. -/
def Separable.mle (s : Separable) (point : List E) : E :=
  (s.eqWeighted point).foldl (fun acc (a, b) ↦ acc * (a + b)) (ew s.coeff)

/-- `registered_mle`: `Σ_z kernel[z] values[z]`, the values zero past their end. -/
def registeredMle (values : List UInt64) (kernel : List E) : E :=
  sumE (List.zipWith (fun v e ↦ e * ew v) values kernel)

/-- `Structure::mle_with_kernel`: the column's multilinear extension at `point`, `kernel` being
`eq(point, ·)` when the column is registered (unread otherwise). -/
def Structure.mleWithKernel (s : Structure) (point kernel : List E) : E :=
  sumE (s.terms.map (·.mle point)) + ((s.registered.map (registeredMle · kernel)).getD 0)

/-- `suffix_sum`, of a product of factors: `Σ_{n ≤ z < 2^|w|} Π_k w_k(z_k)`,
`w[k] = (w_k(0), w_k(1))`. From the low bit up, `suffix` sums over the low `k` bits the values at
least `n`'s low `k` bits and `all` sums over all of them: a bit of `n` that is `0` takes `w_k(1)`
over all lower values or `w_k(0)` over the suffix, a bit that is `1` takes `w_k(1)` over the
suffix. -/
def productSuffixSum (w : List (E × E)) (n : ℕ) : E :=
  if w.length < 64 ∧ 2 ^ w.length ≤ n then 0
  else
    (w.zipIdx.foldl (fun (suffix, all) ((w0, w1), k) ↦
      (if n.testBit k then w1 * suffix else w1 * all + w0 * suffix, all * (w0 + w1)))
      ((1 : E), (1 : E))).1

/-- `Structure::suffix_sum`: the column's weight on the rows from `n` on,
`Σ_{n ≤ z < 2^|point|} eq(point, z) s(z)`. -/
def Structure.suffixSum (s : Structure) (point : List E) (n : ℕ) : E :=
  let registered := match s.registered with
    | none => 0
    | some values =>
      if values.length ≤ n then 0
      else
        let kernel := eqKernel point
        sumE ((List.range' n (values.length - n)).map fun z ↦
          kernel.getD z 0 * ew (values.getD z 0))
  registered + sumE (s.terms.map fun t ↦ ew t.coeff * productSuffixSum (t.eqWeighted point) n)

/-- `Structure::vanishes_from`: zero on every row from `n` on, so that it adds nothing to a sum
over the padding rows of a table of `n` active rows: no separable term, and registered values no
longer than `n`. -/
def Structure.vanishesFrom (s : Structure) (n : ℕ) : Bool :=
  s.terms.isEmpty && (s.registered.getD []).length ≤ n

/-- `Separable::times`: the pointwise product of two separable terms. -/
def Separable.times (s t : Separable) : Separable :=
  let factor (u : Separable) (k : ℕ) : UInt64 × UInt64 := u.factors.getD k (1, 1)
  let mul (a b : UInt64) : UInt64 := K.lane (word a * word b)
  ⟨mul s.coeff t.coeff,
    (List.range (max s.factors.length t.factors.length)).map fun k ↦
      (mul (factor s k).1 (factor t k).1, mul (factor s k).2 (factor t k).2)⟩

/-- `Structure::times`: the pointwise product of two separable columns, every pair of terms. The
verifier never multiplies a registered column (`paddingCorrection` drops the monomials that read
one), so a registered part is not carried. -/
def Structure.times (s t : Structure) : Structure :=
  ⟨s.terms.flatMap fun a ↦ t.terms.map a.times, none⟩

/-! ## The bus leaves -/

/-- A table row's leaf on a flush's block: the fingerprint `β + Σ_x weights[x] coord_x`, or
`1 + gate (1 + fingerprint)` for a gated flush. -/
def leaf (flush : Flush) (weights : List E) (beta : E) (column : ℕ → E) : E :=
  let fingerprint := beta + dot weights (flush.coords.map (·.eval column))
  match flush.gate with
  | none => fingerprint
  | some gate => 1 + column gate * (1 + fingerprint)

/-- The structure column `c` of a table (the empty column if it is not one, which the callers
never ask). -/
def Table.structureAt (t : Table) (c : ℕ) : Structure :=
  match t.column? c with
  | some (.structure s) => s
  | _ => default

/-- `padding_poly`: a polynomial of a table as its value on the padding rows, where every column
but the structure ones holds its padding value: monomials of structure columns (sorted), each with
its coefficient. -/
def paddingPoly (t : Table) (e : Expr) : List (List ℕ × E) :=
  e.terms.foldl (fun poly (m, c) ↦
    let (structureColumns, coeff) := m.columns.foldl (fun (columns, coeff) i ↦
      match t.column? i with
      | some (.structure _) => (columns ++ [i], coeff)
      | _ => (columns, coeff * ew (t.padding.getD i 0))) ([], ew c)
    addTerm poly structureColumns.mergeSort coeff) []

/-- `padding_correction`: `Σ_{z ≥ rows} eq(point, z) (leaf(z) + 1)` for a flush's block, the
padding rows' leaves as polynomials in the structure columns. A committed gate is zero there, so
the correction is `0`; a structure gate stays symbolic, multiplying every monomial. Each monomial
is a product of structure columns, summed over the padding rows in closed form
(`Structure.suffixSum`); one that reads a column vanishing past the active rows (a registered one)
is dropped. -/
def paddingCorrection (t : Table) (flush : Flush) (weights : List E) (beta : E) (point : List E) :
    E :=
  let poly := (flush.coords.zip weights).foldl (fun poly (coord, w) ↦
    (paddingPoly t coord).foldl (fun poly (monomial, c) ↦ addTerm poly monomial (w * c)) poly)
    [([], beta + 1)]
  let gated : Option (List (List ℕ × E)) := match flush.gate with
    | none => some poly
    | some gate =>
      if t.column? gate = some .committed then none
      else some (poly.map fun (monomial, c) ↦ ((monomial ++ [gate]).mergeSort, c))
  match gated with
  | none => 0
  | some poly =>
    let kept := poly.filter fun (monomial, _) ↦
      !monomial.any fun c ↦ (t.structureAt c).vanishesFrom t.rows
    sumE (kept.map fun (monomial, coeff) ↦
      let product := monomial.foldl (fun acc c ↦ acc.times (t.structureAt c)) (Structure.constant 1)
      coeff * product.suffixSum point t.rows)

end LeanCircuitFormal.Verifier

end
