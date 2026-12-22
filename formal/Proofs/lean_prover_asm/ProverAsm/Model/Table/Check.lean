import ProverAsm.Model.Table.Prove
import ProverAsm.Fast

/-!
# The table sumcheck on concrete tables

The table phase's moves against `tableFast`'s, both run against one stream of challenges, on six
tables of mixed heights and summands with products named twice, either way round, squared, and
cancelling, at a point with a zero coordinate (both endpoints of `round_polynomial`). The
specification's forms are the Rust forms' monomials (`toForm`).
-/

fast_copy_modules_complete ProverAsm.Model.Table

namespace ProverAsm.Model.Table.Check

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier

/-- A scalar from a seed. -/
def scalar (k : Nat) : E :=
  E.ofLimbs (K.ofBits (k * 0x9e3779b97f4a7c15 + 1)) (K.ofBits (k * 31 + 7)) (K.ofBits (k ^ 3 + 5))

/-- A script's sent scalars, its `i`-th challenge `scalar (1000 + i)`. -/
def trace {α : Type} : Script α → Nat → List E
  | .ret _, _ => []
  | .send x k, i => x :: trace k i
  | .sample k, i => trace (k (scalar (1000 + i))) (i + 1)
  | _, _ => []

/-- A Rust form as the specification's monomials. -/
def toForm (f : BusForm) : Form :=
  ⟨([], f.constant) :: f.coeffs.zipIdx.map (fun (c, i) ↦ ([i], c)) ++
    f.prods.map fun (a, b, q) ↦ ([min a b, max a b], q)⟩

/-- Tree `s`'s form on table `t`, over its first five columns. -/
def form (s t : Nat) : BusForm :=
  let x := fun i ↦ scalar (100 * s + 10 * t + i)
  { coeffs := [x 0, 0, x 1, 0, x 2]
    prods := [(0, 1, x 3), (3, 0, x 4), (0, 4, x 4), (2, 2, x 5), (1, 0, x 6), (4, 3, x 7),
      (3, 4, -x 7)]
    constant := x 8 }

def forms : List (List BusForm) := (List.range nTrees).map fun s ↦ (List.range 6).map (form s)

/-- Every column, `2^tau` rows of its table's log-height. -/
def cols (taus : List Nat) : Array (Array K) :=
  let total := globalColumnBases.getD 5 0 + (tables.getD 5 default).width
  Array.ofFn (n := total) fun c ↦
    let t := ((List.range 6).filter fun t ↦ globalColumnBases.getD t 0 ≤ c.val).getLast?.getD 0
    Array.ofFn (n := 2 ^ taus.getD t 0) fun i ↦ K.ofBits (c.val * 7919 + i.val * 104729 + 3)

def bus (zeta : List E) : BusResult :=
  { claims := [], bytecodePoint := [], bytecodeValue := 0, point := zeta,
    forms := (List.range 6).map fun t ↦ (List.range nTrees).map fun s ↦ toForm (form s t),
    totals := [] }

/-- The table phase's moves are `tableFast`'s. -/
def check (taus : List Nat) (zeta : List E) : Bool :=
  trace (tablePhase (cols taus) taus forms zeta) 0 == trace (tableFast (cols taus) taus (bus zeta)) 0

def zeta (n : Nat) : List E := (List.range n).map fun i ↦ if i = 2 then 0 else scalar (500 + i)

#guard check [0, 0, 0, 0, 0, 0] []
#guard check [1, 0, 2, 0, 1, 2] (zeta 2)
-- Three coefficients per round, then every column's evaluation.
#guard (trace (tablePhase (cols [1, 0, 2, 0, 1, 2]) [1, 0, 2, 0, 1, 2] forms (zeta 2)) 0).length ==
  3 * 2 + (tables.map Table.width).sum
-- Both of `expand`'s paths, `fold_small` at eight rows per half and below, and the fold from sixteen.
#guard check [5, 2, 4, 0, 1, 3] (zeta 5)
/-! ## The kernels over several tasks

`expand` over two tasks (`2^8` rows per half) and `fold_and_message` over two (`2^10`; `expand`'s
state feeds it, its own message is compared at `2^8`), against the message summed row by row (the
Rust tests' `naive_message`). -/

/-- `[Σ eq·P(end), Σ eq·Q(lo + hi)]` over the rows below `half`, row by row. -/
def naive (s : Summand) (cols : List (Array E)) (eqr : Array E) (half : Nat) (atOne : Bool) :
    E × E :=
  (List.range half).foldl (fun (a, b) x ↦
    let row := fun (off : Nat) (c : Nat) ↦ (cols.getD c #[]).getD (x + off) 0
    let en := if atOne then row half else row 0
    (a + eqr.getD x 0 * s.eval en,
      b + eqr.getD x 0 * s.quad fun c ↦ row 0 c + row half c)) (0, 0)

def summand : Summand := Summand.new (BusForm.sum [form 0 0, (form 1 0).scaled (scalar 9)])

def kcols (rows : Nat) : List (Array K) :=
  (List.range 5).map fun c ↦ Array.ofFn (n := rows) fun i ↦ K.ofBits (c * 7919 + i.val * 104729 + 3)

def point (m : Nat) : List E := (List.range m).map fun i ↦ scalar (700 + i)

/-- `expand` on `2^(m + 1)` rows, then one fold at `r`: both endpoints (if `expandToo`) and the
folded message at `atOne`. -/
def kernelCheck (m : Nat) (r : E) (atOne expandToo : Bool) : Bool :=
  let half := 2 ^ m
  let eqr := eqTable (point m)
  let ecols := (kcols (2 * half)).map (·.map ofK)
  let (state, p0, p1, q) := expand summand (kcols (2 * half)) eqr half
  let eqr' := eqTable (point (m - 1))
  let folded := ecols.map fun col ↦ foldHigh r col
  (!expandToo || (p0, q) == naive summand ecols eqr half false &&
      (p1, q) == naive summand ecols eqr half true) &&
    (foldAndMessage summand state r half eqr' atOne).2 == naive summand folded eqr' (half / 2) atOne

#guard kernelCheck 8 (scalar 41) true true
-- At `2^10` rows per half (eight tasks of `expand`, two of `fold_and_message`) the endpoints are not
-- compared again: the message by `naive` costs as much as the kernels.
#guard kernelCheck 10 (scalar 42) false false

end ProverAsm.Model.Table.Check
