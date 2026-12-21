module

public import Spec.Prover.Table

/-!
# A table's summand, as the Rust holds it

`BusForm` (`crates/prover/lean_vm_core/src/leaf.rs`) is a degree-two form over a table's columns
as a constant, a coefficient per column and a list of products `(a, b, q)`, a pair possibly named
twice; `table_inputs` (`cpu/mod.rs`) batches a table's forms, one per bus tree, by the powers of
`ξ` (`BusForm::scaled`, `BusForm::sum`).

`Form::new` (`table_sumcheck.rs`, here `Summand.new`) regroups a form's products by a greedy vertex
cover: its summand is `P(v) = constant + lin(v) + Σ_g v[left_g] · right_g(v)`, each `right_g` and
`lin` linear. The loop removes, while products remain, every product of the column that meets the
most of them (`groupLoop`), the last such column on a tie (`argmaxLast`, as `Iterator::max_by_key`).
The model runs it on fuel, the number of products, which the loop never exhausts
(`groupLoop_eval`).
-/

@[expose] public section

namespace ProverAsm.Model.Table

open LeanVM.Parameters

/-- `BusForm`: `constant + Σ_i coeffs[i]·v[i] + Σ_{(a, b, q)} v[a]·v[b]·q`. -/
structure BusForm where
  coeffs : List E
  prods : List (Nat × Nat × E)
  constant : E
  deriving Inhabited

namespace BusForm

/-- `BusForm::scaled`: every coefficient times `w`. -/
def scaled (f : BusForm) (w : E) : BusForm :=
  ⟨f.coeffs.map (· * w), f.prods.map fun (a, b, c) ↦ (a, b, c * w), f.constant * w⟩

/-- `BusForm::sum`: the first form, then each later one added in: coefficients pointwise, the
constant, the products appended. -/
def sum : List BusForm → BusForm
  | [] => default
  | f :: fs => fs.foldl (fun out g ↦
      ⟨(out.coeffs.zip g.coeffs).map fun (a, b) ↦ a + b, out.prods ++ g.prods,
        out.constant + g.constant⟩) f

/-- The form at the point `v` (the Rust tests' `BusForm::eval`). -/
def eval (f : BusForm) (v : Nat → E) : E :=
  f.constant + ((f.coeffs.zipIdx.map fun (c, i) ↦ c * v i).sum +
    (f.prods.map fun (a, b, q) ↦ v a * v b * q).sum)

end BusForm

/-- `Lin`: a linear form as `(column, coefficient)` terms. -/
abbrev Lin := List (Nat × E)

/-- A linear form at the point `v`. -/
def Lin.eval (l : Lin) (v : Nat → E) : E := (l.map fun (c, w) ↦ w * v c).sum

/-- `Form`: the summand `constant + lin(v) + Σ_g v[left_g] · right_g(v)`, and every column a
term reads. -/
structure Summand where
  constant : E
  lin : Lin
  groups : List (Nat × Lin)
  /-- Every column a term reads, ascending. -/
  used : List Nat
  deriving Inhabited

namespace Summand

/-- `Form::width`: the state's columns, `lin` then `left_g` and `right_g` per group. -/
def width (s : Summand) : Nat := 1 + 2 * s.groups.length

/-- The homogeneous quadratic part `Q(v) = Σ_g v[left_g] · right_g(v)`. -/
def quad (s : Summand) (v : Nat → E) : E := (s.groups.map fun (l, r) ↦ v l * r.eval v).sum

/-- The summand at the point `v`. -/
def eval (s : Summand) (v : Nat → E) : E := s.constant + s.lin.eval v + s.quad v

end Summand

/-! ## `Form::new` -/

/-- One product into the merged edges: added to the first edge on the same pair, else pushed. -/
def addEdge : List (Nat × Nat × E) → Nat × Nat × E → List (Nat × Nat × E)
  | [], e => [e]
  | e :: es, (a, b, q) => if e.1 = a ∧ e.2.1 = b then (e.1, e.2.1, e.2.2 + q) :: es
    else e :: addEdge es (a, b, q)

/-- The products as edges `(min, max, q)`, a pair's coefficients merged, zero edges dropped. -/
def edgesOf (prods : List (Nat × Nat × E)) : List (Nat × Nat × E) :=
  (prods.foldl (fun es (a, b, q) ↦ addEdge es (min a b, max a b, q)) []).filter (·.2.2 ≠ 0)

/-- Each column's degree: the edges it meets, a loop counted once. -/
def degrees (edges : List (Nat × Nat × E)) : Nat → Nat :=
  edges.foldl (fun d (a, b, _) ↦ fun c ↦
    d c + (if c = a then 1 else 0) + (if c = b ∧ a ≠ b then 1 else 0)) fun _ ↦ 0

/-- `(0..n).max_by_key(d)`: the last column of the greatest degree. -/
def argmaxLast (d : Nat → Nat) (n : Nat) : Nat :=
  (List.range n).foldl (fun best c ↦ if d best ≤ d c then c else best) 0

/-- Whether an edge meets the column `left`. -/
def meets (left : Nat) (e : Nat × Nat × E) : Bool := e.1 = left || e.2.1 = left

/-- The other end of an edge from `left`. -/
def partner (left : Nat) (e : Nat × Nat × E) : Nat := if e.1 = left then e.2.1 else e.1

/-- `Form::new`'s loop on `fuel`: while edges remain, the column of the greatest degree becomes a
group's left factor and takes the edges it meets as its right factor. -/
def groupLoop (nCols : Nat) : Nat → List (Nat × Nat × E) → List (Nat × Lin)
  | 0, _ => []
  | fuel + 1, edges =>
    if edges.isEmpty then [] else
      let left := argmaxLast (degrees edges) nCols
      (left, (edges.filter (meets left)).map fun e ↦ (partner left e, e.2.2)) ::
        groupLoop nCols fuel (edges.filter fun e ↦ !meets left e)

/-- `dedup` of a sorted list: consecutive repeats dropped. -/
def dedupSorted : List Nat → List Nat
  | a :: b :: rest => if a = b then dedupSorted (b :: rest) else a :: dedupSorted (b :: rest)
  | l => l

/-- `Form::new`. -/
def Summand.new (f : BusForm) : Summand :=
  let lin : Lin := (f.coeffs.zipIdx.filter (·.1 ≠ 0)).map fun (c, i) ↦ (i, c)
  let edges := edgesOf f.prods
  let groups := groupLoop f.coeffs.length edges.length edges
  let used := lin.map (·.1) ++ groups.flatMap fun (l, r) ↦ l :: r.map (·.1)
  ⟨f.constant, lin, groups, dedupSorted (used.mergeSort (· ≤ ·))⟩

end ProverAsm.Model.Table

end
