module

public import Spec.Prover.Whir
public import Common.FieldLaws

/-!
# The factor tables of the opening's weight

`stack_open::basis` (`crates/prover/pcs/src/stack_open/basis.rs`) writes a claim's weight as a
product over the bits of the stack index, each bit carrying a `Factor`: a fixed bit, or `eq(p, ·)`
of one coordinate. `extend_table` appends the product table of a factor list to a buffer, the
first factor the lowest bit, one factor at a time in place (`extendTable`, `table`), and
`point_factors` reads a claim's factors off its point and its offset (`pointFactors`).

`extendTable_eq`: the appended table's entry `y` is `fprod fs y`, the product of each factor at
its bit of `y`. `fprod_append` splits a product at a bit, and `fprod_pointFactors` reads a
claim's product as the equality table of its point on the aligned slice at its offset, zero off
it.
-/

@[expose] public section

namespace ProverAsm.Model.Whir.StackOpen

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier

/-- `Factor`: what a weight does to one bit of the stack index. -/
inductive Factor where
  /-- `Fixed(bit)`: the bit must take this value. -/
  | fixed (bit : Bool)
  /-- `Eq(p)`: `eq(p, bit)`. -/
  | eq (p : E)
  deriving DecidableEq

/-- A factor at a bit. -/
def Factor.eval : Factor → Bool → E
  | .fixed v, b => if b = v then 1 else 0
  | .eq p, b => if b then p else 1 + p

/-- Entry `j` of one factor's loop of `extend_table` on the table at `start..`, `len` long: the
entry `v` at `start + j` split into its low half at `start + j` and its high half at
`start + j + len`. -/
def extendBody (start len : Nat) (f : Factor) (out : Array E) (j : Nat) : Array E :=
  let i := start + j
  let v := out.getD i 0
  match f with
  | .eq p =>
    let high := v * p
    (out.setIfInBounds (i + len) high).setIfInBounds i (v + high)
  | .fixed true => (out.setIfInBounds (i + len) v).setIfInBounds i 0
  | .fixed false => out

/-- One factor of `extend_table`'s loop on the table at `start..`: the buffer resized to twice the
table with zeros, then each entry split (`extendBody`). -/
def extendFactor (start : Nat) (out : Array E) (f : Factor) : Array E :=
  let len := out.size - start
  (List.range len).foldl (extendBody start len f) (out ++ Array.replicate len 0)

/-- `extend_table`: append `Π_i factors[i](bit i of x)` for every `x` to `out`. -/
def extendTable (out : Array E) (fs : List Factor) : Array E :=
  fs.foldl (extendFactor out.size) (out.push 1)

/-- `table`: `Π_i factors[i](bit i of x)` for every `x`. -/
def table (fs : List Factor) : Array E := extendTable #[] fs

/-- `point_factors`: the factors on the low `bits` bits of the stack index of a claim at `point`
placed at `offset`, `eq(point[b], ·)` below the point's length and the offset's bit above. -/
def pointFactors (point : List E) (offset bits : Nat) : List Factor :=
  (List.range bits).map fun b ↦ match point[b]? with
    | some p => .eq p
    | none => .fixed (offset.testBit b)

/-- The product of the factors at the bits of `y`, the first factor the lowest bit. -/
def fprod : List Factor → Nat → E
  | [], _ => 1
  | f :: fs, y => f.eval (y % 2 == 1) * fprod fs (y / 2)

end ProverAsm.Model.Whir.StackOpen

end
