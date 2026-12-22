module

public import Spec.Verifier.Layout
public import Common.FieldLaws

/-!
# Bus coordinates, as the Rust carries them

`Coord` (`crates/prover/lean_vm_core/src/leaf.rs`) is one coordinate of a bus tuple as a function
of a block's row: a constant, a column, a scaled column, a scaled product of two columns, the index
column, a column of the stacked bytecode, or a sum of the first four. The prover turns each of the
verifier's flush forms into one (`coordOf`, `tables::coord`) and moves a table's local column
indices to global ones (`offsetCoord`, `cpu::layout::offset_coord`).

`value_offsetCoord_coordOf` proves that a coordinate so made, at a row of `K` words, is the form's
value at that row: the form's terms with a nonzero coefficient, each coefficient in `K`, each
monomial of degree at most two (`Shaped`), which every flush form of the tables is
(`tables_shaped`).
-/

@[expose] public section

namespace ProverAsm.Model.Layout

open LeanVM.Parameters LeanVM.Protocol.Verifier

/-- `leaf::Coord`: one tuple coordinate as a function of the block's row `z`. -/
inductive Coord where
  /-- `Const(c)`: a public constant. -/
  | const (c : K)
  /-- `Col(i)`: column `i` at the row. -/
  | col (i : Nat)
  /-- `Scaled(i, c)`: `c · col_i`. -/
  | scaled (i : Nat) (c : K)
  /-- `Prod(i, j, c)`: `c · col_i · col_j`. -/
  | prod (i j : Nat) (c : K)
  /-- `Index`: the index column `g^z`. -/
  | index
  /-- `Public(s)`: column `s` of the stacked bytecode. -/
  | pub (s : Nat)
  /-- `Sum(cs)`: the sum of the coordinates `cs`. -/
  | sum (cs : List Coord)
  deriving Inhabited, BEq

namespace Coord

/-- `Coord::value`: a table coordinate's value on a row whose column `i` is `col i`, the sum folded
from zero as `Iterator::sum` folds it. `Index` and `Public` are unreachable there (a framework
block's coordinates), `0` here. -/
def value (col : Nat → K) : Coord → K
  | .const c => c
  | .col i => col i
  | .scaled i c => c * col i
  | .prod i j c => c * col i * col j
  | .sum cs => (cs.map fun c ↦ c.value col).foldl (· + ·) 0
  | .index => 0
  | .pub _ => 0

end Coord

/-- `offset_coord`: a table's local coordinate on the table's global columns, from `base`. -/
def offsetCoord (base : Nat) : Coord → Coord
  | .col i => .col (base + i)
  | .scaled i k => .scaled (base + i) k
  | .prod i j k => .prod (base + i) (base + j) k
  | .sum cs => .sum (cs.map fun c ↦ offsetCoord base c)
  | .const c => .const c
  | .index => .index
  | .pub s => .pub s

/-- `tables::coord`'s coordinate of one term with coefficient `c`: its `K` limb `c.c0`, a constant,
a column (coefficient one), a scaled column, or a scaled product. A monomial of degree three or more
panics in the Rust (`unreachable!`), as does a coefficient outside `K` (`assert!`); a flush form has
neither (`tables_shaped`), and the junk coordinate `Sum([])` stands for the panic. -/
def coordTerm (t : List Nat × E) : Coord :=
  let c := t.2.c0
  match t.1 with
  | [] => .const c
  | [i] => if c = 1 then .col i else .scaled i c
  | [i, j] => .prod i j c
  | _ => .sum []

/-- `tables::coord`: a form as a coordinate, its terms with a nonzero coefficient, one term as
itself, any other number as their `Sum`. -/
def coordOf (f : Form) : Coord :=
  match (f.terms.filter fun t ↦ t.2 != 0).map coordTerm with
  | [t] => t
  | ts => .sum ts

/-! ## The coordinate's value is the form's -/

/-- An element of `E` that lies in `K`. -/
def InK (x : E) : Prop := ∃ a : K, ofK a = x

/-- A form the Rust's `coord` turns into a coordinate without panicking: every monomial of degree at
most two, every coefficient in `K`. -/
def Shaped (f : Form) : Prop := ∀ t ∈ f.terms, t.1.length ≤ 2 ∧ InK t.2

theorem InK.ofK_c0 {x : E} (h : InK x) : ofK x.c0 = x := by
  obtain ⟨a, rfl⟩ := h
  rw [E.c0_ofK]

private theorem ofK_one : ofK 1 = 1 := map_one ofKHom

private theorem ofK_add (a b : K) : ofK (a + b) = ofK a + ofK b := map_add ofKHom a b

private theorem ofK_mul (a b : K) : ofK (a * b) = ofK a * ofK b := map_mul ofKHom a b

private theorem ofK_zero : ofK 0 = 0 := map_zero ofKHom

/-- `foldl (+)` from `a` is `a` plus the sum from zero. -/
private theorem foldl_add_eq {α : Type} [AddCommMonoid α] (l : List α) (a : α) :
    l.foldl (· + ·) a = a + l.foldl (· + ·) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, List.foldl_cons, ih, ih (0 + x), zero_add, add_assoc]

/-- `ofK` maps a sum folded from zero to the sum of the images. -/
private theorem ofK_foldl_add (l : List K) :
    ofK (l.foldl (· + ·) 0) = (l.map ofK).foldl (· + ·) 0 := by
  induction l with
  | nil => exact ofK_zero
  | cons x l ih =>
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, foldl_add_eq, foldl_add_eq (l.map ofK),
      zero_add, zero_add, ofK_add, ih]

/-- A monomial's product folded from coefficient `0` is `0`. -/
private theorem foldl_mul_zero (m : List Nat) (column : Nat → E) :
    m.foldl (fun acc i ↦ acc * column i) 0 = 0 := by
  induction m with
  | nil => rfl
  | cons i m ih => rw [List.foldl_cons, zero_mul, ih]

/-- A shaped term's coordinate is the term's value. -/
theorem value_coordTerm (t : List Nat × E) (hd : t.1.length ≤ 2) (hk : InK t.2) (col : Nat → K) :
    ofK ((coordTerm t).value col) = t.1.foldl (fun acc i ↦ acc * ofK (col i)) t.2 := by
  obtain ⟨m, c⟩ := t
  have hc : ofK c.c0 = c := hk.ofK_c0
  match m, hd with
  | [], _ => simp only [coordTerm, Coord.value, List.foldl_nil, hc]
  | [i], _ =>
    simp only [coordTerm, List.foldl_cons, List.foldl_nil]
    split
    · next h1 => rw [Coord.value, ← hc, h1, ofK_one, one_mul]
    · rw [Coord.value, ofK_mul, hc]
  | [i, j], _ => simp only [coordTerm, Coord.value, List.foldl_cons, List.foldl_nil, ofK_mul, hc]

/-- The value of `coordOf f` is the sum of its terms' coordinates' values, from zero. -/
private theorem value_coordOf_eq (f : Form) (col : Nat → K) :
    (coordOf f).value col =
      (((f.terms.filter fun t ↦ t.2 != 0).map coordTerm).map fun c ↦ c.value col).foldl
        (· + ·) 0 := by
  unfold coordOf
  split
  · next t h => rw [h, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, zero_add]
  · rw [Coord.value]

/-- **A shaped form's coordinate is the form**: at a row of `K` words, `coordOf f`'s value is
`f`'s. -/
theorem value_coordOf (f : Form) (hf : Shaped f) (col : Nat → K) :
    ofK ((coordOf f).value col) = f.evaluate fun i ↦ ofK (col i) := by
  let term := fun t : List Nat × E ↦ t.1.foldl (fun acc i ↦ acc * ofK (col i)) t.2
  have hfilter : ∀ ts : List (List Nat × E), (∀ t ∈ ts, t.1.length ≤ 2 ∧ InK t.2) →
      (((ts.filter fun t ↦ t.2 != 0).map coordTerm).map fun c ↦ ofK (c.value col)).foldl
        (· + ·) 0 = (ts.map term).foldl (· + ·) 0 := by
    intro ts hts
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      have ih := ih fun t' ht' ↦ hts t' (List.mem_cons_of_mem t ht')
      have ht := hts t List.mem_cons_self
      rw [List.filter_cons]
      by_cases h0 : t.2 = 0
      · have hz : term t = 0 := by
          change t.1.foldl _ t.2 = 0
          rw [h0]; exact foldl_mul_zero t.1 _
        simp only [h0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.map_cons,
          List.foldl_cons]
        rw [foldl_add_eq (List.map term ts), ← ih, hz, zero_add, zero_add]
      · have hne : (t.2 != 0) = true := bne_iff_ne.mpr h0
        simp only [hne, ↓reduceIte, List.map_cons, List.foldl_cons]
        rw [foldl_add_eq, foldl_add_eq (List.map term ts), ih, value_coordTerm t ht.1 ht.2]
  rw [value_coordOf_eq, ofK_foldl_add, List.map_map, Form.evaluate, sumE]
  exact hfilter f.terms hf

/-- `offset_coord` reads the columns from `base` on. -/
theorem value_offsetCoord (base : Nat) (col : Nat → K) :
    ∀ c : Coord, (offsetCoord base c).value col = c.value fun i ↦ col (base + i)
  | .const _ | .col _ | .scaled _ _ | .prod _ _ _ | .index | .pub _ => by
    simp only [offsetCoord, Coord.value]
  | .sum cs => by
    have h : ∀ c ∈ cs, (offsetCoord base c).value col = c.value fun i ↦ col (base + i) :=
      fun c _ ↦ value_offsetCoord base col c
    simp only [offsetCoord, Coord.value, List.map_map]
    congr 1
    exact List.map_congr_left h

/-- **A table's coordinate is its form on the table's columns**: the form made a coordinate and
moved to the global columns from `base`, at a row of `K` words, is the form at the table's
row. -/
theorem value_offsetCoord_coordOf (base : Nat) (f : Form) (hf : Shaped f) (col : Nat → K) :
    ofK ((offsetCoord base (coordOf f)).value col) = f.evaluate fun i ↦ ofK (col (base + i)) := by
  rw [value_offsetCoord, value_coordOf f hf]

end ProverAsm.Model.Layout

end
