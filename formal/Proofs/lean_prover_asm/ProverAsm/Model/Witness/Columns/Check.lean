import ProverAsm.Model.Witness.Columns.Model
import Fast.FieldCopy
import Fast.Copy

/-!
# The witness build on concrete runs

Synthetic rows of every table, a memory image with read counts and bytecode counters, and the
`KECCAK` steps' input blocks, at the verifier's layout of their sizes: the stack and the columns
`build` writes against `colsOf` and `stackArray`. A memory of `2^3` cells takes the small path, one
of `2^11` cells two blocks at every chunk size. Each check runs on the copies of the
specification's columns and of the model compiled with the fields' and Keccak's fast forms.
-/

fast_copy_modules_complete Spec.Prover.Columns ProverAsm.Model.Witness.Columns

namespace ProverAsm.Model.Witness.Columns.Check

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Prover

/-- A pseudo-random word of three indices. -/
def word (a b c : Nat) : K := K.ofBits ((a * 1000003 + b * 7919 + c * 104729 + 1) * 2654435761 % 2 ^ 64)

/-- The rows: `rows[t]` rows of table `t`, at its width. -/
def tabsOf (rows : List Nat) : Array (Array (Array K)) :=
  Array.ofFn (n := 6) fun t ↦ Array.ofFn (n := rows.getD t 0) fun x ↦
    Array.ofFn (n := tableWidths.getD t 0) fun i ↦ word t x i

/-- Cell `i`'s read count. -/
def memCount (i : Nat) : Nat := i % 7

/-- Bytecode slot `i`'s count. -/
def bcCount (i : Nat) : Nat := (3 * i + 1) % 5

/-- The memory image. -/
def img (κ : Nat) : MemoryImage κ := fun x ↦ ⟨word 7 x.val 0, word 7 x.val 1, word 7 x.val 2⟩

/-- The rows of the run: the tables, the cells' counters `g^count`, two bytecode slots'. -/
def acc (κ : Nat) (rows : List Nat) : Rows :=
  ⟨tabsOf rows, Array.ofFn (n := 2 ^ κ) fun i ↦ g ^ memCount i.val,
    Array.ofFn (n := 2) fun i ↦ g ^ bcCount i.val⟩

/-- The layout of a 32-word bytecode (two instructions' tuples). -/
def layout? (κ : Nat) (rows : List Nat) : Option Layout :=
  buildLayout (List.replicate 32 0) κ rows

/-- The run: the memory in one page, the counters, the `KECCAK` rows' input blocks. -/
def run (κ : Nat) (rows : List Nat) : Run :=
  let R := (tabsOf rows).getD 5 #[]
  ⟨⟨#[Array.ofFn (n := 2 ^ κ) fun i ↦ ⟨img κ i, memCount i.val⟩], 2 ^ κ⟩, 2 ^ κ, 2, 8,
    Array.ofFn (n := 2) fun i ↦ bcCount i.val, R.size,
    Array.ofFn (n := R.size) fun x ↦ inState R x.val⟩

/-- `build` at chunks of `chunk` blocks, every table's columns `colsOf`'s, against `colsOf` and
`stackArray`. -/
def check (chunk κ : Nat) (rows : List Nat) : Bool :=
  match layout? κ rows with
  | none => false
  | some L =>
    let cols := colsOf (img κ) (acc κ rows) L.tableLogHeights
    let fill := fun t i ↦ cols.getD (globalColumnBases.getD t 0 + i) #[]
    match build chunk fill (run κ rows) (StackLayout.ofLayout L) with
    | none => false
    | some w =>
      w.columns (StackLayout.ofLayout L) == cols &&
        stackArray L cols == w.q ++ Array.replicate (2 ^ L.stackLog - w.q.size) 0

#guard check 1 3 [3, 0, 5, 2, 1, 4]
#guard check 1 11 [1, 2, 0, 9, 4, 0]
#guard check 2 11 [17, 1, 1, 1, 1, 513]

end ProverAsm.Model.Witness.Columns.Check
