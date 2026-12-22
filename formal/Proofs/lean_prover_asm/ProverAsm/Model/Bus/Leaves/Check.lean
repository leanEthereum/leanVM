import ProverAsm.Model.Bus.Leaves.Frame
import Fast.FieldCopy
import Fast.Copy

/-!
# The leaf builder on concrete buses

The three trees' leaves of `build_leaves`, on the framework blocks and the tables' blocks of
`busBlocks` (their coordinates as Rust coordinates), against `busFast`'s `stackA` leaves; their
products of four and sixteen against the leaves'; the runs of padding leaves against ones. Run on
the copies compiled with the fields' fast forms.
-/

fast_copy_modules_complete Spec.Prover.Bus ProverAsm.Model.Bus.Leaves

namespace ProverAsm.Model.Bus.Leaves.Check

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover

/-- A form's terms as one Rust coordinate, over global columns from `base`. -/
def coordOf (base : Nat) (f : Form) : Coord :=
  .sum (f.terms.map fun t ↦ match t.1 with
    | [] => .const t.2.c0
    | [i] => .scaled (base + i) t.2.c0
    | [i, j] => .prod (base + i) (base + j) t.2.c0
    | _ => .const 0)

/-- A table's bus block as the Rust's. -/
def blockOf (b : BusBlock) : Block :=
  ⟨b.logRows, b.rows, b.coordinates.map (coordOf (globalColumnBases.getD b.owner 0))⟩

def eAt (a : Nat) : E := ⟨K.ofBits (a * 0x9e3779b97f4a7c15 + 1), K.ofBits (a * 77 + 5), K.ofBits (a * 3)⟩

/-- Every global column, `2^h` entries. -/
def colsOf (h : Nat) : Array (Array K) :=
  Array.ofFn (n := globalColumnBases.getLast! + tableWidths.getLast!) fun c ↦
    Array.ofFn (n := 2 ^ h) fun z ↦ K.ofBits (c.1 * 1000003 + z.1 * 31 + 7)

/-- The stacked bytecode: `16` slots of `2^logBc` words, the first three zero. -/
def bytecodeOf (logBc : Nat) : List K :=
  (List.range (2 ^ busBits * 2 ^ logBc)).map fun i ↦
    if i < 3 * 2 ^ logBc then 0 else K.ofBits (i * 12345 + 9)

/-- The padded leaf `p`. -/
def at1 (L : Array E) (p : Nat) : E := L.getD p 1

def prodAt (L : Array E) (i : Nat) : E :=
  at1 L (4 * i) * at1 L (4 * i + 1) * (at1 L (4 * i + 2) * at1 L (4 * i + 3))

/-- One tree: the leaves, padded with ones, are `L`; the levels above are its products; its runs
of padding leaves are ones. -/
def checkTree (out : TreeLeaves) (L : Array E) : Bool :=
  let n := out.values.size
  let f4 := Array.ofFn (n := (n + 3) / 4) fun i ↦ prodAt L i.1
  out.values.all Option.isSome &&
    out.values.map (·.getD 0) ++ Array.replicate (L.size - n) 1 == L &&
    out.fours == f4.map some &&
    out.sixteens == (Array.ofFn (n := (n + 15) / 16) fun i ↦ prodAt f4 i.1).map some &&
    out.ones.all fun r ↦ (List.range' r.1 (r.2 - r.1)).all fun p ↦ at1 L p == 1

/-- The three trees of a bus of tables of log-heights `hs` and row counts `rs`, against
`busFast`'s leaves. -/
def check (logMem logBc : Nat) (hs rs : List Nat) : Bool :=
  let (tp, tl, tc) := busBlocks hs rs
  let bc := bytecodeOf logBc
  let layout : Layout := ⟨logMem, logBc, bc, tp, tl, tc, [], 0, 0, hs⟩
  let cols := colsOf (max (max logMem logBc) (hs.foldl max 0))
  let w := (List.range 16).map eAt
  let beta := eAt 99
  let fw := [0, logMem, logBc]
  let D := (busLayout fw tp).depth
  let pows := powsA gen (2 ^ max logMem logBc)
  let L₀ := stackA (sideLogs fw tp) (pushTabA cols layout pows beta w) D
  let L₁ := stackA (sideLogs fw tl) (pullTabA cols layout pows beta w) D
  let L₂ := stackA (sideLogs [] tc) (countTabA cols layout) D
  let sides := busSides (pushFramework logMem logBc ++ tp.map blockOf)
    (pullFramework logMem logBc ++ tl.map blockOf) (tc.map blockOf) w.toArray beta
  let pub := publicCols bc.toArray
  [L₀, L₁, L₂].zipIdx.all fun Ls ↦ checkTree (buildLeaves sides cols pub Ls.2) Ls.1

#guard check 3 2 [4, 5, 2, 0, 1, 4] [16, 20, 3, 1, 2, 9]
#guard check 6 5 [6, 3, 4, 2, 5, 4] [40, 8, 11, 4, 32, 16]

/-- One side of a block of `2^12` rows (two `CHUNK`s per task), a small block and a block of
`2^4` rows, against `stackA` of their leaves. -/
def checkChunks : Bool :=
  let cols : Array (Array K) := #[Array.ofFn (n := 2 ^ 12) fun z ↦ K.ofBits (z.1 * 7 + 1)]
  let w : Array E := #[eAt 1, eAt 2]
  let beta := eAt 3
  let blocks : List Block :=
    [⟨2, 3, [.index, .const (K.ofBits 5)]⟩, ⟨12, 3000, [.col 0, .const (K.ofBits 5)]⟩, ⟨4, 9, [.scaled 0 g, .index]⟩]
  let tab : Nat → Array E
    | 0 => Array.ofFn (n := 4) fun z ↦ if z.1 < 3 then beta + w[0]! * ofK (g ^ z.1) + w[1]! * ofK (K.ofBits 5) else 1
    | 1 => Array.ofFn (n := 2 ^ 12) fun z ↦
        if z.1 < 3000 then beta + w[0]! * ofK (colAt cols 0 z.1) + w[1]! * ofK (K.ofBits 5) else 1
    | _ => Array.ofFn (n := 2 ^ 4) fun z ↦
        if z.1 < 9 then beta + w[0]! * (ofK g * ofK (colAt cols 0 z.1)) + w[1]! * ofK (g ^ z.1) else 1
  let sizes := blocks.map (·.kappa)
  checkTree (buildLeaves [(blocks, layout blocks, w, beta)] cols #[] 0)
    (stackA sizes tab (stackOffsets sizes).2)

#guard checkChunks

-- A side without blocks: one identity leaf, its levels the identity.
#guard
  let out := buildLeaves [([], layout [], #[], 0)] #[] #[] 0
  out.values == #[some 1] && out.fours == #[some 1] && out.sixteens == #[some 1] && out.ones == []

end ProverAsm.Model.Bus.Leaves.Check
