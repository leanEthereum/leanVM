/-
  LeanVM.Compiler.Piece

  What placement and emission give of a program's functions, as data (`FnOut`), and what the assembly reads of it.
-/

module

public import LeanVM.Compiler.Assemble
public import LeanVM.Compiler.Place

/-!
# A program's functions as data

`FnOut` records what placement and emission give of one function: the jump tables' length after it, the shared tables it
makes, the jump table slots it fills, its frame and code sizes. From the records of a program's functions, `tablesEnd`
is the jump tables after them, `layoutInfo` of `infoOfOuts` their layout, `slotsOfOuts` the jump tables' slots, and
`slotsOk`, `seenOk` and `progChecks` are the checks of the slots and of the names. `Sound/Assembled.lean` proves what they say.
-/

namespace LeanVM.Compiler

open LeanVM.Core

@[expose] public section

/-- What placement and emission give of one function, recorded as data. -/
structure FnOut where
  /-- The jump tables' length after it. -/
  len : Nat
  /-- The shared tables it made, the last first. -/
  shared : List (List FnId × Nat)
  /-- The jump table slots it fills: slot, and the index of the instruction in its code. -/
  fills : List (Nat × Nat)
  /-- Its frame size. -/
  frame : Nat
  /-- Its number of instructions. -/
  size : Nat
  deriving Inhabited

/-- The jump tables after a function that gives `o`. -/
def Tables.after (t : Tables) (o : FnOut) : Tables := ⟨o.len, o.shared ++ t.shared⟩

/-- A lowered function as the layout reads it: name, number of instructions, frame size. -/
def infoOf (f : Lowered) : FnId × Nat × Nat := (f.id, f.code.size, f.frameSize)

/-- The layout of functions given by `infoOf`, with no table of powers (`Layout.pow` computes
them): `layout`'s, but for its table (`layout_eq_info`). -/
def layoutInfo (info : List (FnId × Nat × Nat)) (tablesBase : Nat) : Layout :=
  let (entry, frame, total) := info.foldl (init := (({} : FMap Nat), ({} : FMap Nat), 0))
    fun (entry, frame, pc) (n, size, fs) => (entry.insert n pc, frame.insert n fs, pc + size)
  { entry, frame, tablesBase, sentinel := nextPow2 (total + 1) - 1, gpow := #[] }

/-- The jump table slots a function gives `o` fills, as `lowerProgram` lists them. -/
def fillsOfOut (tf : TracedFn) (o : FnOut) : List Fill :=
  o.fills.map fun x => (x.1, KVal.at tf.core.id x.2)

/-! ## A program's tables, layout and slots -/

/-- The jump tables after every function. -/
def tablesEnd (os : List FnOut) : Tables := os.foldl Tables.after {}

/-- The frame size each function is resolved with: `main`'s, the first, holds the `n` slots of the
jump tables past its own cells (`withTables`). -/
def framesOf (n : Nat) : List FnOut → List Nat
  | [] => []
  | o :: os => (o.frame + n) :: os.map (·.frame)

/-- `main`'s frame size, where the jump tables start. -/
def baseOf (os : List FnOut) : Nat := (os.head?.map (·.frame)).getD 0

/-- What the layout reads of each function, `__jump_tables` first, when the functions `p` give
`os` and `__jump_tables` writes `early` slots. -/
def infoOfOuts (p : List TracedFn) (os : List FnOut) (early : Nat) : List (FnId × Nat × Nat) :=
  let n := (tablesEnd os).len
  (0, early, baseOf os + n) ::
    ((p.zip (framesOf n os)).zip os).map fun x => (x.1.1.core.id, x.2.size, x.1.2)

/-- The jump table slots the functions `p` fill when they give `os`. -/
def fillsOfOuts (p : List TracedFn) (os : List FnOut) : List Fill :=
  (p.zip os).flatMap fun x => fillsOfOut x.1 x.2

/-- The slots of the shared tables, as a list. -/
def entriesL (shared : List (List FnId × Nat)) : List (Nat × FnId) :=
  shared.reverse.flatMap fun (cs, first) => cs.zipIdx.map fun (c, j) => (first + j, c)

/-- The map of the jump table slots written, as `tableSlots` makes it, on lists. -/
def tableMapL (fills : List Fill) (entries : List (Nat × FnId)) : NMap KVal :=
  entries.foldl (fun m x => m.insert x.1 (.entry x.2))
    (fills.foldl (fun m x => m.insert x.1 x.2) {})

/-- The `len` slots of the map `m`, as `tableSlots` reads them. -/
def slotsFrom (m : NMap KVal) (len : Nat) : Array KVal :=
  ((List.range len).map fun i => (m.get? i).getD (.const 0 0 0)).toArray

/-- The jump tables' slots when the functions `p` give `os` (`lowerProgram`'s). -/
def slotsOfOuts (p : List TracedFn) (os : List FnOut) : Array KVal :=
  slotsFrom (tableMapL (fillsOfOuts p os) (entriesL (tablesEnd os).shared)) (tablesEnd os).len

/-- Whether the numbers are distinct, by a map of the numbers seen. -/
def natsDistinct (l : List Nat) : Bool :=
  go l {}
where
  go : List Nat → NMap Unit → Bool
    | [], _ => true
    | n :: ns, seen => !seen.contains n && go ns (seen.insert n ())

/-- The slots the functions giving `os` write: the slots their arms fill, then the slots of the
shared tables. -/
def slotKeys (os : List FnOut) : List Nat :=
  os.flatMap (fun o => o.fills.map (·.1)) ++
    (tablesEnd os).shared.reverse.flatMap fun x => (List.range x.1.length).map (x.2 + ·)

/-- **The slots are written once each**, and inside the tables: numbers only. -/
def slotsOk (os : List FnOut) : Bool :=
  let ks := slotKeys os
  natsDistinct ks && ks.all (· < (tablesEnd os).len)

/-- The checks `placeProgram` makes of the program before placing it. -/
def progChecks (p : List TracedFn) (loops : Loops) : Bool :=
  (p.map (·.core.id)).head? == some 1 && !(p.map (·.core.id)).contains 0 &&
    namesDistinct (p.map (·.core.id)) && !(loops[1]?).any (·.registered)

/-- No compiled function. -/
def noFunction : CompiledFunction := ⟨"", 0, 0, []⟩

/-- The program's function `f` finds the slots `o` fills written. -/
def fillsSeen (S : Slots) (f : FnId) (o : FnOut) : Bool := o.fills.all fun x => S.sees (S.keys.fn f) x.1

/-- Every function of the program finds the slots it fills written, and `__jump_tables` writes no slot past the last. -/
def seenOk (S : Slots) (p : List TracedFn) (os : List FnOut) : Bool :=
  Nat.ble S.early (tablesEnd os).len && (p.zip os).all fun x => fillsSeen S x.1.core.id x.2

/-- The function `f` finds the shared table `t` written. -/
def Slots.seesTable (S : Slots) (f : FnId) (t : List FnId × Nat) : Bool := S.seesRun (S.keys.fn f) t.2 t.1.length

end
end LeanVM.Compiler
