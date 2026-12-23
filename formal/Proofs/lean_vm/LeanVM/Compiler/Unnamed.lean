/-
  LeanVM.Compiler.Unnamed

  The values of a function's trace that its core function never names, marked so that they take
  no frame cell.
-/

module

public import LeanVM.Compiler.Trace
public import Std.Data.HashSet
public import LeanVM.Core.Renumber

/-!
# Values no statement names

A function's expansion makes values its core function never names: the destination of an `inline_fn`
call whose return aliases a run or an address, a `StackBuf` cell never read, the site of an
`inline_fn` call. No instruction or hint touches a cell such a value takes. `markUnnamedLines` rewrites the
trace so that it takes none: each `alloc` event of `Kind.cell` is split into its maximal segments of
values the core function names (`namedVals`: its parameters and `Stmt.valsList` of its body), which
stay `Kind.cell`, and of values it does not, which become `Kind.unnamed`. Placement gives
consecutive `Kind.cell` events consecutive cells, so a run of named values keeps its cells
consecutive, and the values of the trace, in order, are unchanged.

The decision reads the core function alone, and no value it names is marked: placement keeps a cell for every
value a statement names. The trace is advice (`Compiler/Trace.lean`): no proof depends on the pass.
-/

namespace LeanVM.Compiler

open LeanVM.Core

@[expose] public section

/-- The values a core function names: its parameters and every value of its statements. -/
def namedVals (f : Fn) : Std.HashSet V :=
  Std.HashSet.ofList (f.params ++ Stmt.valsList f.body)

/-- A list's maximal segments of values on one side of `p`, each with its side. -/
def segments (p : V → Bool) : List V → List (Bool × List V)
  | [] => []
  | v :: vs =>
      match segments p vs with
      | (b, s) :: rest => if p v == b then (b, v :: s) :: rest else (p v, [v]) :: (b, s) :: rest
      | [] => [(p v, [v])]

/-- An event, the values of a `Kind.cell` allocation that `p` rejects marked `Kind.unnamed`. -/
def markEvent (p : V → Bool) : Event → List Event
  | .alloc vs .cell => (segments p vs).map fun x => .alloc x.2 (if x.1 then .cell else .unnamed)
  | e => [e]

/-- What replaces each event of the trace under `markUnnamedLines`. -/
def markUnnamedParts (f : Fn) (trace : Array Event) : List (List Event) :=
  let named := namedVals f
  trace.toList.map (markEvent named.contains)

/-- `markUnnamedLines f trace`, and the source lines of the function's statements, `(n, line)` with
`n` the events of the trace before the statement, moved to its positions: the pass run once. -/
def markUnnamedLines (f : Fn) (trace : Array Event) (lines : Array (Nat × SrcLine)) :
    Array Event × Array (Nat × SrcLine) :=
  let parts := markUnnamedParts f trace
  (parts.flatten.toArray, partsLines parts lines)

end
end LeanVM.Compiler
