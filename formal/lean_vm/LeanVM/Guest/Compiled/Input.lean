/-
  LeanVM.Guest.Compiled.Input

  The guest as the back end's input, computed: the guest expanded with its trace, every value renamed as `coreProgram` names it. `lake exe guest-traced` writes it out and `lake exe guest-pieces` writes the pieces of its compilation.
-/

module

public import LeanVM.Frontend.Load
public import LeanVM.Compiler.Compile
public import LeanVM.Core.Renumber

/-!
# The guest's traced input, computed

`input` is what `Guest/Compiled/Traced.lean` denotes (`guestTraced`): the guest (`guests/lean_ethereum.py`) expanded with its trace (`Frontend.loadGuest`), each function's values renamed as `coreProgram` names them. A value of the core function becomes its number in `Fn.renumber` (`V.n i`), and a value only the trace names (a cell no statement reads) the next number past them, in the order the trace makes it. Each function carries its constant parameters (`withConstTable`).
-/

namespace LeanVM.Guest.Compiled.GuestInput

open LeanVM.Core LeanVM.Compiler

public section

/-- The renaming of function `f`'s values: its core values by `Fn.renumber`'s numbering, the
values only its trace names past them, in the trace's order. -/
def renamingOf (f : Fn) (trace : Array Event) : Std.HashMap V Nat := Id.run do
  let (m, t) := f.numbering
  let mut m := m
  let mut next := t.size
  for e in trace do
    let vs := match e with
      | .alloc vs _ => vs
      | .use v => [v]
      | .shift v _ => [v]
      | _ => []
    for v in vs do
      unless m.contains v do
        m := m.insert v next
        next := next + 1
  return m

/-- An event with its values renamed. -/
def renameEvent (r : V → V) : Event → Event
  | .alloc vs k => .alloc (vs.map r) k
  | .use v => .use (r v)
  | .shift v e => .shift (r v) e
  | e => e

/-- The guest's traced functions, renamed: the input `Guest/Compiled/Traced.lean` denotes. -/
def renamed (P : List TracedFn) : List TracedFn :=
  P.map fun tf =>
    let m := renamingOf tf.core tf.trace
    let r : V → V := fun v => V.n (m.getD v 0)
    { tf with core := tf.core.renumber, trace := tf.trace.map (renameEvent r) }

/-- A result, or the error thrown. -/
def orThrow {α : Type} : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError e)

/-- The traced input: the expanded guest renamed, with its constant parameters. Its core functions are those `guest-core` writes, the same expansion, renumbered. -/
def input : IO (List TracedFn) := do
  return withConstTable (renamed ((← LeanVM.Frontend.loadGuest).map (·.1)))

end
end LeanVM.Guest.Compiled.GuestInput
