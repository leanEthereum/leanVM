import LeanVM.Compiler.Place

/-!
# What `Place` refuses of calls

Hand-built traced functions, placed by `placeProgram` after a `main` that returns at once. No value is made in their
bodies, so the trace of each is one `emit` a statement.

A loop helper's closing call is placed only as the call into the next frame of a run reserved at once (`loopNext`), and
a fused `match` of calls takes no loop helper as a callee.
-/

open LeanVM.Core LeanVM.Compiler

namespace LeanVMTests.Compiler.Place

def v (n : Nat) : V := ⟨[], 0, n⟩

/-- A function that returns no word; `reserved` says its frames are reserved in one run, if it is a loop helper. -/
def fn (id : FnId) (name : String) (params : List V) (body : List Stmt) (reserved : Bool := false) : TracedFn :=
  { core := ⟨id, params, body⟩, trace := (body.map fun _ => Event.emit).toArray, rets := 0, loop := (reserved, none),
    name }

/-- What `placeProgram` says of `main` and the functions `fns` after it: `none` if it places them. -/
def refusal (fns : List TracedFn) : Option String :=
  match placeProgram (fn 1 "main" [] [.ret []] :: fns) with
  | .ok _ => none
  | .error e => some e

/-! ## A loop helper's closing call -/

/-- The loop helper `2`, of one parameter, its body its closing call. -/
def helper (reserved : Bool) : TracedFn := fn 2 "__loop0_main" [v 0] [.callIf (v 0) 2 [v 0], .ret []] reserved

#guard refusal [helper true] == none
#guard refusal [helper false] ==
  some "in __loop0_main: a closing call of a loop whose frames are not reserved in one run: there is no tail call"

/-! ## A fused `match` of calls -/

/-- The function `3` dispatches on its parameter into the function `2`, of the name `callee`. -/
def dispatching (callee : String) (reserved : Bool := false) : List TracedFn :=
  [fn 2 callee [] [.ret []] reserved, fn 3 "g" [v 0] [.dispatch (v 0) [2] [] [], .ret []]]

#guard refusal (dispatching "f") == none
#guard refusal (dispatching "__loop0_g") == some "in g: a dispatch into a loop helper"
#guard refusal (dispatching "__loop0_g" true) == some "in g: a dispatch into a loop helper"

end LeanVMTests.Compiler.Place
