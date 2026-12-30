import LeanVM.Compiler.Compile
import LeanVMTests.Programs.Support

/-!
# Programs the builder refuses

A value a function uses and does not have is an error of `Dsl.Program.assemble`, which names the function and the line
of the statement using it.
-/

namespace LeanVMTests.Programs.Refused

open LeanVM.Core LeanVM.Dsl LeanVMTests.Programs

/-- `f(x, y)` running `body`, called by `main`, at line 5. -/
def calling (body : Word → Word → B Unit) (extra : List (String × List GFn) := []) :
    List (String × List GFn) :=
  let f : GFn :=
    { name := "f", arity := 2, rets := 0, body := fun ps => do B.line 5; body ⟨ps[0]!⟩ ⟨ps[1]!⟩; return [] }
  [("main", [mainOf do B.callInto "f" (← args [1, 2]) []]), ("f", [f])] ++ extra

/-- Whether the function `name` is refused for a value it does not have, at line 5. -/
def refused (body : Word → Word → B Unit) (name : String := "f")
    (extra : List (String × List GFn) := []) : Bool :=
  match Program.assemble (calling body extra) with
  | .error e => e.startsWith s!"`{name}`, :5: a value the function does not have"
  | .ok _ => false

/-- Whether the program assembles and compiles. -/
def accepted (body : Word → Word → B Unit) (extra : List (String × List GFn) := []) : Bool :=
  ((Program.assemble (calling body extra)).bind fun fns =>
    LeanVM.Compiler.compileTraced (fns.map (·.1))).toOption.isSome

-- a loop's body reading a parameter, a value, a frame cell or the counter of the function around it
#guard accepted fun x y => do
  for i in mul_range 1 (GEN ^ 3) carrying x, y do assert i * x != y
#guard refused (name := "__loop0_f") fun x y => do
  for i in mul_range 1 (GEN ^ 3) carrying x do B.line 5; assert i * x != y
#guard refused (name := "__loop0_f") fun x y => do
  let z ← val (x * y)
  for i in mul_range 1 (GEN ^ 3) do B.line 5; assert i != z
#guard refused (name := "__loop0_f") fun x _ => do
  let r ← B.stackBuf 2
  r[1] := x
  for i in mul_range 1 x do B.line 5; assert i != r[1]
#guard refused (name := "__loop0___loop0_f") fun _ _ => do
  for i in mul_range 1 (GEN ^ 3) do
    for j in mul_range 1 (GEN ^ 3) do B.line 5; assert i != j

-- a frame run read, written or sliced past its end
#guard accepted fun x _ => do
  let r ← B.stackBuf 2
  r[1] := x
  hint_witness r[0:1] "s"
#guard refused fun x _ => do
  let r ← B.stackBuf 2
  assert r[2] == x
#guard refused fun x _ => do
  let r ← B.stackBuf 2
  r[2] := x
#guard refused fun _ _ => do
  let r ← B.stackBuf 2
  hint_witness r[1:3] "s"

-- a heap buffer, the same; an index with a runtime part by its constant offset
#guard accepted fun x _ => do
  let b ← B.heap 2
  b[GEN * x] := x
  hint_witness b[0:2] "s"
#guard refused fun x _ => do
  let b ← B.heap 2
  assert b[GEN ^ 2] == x
#guard refused fun x _ => do
  let b ← B.heap 2
  b[GEN ^ 2 * x] := x
#guard refused fun _ _ => do
  let b ← B.heap 2
  hint_witness b[1:3] "s"

#guard refused fun x _ => do
  let b ← B.heap 2
  assert b[GEN * GEN ^ 5 * x] == x
#guard accepted fun x _ => do
  let b ← B.heap 2
  b[(GEN ^ 0) ^ 5] := x
#guard refused fun x _ => do
  let b ← B.heap 2
  assert b[(GEN ^ 1) ^ 5] == x
#guard refused fun x _ => do
  let b ← B.heap 2
  assert b[GEN ^ 5 * (3 : Ex) ^ 0] == x

-- an `addr` pointer read at a constant offset, inside the run and past its end
#guard accepted fun x _ => do
  let r ← B.stackBuf 2
  r[0] := x
  let p ← B.addr r
  let y ← val p[GEN ^ 0]
  assert y == x
#guard refused fun x _ => do
  let r ← B.stackBuf 2
  let p ← B.addr r
  assert p[GEN ^ 2] == x
#guard refused fun x _ => do
  let r ← B.stackBuf 2
  r[0] := x
  r[1] := x
  let p ← B.addr r
  let _ ← B.shifted p 0
  assert p[GEN ^ 2] == x
#guard refused fun x _ => do
  let r ← B.stackBuf 2
  let p ← B.addr r
  assert p[GEN ^ 2 * x] == x

-- `guest_fn` preserves `HeapBuf n` in `call` and checks `StackBuf n` lengths
guest_fn takeHeap (b : HeapBuf 4) : Unit := do
  b[GEN ^ 3] := 1

example : HeapBuf 4 → B Unit := takeHeap.call

#guard accepted (extra := [("take_heap", [takeHeap])]) fun _ _ => do
  let b ← B.heap 4
  takeHeap.call b

guest_fn takeRuns (a : StackBuf 2) (b : StackBuf 4) : Unit := do
  assert a[1] == b[3]

#guard accepted (extra := [("take_runs", [takeRuns])]) fun _ _ => do
  let a ← B.stackBuf 2
  let b ← B.stackBuf 4
  takeRuns.call a b
#guard refused (extra := [("take_runs", [takeRuns])]) fun _ _ => do
  let a ← B.stackBuf 2
  let b ← B.stackBuf 4
  takeRuns.call b a

-- a branch's condition and a match's selector, whose blocks have lines of their own
#guard refused fun x _ => do
  let r ← B.stackBuf 2
  vm_if r[5] == 0 then
    B.line 6
    assert x == 1
  else
    B.line 7
    assert x == 2
#guard refused fun x _ => do
  let r ← B.stackBuf 2
  vm_match log r[5] into t = [_] for j < 2 =>
    B.line 6
    t[0] := x * (j : Ex)

-- a loop over nothing emits nothing
#guard accepted fun _ _ => do
  for _ in mul_range (GEN ^ 5) (GEN ^ 5) do assert 1 == 0

-- a loop that ends before it starts, an empty bound, a default never set
#guard refused fun _ _ => do
  for _ in mul_range (GEN ^ 5) (GEN ^ 3) do assert 1 == 1
#guard refused fun x _ => do assert log x < 0
#guard refused fun x _ => do assert x == (default : Word)

end LeanVMTests.Programs.Refused
