/-
  LeanVM.Dsl.Program

  A program list of embedded functions, elaborated into the back end's input: every function the
  compiler lowers, in its order, with its trace and its source lines.
-/

module

public import LeanVM.Dsl.Builder
public import Std.Data.HashMap
public import Std.Data.HashSet

/-!
# The program, elaborated

A program list (`LeanVM.Guest.Program.program` for the guest) names the functions a program lowers
whatever it runs: `main` first, then the others in the program's order, each with the `Const`
instances it reaches. `assemble` elaborates every one of them (`GFn.elab`: the function, then the
loop helpers it made, named `__loop{k}_{f}` as the compiler names them, `B.loopName`) and orders
them as the compiler's queue does: the listed functions, then, walking the queue in order, each
function's callees in the order its body names them, each the first time it is named.

A value a function uses and does not make (`unmade`), a callee no listed function elaborates, a listed function nothing
reaches, and two different functions of one name are errors: the list names exactly what the program runs. Function `i` of the
order (from `0`) has the index `i + 1` (`FnId`, as the compiled program numbers it, `main` the first): every
call, named while elaborating by its callee's name's code (`fnCode`), is renumbered so (`Stmt.renumber`).
-/

namespace LeanVM.Dsl.Program

open LeanVM.Core LeanVM.Compiler LeanVM.Dsl

@[expose] public section

/-- The functions statements call, in order: a branch's zero block before its other one, a
`match`'s arms in order. -/
partial def callees : List Core.Stmt → List FnId
  | [] => []
  | s :: ss => (match s with
      | .call f _ _ => [f]
      | .callIf _ f _ => [f]
      | .dispatch _ fs _ _ => fs
      | .ite _ z nz => callees z ++ callees nz
      | .match_ _ arms => arms.flatMap callees
      | _ => []) ++ callees ss

/-- A statement with each callee `f` renamed `r f`. -/
partial def Stmt.renumber (r : FnId → FnId) : Core.Stmt → Core.Stmt
  | .ite c z nz => .ite c (z.map (Stmt.renumber r)) (nz.map (Stmt.renumber r))
  | .match_ x arms => .match_ x (arms.map (·.map (Stmt.renumber r)))
  | .call f args rets => .call (r f) args rets
  | .callIf c f args => .callIf c (r f) args
  | .dispatch x fs args rets => .dispatch x (fs.map r) args rets
  | s => s

/-- The values a statement names itself, not its blocks. -/
def ownVals : Core.Stmt → List V
  | .ite c _ _ => [c]
  | .match_ x _ => [x]
  | s => s.vals

/-- Where the statement begins whose `emit` is event `i` of the trace `es`: before its blocks. -/
def beginsAt (es : Array Event) (i : Nat) (depth : Nat := 0) : Nat :=
  match i with
  | 0 => 0
  | i + 1 => match es[i]?, depth with
    | some .leave, _ => beginsAt es i (depth + 1)
    | some .enter, d + 1 => beginsAt es i d
    | _, d + 1 => beginsAt es i (d + 1)
    | _, 0 => i + 1

/-- The source line of the first statement naming a value that is no parameter and that the function does not make, if
there is one: `noValue`. -/
def unmade (e : Elab) : Option SrcLine := do
  let made : Std.HashSet V := e.1.trace.foldl (init := .ofList e.1.core.params) fun made ev =>
    match ev with
    | .alloc vs _ => made.insertMany vs
    | _ => made
  let j ← (postOrder e.1.core.body).findIdx? fun s => (ownVals s).any (!made.contains ·)
  let emits := (List.range e.1.trace.size).filter fun i => (e.1.trace[i]?).any isEmit
  let start := beginsAt e.1.trace (emits.getD j 0)
  return ((e.2.filter (·.1 ≤ start)).back?.map (·.2)).getD {}

/-- The program `prog` lists, elaborated: every function the compiler lowers, in its order, each
with its trace and its source lines. With `from_ := some f`, the program is the functions `f`
reaches, the others listed with it left out: a `main` over a library's functions. -/
def assemble (prog : List (String × List GFn)) (from_ : Option String := none) :
    Except String (List Elab) := do
  -- each function by its name's code, `Fn.id` while elaborating (`GFn.core`)
  let mut byCode : Std.HashMap FnId Elab := {}
  for (_, fs) in prog do
    for f in fs do
      for e in f.elab do
        if let some l := unmade e then
          throw s!"`{e.1.name}`{if l.line == 0 then "" else s!", {l.file}:{l.line}"}: a value the function does not \
            have: an index or a slice past the end of its buffer, a `mul_range` that ends before it starts, a bound \
            `< 0`, a default never set, or, in a loop, a value of the enclosing function it does not carry"
        let n := e.1.core.id
        match byCode[n]? with
        | some old =>
            unless old.1.core == e.1.core do throw s!"two different functions are named `{e.1.name}`"
        | none => byCode := byCode.insert n e
  let roots : List FnId := match from_ with
    | some f => [fnCode f]
    | none => prog.filterMap fun (p : String × List GFn) => p.2.head?.map (fnCode ·.name)
  let mut order : Array FnId := #[]
  let mut seen : Std.HashSet FnId := {}
  for r in roots do
    if seen.contains r then throw s!"`{codeName r}` is listed twice"
    order := order.push r
    seen := seen.insert r
  let mut i := 0
  while h : i < order.size do
    let f := order[i]
    let some e := byCode[f]? | throw s!"no listed function elaborates `{codeName f}`"
    for c in callees e.1.core.body do
      unless seen.contains c do
        unless byCode.contains c do
          throw s!"`{codeName f}` calls `{codeName c}`, which no listed function elaborates"
        order := order.push c
        seen := seen.insert c
    i := i + 1
  if from_.isNone then
    for (n, e) in byCode.toList do
      unless seen.contains n do throw s!"`{e.1.name}` is listed or elaborated, and nothing reaches it"
  let ids : Std.HashMap FnId FnId := order.zipIdx.foldl (fun m (c, j) => m.insert c (j + 1)) {}
  let r := fun c => ids.getD c 0
  return order.toList.filterMap fun c => (byCode[c]?).map fun (t, l) =>
    ({ t with core := { t.core with id := r c, body := t.core.body.map (Stmt.renumber r) } }, l)

/-- The program `prog` lists, as the back end's input. -/
def traced (prog : List (String × List GFn)) : Except String (List TracedFn) :=
  (assemble prog).map (·.map (·.1))

end
end LeanVM.Dsl.Program
