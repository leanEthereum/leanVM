/-
  LeanVM.Frontend.Lower.Call

  The call boundary: arguments in, return values out, and the two ways a callee can disappear
  into its caller (`crates/zkdsl_compiler/src/lower/call.rs` at leanVM `bf12670566`).
-/

module

public import LeanVM.Frontend.Lower.Mem

/-!
# Calls

Every frame is laid out by `Abi`, and caller and callee must agree on the arity. A `Const`
parameter specializes its callee per constant tuple; an `@inline` callee expands into the caller's
frame, where only the name bindings reset.
-/

namespace LeanVM.Frontend.Lower

open LeanVM.Frontend.Source

@[expose] public section

/-- A function by name: an original definition first, else one the queue generated
(`callee_def`). -/
def calleeDef (callee : String) : M (Option Func) := do
  match (← read).defs[callee]? with
  | some f => return some f
  | none => return (← get).queue.find? (·.name == callee)

/-- The literal a `Const` parameter takes (`const_arg`). -/
def constArg (a : Expr) : M (Option Expr) := do
  match a with
  | .lit n => return some (.lit n)
  | .gen => return some (.gpow 1)
  | .gpow k => return some (.gpow k)
  | other => return (← tryConstInt other).map .lit

/-- The substitutions of a call's `Const` arguments (`const_substs`). -/
def constSubsts (def_ : Func) (args : List Expr) : M (Except String (List (String × Expr))) := do
  if args.length != def_.params.length then return .error s!"call to `{def_.name}`: wrong arity"
  let mut substs := #[]
  for (p, a) in def_.params.zip args do
    if p.kind == .const then
      match ← constArg a with
      | some c => substs := substs.push (p.name, c)
      | none => return .error s!"argument for Const parameter `{p.name}` of `{def_.name}` must be a compile-time \
constant, got `{a.debug}`"
  return .ok substs.toList

/-- Rejects a call binding other than `callee`'s number of returns (`check_returns`). -/
def checkReturns (callee : String) (n : Nat) : M Unit := do
  if let some d := (← read).defs[callee]? then
    if d.returnShapes.length != n then
      fail s!"`{callee}` returns {d.returnShapes.length} values, call binds {n}"

/-- Monomorphize a callee with `Const` parameters, queued once per constant tuple
(`specialize`). -/
def specialize (callee : String) (args : List Expr) : M (String × List Expr) := do
  if callee == "main" then fail "`main` is the entry point, so it cannot be called"
  let some d := (← read).defs[callee]? | return (callee, args)
  if !d.hasConstParams then return (callee, args)
  let substs ← match ← constSubsts d args with
    | .ok s => pure s
    | .error e => fail e
  let mut name := s!"{callee}_"
  for (_, c) in substs do
    match c with
    | .lit n => name := name ++ s!"_L{n}"
    | .gpow k => name := name ++ s!"_G{k}"
    | _ => throw "internal error: a Const argument neither a literal nor a g-power"
  let runtime := (d.params.zip args).filter (·.1.kind != .const)
  if !(← get).queue.any (·.name == name) then
    if (← get).queue.size ≥ 10000 then fail "Const specialization explosion (recursive constants?)"
    let f : Func := {
      name := name
      params := runtime.map (·.1)
      returnShapes := d.returnShapes
      body := substBody d.body substs
      inline := false }
    modify fun s => { s with queue := s.queue.push f }
  return (name, runtime.map (·.2))

/-- Lower a call into the caller's return cells `dsts` (`lower_call`). -/
def lowerCall (R : Rec) (callee : String) (args : List Expr) (cond : Option Off) (dsts : List Off)
    (tail : Bool) : M Unit := do
  match (← calleeDef callee).map (·.params.length) with
  | some want =>
      if want != args.length then
        let plural := if want == 1 then "argument" else "arguments"
        fail s!"`{callee}` takes {want} {plural}, got {args.length}"
  | none =>
      fail s!"no function named `{callee}`. A builtin that writes into a destination \
(`keccak`, `assert_in_k`, a `hint_*`) is a statement and returns nothing, so it \
cannot be called for a value"
  let (callee, args) ← specialize callee args
  let shapes := ((← calleeDef callee).map Func.paramShapes).getD (List.replicate args.length .scalar)
  let mut argOffs : Array (Off × Off) := #[]
  for (a, i) in args.zipIdx do
    let base ← Abi.arg shapes i
    match shapes[i]?.getD .scalar with
    | .stackBuf n =>
        checkBound a
        let some (src, len) ← stackOf a
          | fail s!"`{callee}` parameter {i} is a StackBuf({n}); pass one, got `{a.debug}`"
        if len != n then fail s!"`{callee}` parameter {i} is a StackBuf({n}), got a StackBuf({len})"
        for k in [0:n] do argOffs := argOffs.push (base + k, src + k)
    | .scalar =>
        let cell ← R.expr a
        argOffs := argOffs.push (base, cell)
  let calleeArgCells ← Abi.argCells shapes
  let ctx ← read
  if tail && callee == ctx.fnName && (← get).loopBounds.contains callee then
    let ownFp ← selfFp
    let scale ← fresh
    setK scale .frameSize
    pushHint .nextFrameAddress
    let nfp ← pure_ .mul ownFp scale
    let entry ← fresh
    let oc ← match cond with
      | some c => pure c
      | none => one
    let o ← one
    setK entry (.entry callee)
    for (off, ao) in argOffs do copyNextFrame ao o off
    copyNextFrame nfp o (← Abi.end_ calleeArgCells 0)
    copyNextFrame 1 o 1
    copyNextFrame 0 o 0
    emit (.jump oc entry nfp)
    return
  let nfp ← fresh
  let entry ← fresh
  let oc ← match cond with
    | some c => pure c
    | none => one
  setK entry (.entry callee)
  match (← get).loopBounds[callee]? with
  | some (start, end_) =>
      let count : LoopCount := match end_ with
        | some e => .constant (e - start + 1)
        | none => .bound (argOffs[1]!.2) start
      reserve (.allocLoopFrames nfp callee count ((← Abi.end_ calleeArgCells 0) + 1))
  | none => reserve (.allocFrame nfp callee)
  for (off, ao) in argOffs do deref nfp off ao .cell
  if (← get).loopBounds.contains callee then
    deref nfp (← Abi.end_ calleeArgCells 0) nfp .cell
  if tail then
    deref nfp 1 1 .cell
    deref nfp 0 0 .cell
  else
    deref nfp 1 0 .fp
    deref nfp 0 0 .pc
  emit (.jump oc entry nfp)
  for (d, i) in dsts.zipIdx do
    deref nfp (← Abi.ret calleeArgCells i) d .cell

/-- A `match` whose arms all call one of `callees` on the same runtime arguments, through one
shared frame (`lower_dispatched_call`). -/
def lowerDispatchedCall (R : Rec) (targets : List Expr) (x : Expr) (callees : List String)
    (rtArgs : List Expr) : M Unit := do
  let defs ← callees.filterMapM calleeDef
  if let some shared := defs.head? then
    for c in callees do
      if let some d ← calleeDef c then
        if d.paramShapes != shared.paramShapes then
          fail s!"`{c}` does not take the same parameter shapes as the other arms of this dispatch"
    if let some i := shared.paramShapes.findIdx? (· != .scalar) then
      fail s!"a `match` arm cannot pass a `StackBuf` parameter (parameter {i} of `{callees.head?.getD "?"}`): the \
fused dispatch writes one cell per argument. Give the arms `Const` arguments so each \
specializes into its own call instead of fusing"
  let nArgs := rtArgs.length
  for callee in callees do
    let some d ← calleeDef callee | continue
    let want := d.params.length
    if want != rtArgs.length then
      let plural := if want == 1 then "argument" else "arguments"
      fail s!"`{callee}` takes {want} {plural}, dispatched call passes {rtArgs.length}"
    if d.returnShapes.length != targets.length then
      fail s!"`{callee}` returns {d.returnShapes.length} values, dispatched call binds {targets.length}"
    if d.returnShapes.any (· != .scalar) then
      fail s!"`{callee}`: a multi-cell StackBuf return cannot cross a dispatched join"
  let (rcells, binds) ← R.retTargets targets
  let xo ← R.expr x
  let argOffs ← rtArgs.mapM R.expr
  let o ← one
  let nfp ← fresh
  reserve (.allocArm nfp xo callees)
  for (ao, i) in argOffs.zipIdx do
    deref nfp (← Abi.arg (List.replicate rtArgs.length .scalar) i) ao .cell
  deref nfp 1 0 .fp
  let joinCell ← fresh
  let joinSet := (← get).code.size
  setK joinCell (.local_ 0)
  deref nfp 0 joinCell .cell
  let first ← match (← get).tables.shared[callees]? with
    | some f => pure f
    | none => do
        modify fun s => { s with tables := { s.tables with
          slots := s.tables.slots ++ (callees.map KVal.entry).toArray } }
        let f := (← get).tables.slots.size - callees.length
        modify fun s => { s with tables := { s.tables with shared := s.tables.shared.insert callees f } }
        pure f
  tableJump xo first o nfp
  patchLocal joinSet (← get).code.size
  for (r, i) in rcells.zipIdx do
    deref nfp (← Abi.ret nArgs i) r .cell
  bindTargets binds

/-- An inlined `return` into the cells `dsts`: computed values lowered into their cells, runs and
pointers copied in after (`return_into`). -/
def returnInto (R : Rec) (exprs : List Expr) (dsts : List Off) : M Unit := do
  let mut aliased := #[]
  for (e, d) in exprs.zip dsts do
    match ← R.aliasOf e with
    | some b => aliased := aliased.push (b, d)
    | none => R.exprInto e d
  for (b, d) in aliased do
    let c ← R.bindingCell b
    if c != d then copy c d

/-- Inline an `@inline` `callee(args)` into the current frame (`try_inline`); `none` for a callee
that is not `@inline`. -/
def tryInline (R : Rec) (callee : String) (args : List Expr) (into : Option (List Off)) :
    M (Option (List Binding)) := do
  let some d := (← read).defs[callee]? | return none
  if !d.inline then return none
  let substs ← match ← constSubsts d args with
    | .ok s => pure s
    | .error e => fail s!"`@inline {callee}`: {e}"
  let body := substBody d.body substs
  let some (stmts, retLine, ret) := splitTailReturnLine body
    | fail s!"`@inline {callee}` requires one tail `return`, with no nested returns or mul_range loops"
  let calls := (← get).inlineCalls
  if calls.contains callee then
    fail s!"recursive @inline expansion is not supported: {" -> ".intercalate calls.toList} -> {callee}"
  let mut binds := #[]
  for ((p, a), i) in (d.params.zip args).zipIdx do
    if p.kind == .const then continue
    if let .stackBuf n := p.shape then
      checkBound a
      match ← stackOf a with
      | some (_, len) =>
          if len != n then fail s!"`{callee}` parameter {i} is a StackBuf({n}), got a StackBuf({len})"
      | none => fail s!"`{callee}` parameter {i} is a StackBuf({n}); pass one, got `{a.debug}`"
    let b ← match ← R.aliasOf a with
      | some b => pure b
      | none => match ← tryFieldConst a with
        | some c => pure (Binding.fconst c)
        | none => do pure (Binding.scalar (← R.expr a))
    binds := binds.push (p.name, b)
  let saved := (← get).scope.names
  modify fun s => { s with scope.names := {} }
  for (p, b) in binds do
    checkNotReserved p
    modify fun s => { s with scope.names := s.scope.names.insert p { val := b } }
  let savedLine := (← get).curLine
  modify fun s => { s with inlineCalls := s.inlineCalls.push callee }
  for s in stmts do R.stmt s
  modify fun s => { s with curLine := retLine }
  let bound ← match into with
    | none => ret.mapM fun e => do R.letBinding e (← eval e)
    | some dsts => do
        returnInto R ret dsts
        pure (dsts.map Binding.scalar)
  modify fun s => { s with inlineCalls := s.inlineCalls.pop, curLine := savedLine, scope.names := saved }
  return some bound

/-- `return`: each value into its return cells, then the jump back (`lower_return`). -/
def lowerReturn (R : Rec) (exprs : List Expr) : M Unit := do
  let ctx ← read
  if ctx.isMain then return
  let retBase ← Abi.ret ctx.argCells 0
  if exprs.length != ctx.returnShapes.length then
    fail s!"function returns {exprs.length} values here, but its ABI declares {ctx.returnShapes.length}"
  let mut ret := retBase
  for (e, shape) in exprs.zip ctx.returnShapes do
    match shape with
    | .scalar => R.exprInto e ret
    | .stackBuf size =>
        let some (base, actual) ← stackOf e | fail s!"expected a StackBuf({size}) return, got `{e.debug}`"
        if actual != size then fail s!"returned StackBuf has size {actual}, expected {size}"
        for k in [0:size] do copy (base + k) (ret + k)
    ret := ret + shape.cells
  let o ← one
  modify fun s => { s with returns := s.returns.push s.code.size }
  emit (.jump o 0 1)

/-- Lower a call, one binding per returned value (`call`). -/
def call (R : Rec) (callee : String) (args : List Expr) (nRet : Nat) : M (List Binding) := do
  if callee == "keccak" || callee == "keccak_cells" then
    fail s!"{callee} is a statement: it writes the state or the digest into its `out` run"
  checkReturns callee nRet
  if let some binds ← tryInline R callee args none then return binds
  let d := (← read).defs[callee]?
  let mut physical := #[]
  let mut binds := #[]
  for i in [0:nRet] do
    match (d.map fun d => d.returnShapes[i]!).getD .scalar with
    | .scalar =>
        let dst ← fresh
        physical := physical.push dst
        binds := binds.push (Binding.scalar dst)
    | .stackBuf size =>
        if size == 0 then fail "a returned StackBuf must not be empty"
        let base ← allocStack size
        physical := physical ++ (List.range size).toArray.map (base + ·)
        binds := binds.push (Binding.stack base size)
  lowerCall R callee args none physical.toList false
  return binds.toList

/-- Evaluate `callee(args)` into `dsts`, inlined when `@inline` (`call_into`). -/
def callInto (R : Rec) (callee : String) (args : List Expr) (dsts : List Off) : M Unit := do
  if callee == "keccak" || callee == "keccak_cells" then
    fail s!"{callee} is a statement, not a value-returning call"
  checkReturns callee dsts.length
  if (← tryInline R callee args (some dsts)).isNone then
    if let some d := (← read).defs[callee]? then
      if d.returnShapes.any (· != .scalar) then
        fail "a normal function's multi-cell StackBuf return needs a `let` binding"
    lowerCall R callee args none dsts false

end
end LeanVM.Frontend.Lower
