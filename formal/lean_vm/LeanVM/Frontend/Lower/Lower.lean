/-
  LeanVM.Frontend.Lower.Lower

  The lowering's walk: each function's statements and expressions to intermediate instructions
  (the second half of `crates/zkdsl_compiler/src/lower.rs` at leanVM `bf12670566`), and
  `lower_func`, which lowers one function.
-/

module

public import LeanVM.Frontend.Lower.Builtins

/-!
# The walk

`expr`, `exprInto`, `stmt` and the control flow they lower (`lowerIf`, `lowerMatch`, `lowerFor`)
are one mutual recursion, which `mem.rs`, `call.rs` and `builtins.rs` reach through the `Rec` that
`recOf` builds from it. `lowerFunc` lowers one function, again with the captures a loop helper's
body binds itself left unbound (`settleLoopCaptures`) until a pass finds none.
-/

namespace LeanVM.Frontend.Lower

open LeanVM.Frontend.Source

@[expose] public section

/-- What parameter `i` is bound to on entry (`param_binding`). -/
def paramBinding (params : List Param) (i : Nat) : M Binding := do
  let off ← Abi.arg (params.map (·.shape)) i
  match params[i]!.shape with
  | .stackBuf n => return .stack off n
  | .scalar => return .scalar off

/-- The frame cell `arr[idx]` names, bounds-checked, or `none` when `arr` is no `StackBuf`
(`frame_cell`). -/
def frameCell (arr idx : Expr) : M (Option Off) := do
  let some (base, size) ← stackOf arr | return none
  let k ← constIndex idx
  if k ≥ size then fail s!"index {k} out of bounds (StackBuf size {size})"
  return some (base + k)

/-- What `e` aliases with no instruction (`alias_of`). -/
def aliasOf (e : Expr) : M (Option Binding) := do
  match ← stackOf e with
  | some (base, size) => return some (.stack base size)
  | none => return (← gaddrOf e).map .gaddr

/-- The one cell holding a single value bound as `b` (`binding_cell`). -/
def bindingCell (b : Binding) : M Off := do
  match b with
  | .scalar o => return o
  | .gaddr ga => materialize ga
  | .fconst c => constCell c
  | .stack base 1 => return base
  | .stack .. =>
      fail "a multi-cell StackBuf return needs a `let` binding, not a match join or an expression use"

/-- The cell each multi-return target names, and the names still to bind (`ret_targets`). -/
def retTargets (targets : List Expr) : M (List Off × List (String × Off)) := do
  let mut cells := #[]
  let mut binds := #[]
  for t in targets do
    match t with
    | .index arr idx =>
        checkBound arr
        match ← frameCell arr idx with
        | some c => cells := cells.push c
        | none => fail "a `match` or tuple-call target must be a name or a StackBuf element, not a heap \
cell: bind a name and store it"
    | .var n =>
        let c ← fresh
        cells := cells.push c
        binds := binds.push (n, c)
    | other => fail s!"a `match` or tuple-call target must be a name or a StackBuf element, got `{other.debug}`"
  return (cells.toList, binds.toList)

/-- Whether every arm is an `@inline` call (`all_inline`). -/
def allInline (arms : List Expr) : M Bool := do
  let defs := (← read).defs
  return arms.all fun
    | .call f _ => (defs[f]?).any (·.inline)
    | _ => false

/-- The frame cell `e` names, if reading it emits nothing and names nothing `targets` rebinds
(`free_cell`). -/
def freeCell (e : Expr) (targets : List Expr) : M (Option Off) := do
  let names := e.freeVars []
  if names.any fun n => targets.any (·.isVarNamed n) then return none
  match e with
  | .var n =>
      match (← boundVal n) with
      | some (.scalar o) => return some o
      | _ => return none
  | .index b i =>
      let k ← tryConstIndex i
      let (.var n, some k) := (b, k) | return none
      match (← boundVal n) with
      | some (.stack base len) => return if k < len then some (base + k) else none
      | _ => return none
  | _ => return none

/-- The dispatch every `match` lowers through (`lower_match_dispatch`): `body j` lowers arm `j`. -/
def lowerMatchDispatch (xo n branch : Nat) (body : Nat → M Unit) : M Unit := do
  let next := (← get).chainNext
  let entered := (← get).chainIn
  modify fun s => { s with chainNext := none, chainIn := none }
  let before := (← get).code.size
  let sfp ← selfFp
  let o ← one
  let (join, jset) ← match entered with
    | some ci => pure (ci.join, ci.jset)
    | none => do
        let join ← fresh
        let jset := (← get).code.size
        setK join (.local_ 0)
        pure (join, jset)
  let name := (← read).fnName
  let allocTable (k : Nat) : M Nat := do
    let first := (← get).tables.slots.size
    modify fun s => { s with tables := { s.tables with
      slots := s.tables.slots ++ Array.replicate k (KVal.at_ name 0) } }
    return first
  let first ← match entered with
    | some ci => pure ci.first
    | none => do
        let first ← allocTable n
        tableJump xo first o sfp
        pure first
  if entered.isSome && (← get).code.size != before then throw "a chained match emitted code above its arms"
  let nextFirst ← match next with
    | some nx => do pure (some (← allocTable nx.n))
    | none => pure none
  let nextEntry ← match next with
    | some _ => do pure (some (← fresh))
    | none => pure none
  let armsBase := (← get).next
  let mut armsEnd := armsBase
  for j in [0:n] do
    modify fun s => { s with
      next := armsBase
      tables := { s.tables with slots := s.tables.slots.set! (first + j) (.at_ name s.code.size) } }
    body j
    modify fun s => { s with path := s.path.push (branch, j) }
    match next, nextFirst, nextEntry with
    | some nx, some nf, some entry => tableJumpVia entry nx.xo nf o sfp
    | _, _, _ => if j + 1 != n then emit (.jump o join sfp)
    modify fun s => { s with path := s.path.pop }
    armsEnd := max armsEnd (← get).next
    modify fun s => { s with heapSizes := s.heapSizes.filter fun c _ => c < armsBase }
  modify fun s => { s with next := armsEnd }
  match nextFirst with
  | some f => modify fun s => { s with chainIn := some { first := f, join, jset } }
  | none => patchLocal jset (← get).code.size

/-- The three instructions of a range check against the cell holding `g^{k-1}` (`range_check`). -/
def rangeCheckCells (x kcell : Off) : M Unit := do
  let y ← fresh
  let t1 ← fresh
  let t2 ← fresh
  deref x 0 t1 .cell
  emit (.solve y x kcell)
  deref y 0 t2 .cell

/-- The diagnostic of a folded condition whose side reads two numbers (`lower_if`). -/
def divergingConditionMsg (e : Expr) (n : Nat) (f : W) : String :=
  s!"`{e.debug}` reads as the integer {n} where a condition folds, and as the field \
element {hexAlt f.c1.toNat}:{hexAlt f.c0.toNat} where a value is wanted, so this branch would be decided \
by one reading and its body run under the other. Write `if const(...)` to \
decide it with integer arithmetic, or spell the operand so the two agree."

mutual

/-- The walk's methods, for the parts of the lowering that call it back. -/
partial def recOf (_ : Unit) : Rec :=
  { expr, exprInto, stmt, letBinding, bindingCell, aliasOf, retTargets }

/-- `e` into a cell (`expr`). -/
partial def expr (e : Expr) : M Off := do
  let R := recOf ()
  if let some v ← tryFieldConst e then return ← constCell v
  match e with
  | .lit _ | .gen | .gpow _ => throw "a literal folds above"
  | .genPow x =>
      let k ← gpowExp x
      constCell (gPow k)
  | .pow b x => powExpr b x
  | .var v =>
      match (← boundVal v) with
      | some (.stack ..) =>
          fail s!"StackBuf `{v}` used as a scalar; index it (`{v}[k]`) or pass it to keccak"
      | some (.gaddr ga) => materialize ga
      | some (.scalar o) => return o
      | _ => unbound v
  | .add a b =>
      if let some x ← addIdentity a b then return ← expr x
      let la ← expr a
      let lb ← expr b
      pure_ .xor la lb
  | .mul a b =>
      if let some x ← mulIdentity a b then return ← expr x
      if let some ga ← gaddrOf e then
        if ga.base.isSome then return ← materialize ga
      let la ← expr a
      let lb ← expr b
      pure_ .mul la lb
  | .fdiv a b =>
      let la ← expr a
      let lb ← expr b
      let q ← fresh
      emit (.solve q lb la)
      return q
  | .call "const" args =>
      if args.length != 1 then fail s!"const(...) takes one expression, got {args.length}"
      fail s!"const(...) asks for a compile-time integer, and `{args[0]!.debug}` is not one"
  | .call "addr" args =>
      let ga ← stackAddr args
      materialize ga
  | .call "hint_log2_ceil" args =>
      if args.length != 3 then
        fail s!"hint_log2_ceil takes three arguments, `(bits, nbits, floor)`, got {args.length}"
      let nbits ← constIndex args[1]!
      if nbits > 128 then fail s!"hint_log2_ceil reads at most 128 bits, got {nbits}"
      let floor ← constIndex args[2]!
      let bits ← bitsDest R args[0]! nbits "hint_log2_ceil"
      let dst ← fresh
      pushHint (.resolved (.log2Ceil bits dst nbits floor))
      return dst
  | .call f args =>
      let b := (← call R f args 1)[0]!
      bindingCell b
  | .heapBuf n =>
      let arr ← fresh
      modify fun s => { s with heapSizes := s.heapSizes.insert arr n }
      reserve (.allocBuffer arr n)
      return arr
  | .heapBufDyn x =>
      let name := (← get).letName
      let size ← expr x
      modify fun s => { s with letName := name }
      let arr ← fresh
      reserve (.allocBufferDyn arr size)
      return arr
  | .stackBuf _ => fail "StackBuf(n) must be bound to a name: `x = StackBuf(n)`"
  | .index arr idx =>
      if let some c ← frameCell arr idx then return c
      let (ptr, o2) ← heapAddr R arr idx
      if let some cell := (← get).scope.loadCells[(ptr, o2)]? then return cell
      let dst ← fresh
      deref ptr o2 dst .cell
      return dst
  | .sub .. | .div .. | .mod .. =>
      fail s!"`-`, `//`, `%` are compile-time only (field subtraction is `+`); use them in an index, a bound, or a \
`Const` argument, got `{e.debug}`"
  | .slice .. => fail "a slice is not a scalar; it is only a keccak operand"
  | .list _ => fail "a list literal must be bound to a name: `x = [a, b]`"
  | .listComp .. => fail "a list comprehension is only a keccak_cells argument"

/-- `base ** e`, `e` a compile-time exponent (`pow_expr`). -/
partial def powExpr (b x : Expr) : M Off := do
  let k ← match ← tryConstIndex x with
    | some k => pure k
    | none => match (← eval x).int with
      | some n => fail s!"`**` exponent {n} does not fit in 32 bits"
      | none => fail s!"`**` exponent must be a compile-time integer, got `{x.debug}`"
  if let some bc ← tryFieldConst b then return ← constCell (fieldPow bc k)
  if k == 0 then
    let _ ← expr b
    return ← constCell W.one
  let base ← expr b
  let hi := Nat.log2 k
  let mut acc := base
  for i in [0:hi] do
    let bit := hi - 1 - i
    acc ← pure_ .mul acc acc
    if (k >>> bit) % 2 == 1 then acc ← pure_ .mul acc base
  return acc

/-- Evaluate `e` into `dst` (`expr_into`). -/
partial def exprInto (e : Expr) (dst : Off) : M Unit := do
  let R := recOf ()
  if let some v ← tryFieldConst e then
    setConst dst v
    return
  match e with
  | .index arr idx =>
      match ← frameCell arr idx with
      | some c => copy c dst
      | none =>
          let (ptr, o2) ← heapAddr R arr idx
          deref ptr o2 dst .cell
  | .pow b x =>
      let v ← powExpr b x
      copy v dst
  | .add a b =>
      if let some x ← addIdentity a b then exprInto x dst
      else
        let la ← expr a
        let lb ← expr b
        emit (.xor la lb dst)
  | .mul a b =>
      if let some x ← mulIdentity a b then exprInto x dst
      else
        let la ← expr a
        let lb ← expr b
        emit (.mul la lb dst)
  | .call f args =>
      if (← read).defs.contains f then callInto R f args [dst]
      else
        let v ← expr e
        copy v dst
  | _ =>
      let v ← expr e
      copy v dst

/-- What `name = e` binds `name` to, `known` being `e`'s reading (`let_binding`). -/
partial def letBinding (e : Expr) (known : Known) : M Binding := do
  if let some b ← aliasOf e then return b
  if let some c := known.field then return .fconst c
  if let some k := known.int then return .fconst (W.ofNat k)
  if let .call f args := e then
    if (← read).defs.contains f then return (← call (recOf ()) f args 1)[0]!
  return .scalar (← expr e)

/-- `targets = match(log(x), …)` (`lower_match`). -/
partial def lowerMatch (targets : List Expr) (x : Expr) (arms : List Expr) : M Unit := do
  let R := recOf ()
  let defs := (← read).defs
  for arm in arms do
    if let .call f _ := arm then
      if (defs[f]?).any fun d => !d.inline && d.returnShapes.any (· matches .stackBuf _) then
        fail "a normal function's StackBuf return cannot cross a match join; bind it with `let`"
  if arms.all (fun | .call f _ => (defs[f]?).any (!·.inline) | _ => false) then
    let specialized ← arms.mapM fun
      | .call f cargs => specialize f cargs
      | _ => throw "unreachable"
    let rt0 := specialized[0]!.2
    if specialized.all (·.2 == rt0) then
      lowerDispatchedCall R targets x (specialized.map (·.1)) rt0
      return
  let chainNext := (← get).chainNext
  let chainIn := (← get).chainIn
  modify fun s => { s with chainNext := none, chainIn := none }
  let entered := chainIn.isSome
  let before := (← get).code.size
  let xo ← if entered then pure 0 else expr x
  let (rcells, binds) ← retTargets targets
  if !entered && (← allInline arms) then
    let _ ← keccakPadRun
    let _ ← constCell twoToOneClose
  if entered && (← get).code.size != before then throw "a chained match emitted code above its arms"
  modify fun s => { s with chainNext, chainIn }
  let branch ← newBranch arms.length
  lowerMatchDispatch xo arms.length branch fun j =>
    scopedArm (branch, j) do
      match rcells with
      | [rcell] => exprInto arms[j]! rcell
      | _ =>
          let .call f cargs := arms[j]!
            | fail s!"a multi-target match arm must be a function call, got `{arms[j]!.debug}`"
          callInto R f cargs rcells
  bindTargets binds

/-- A branch body with branch-local scope (`branch`). -/
partial def branch (arm : Nat × Nat) (body : List Source.Stmt) : M Unit :=
  scopedArm arm (body.forM stmt)

/-- `if` / `else` (`lower_if`). -/
partial def lowerIf (eq : Bool) (lhs rhs : Expr) (thn els : List Source.Stmt) (forceConst : Bool) : M Unit := do
  let a ← eval lhs
  let b ← eval rhs
  if let (some ai, some bi) := (a.int, b.int) then
    if !forceConst then
      for (e, known) in [(lhs, a), (rhs, b)] do
        if let some (n, f) := known.diverging then fail (divergingConditionMsg e n f)
    for st in (if (ai == bi) == eq then thn else els) do stmt st
    return
  if forceConst then
    if let (some fa, some fb) := (a.field, b.field) then
      for st in (if (fa == fb) == eq then thn else els) do stmt st
      return
    fail "`if const(...)` asks for a compile-time decision, but this condition is not one: both sides must be \
compile-time constants"
  let x ← if (← tryLit rhs) == some 0 then expr lhs
    else if (← tryLit lhs) == some 0 then expr rhs
    else do
      let la ← expr lhs
      let lb ← expr rhs
      pure_ .xor la lb
  let sfp ← selfFp
  let o ← one
  let (aBlock, bBlock) := if eq then (thn, els) else (els, thn)
  let bdest ← fresh
  let bset := (← get).code.size
  setK bdest (.local_ 0)
  emit (.jump x bdest sfp)
  let br ← newBranch 2
  branch (br, 0) aBlock
  if bBlock.isEmpty then patchLocal bset (← get).code.size
  else
    modify fun s => { s with path := s.path.push (br, 0) }
    let edest ← fresh
    let eset := (← get).code.size
    setK edest (.local_ 0)
    emit (.jump o edest sfp)
    modify fun s => { s with path := s.path.pop }
    patchLocal bset (← get).code.size
    branch (br, 1) bBlock
    patchLocal eset (← get).code.size

/-- `assert a != b` (`lower_assert_ne`). -/
partial def lowerAssertNe (a b : Expr) : M Unit := do
  if let (.lit x, .lit y) := (a, b) then
    if x == y then fail s!"assert a != b: sides are the compile-time-equal literal {x}"
    return
  let la ← expr a
  let lb ← expr b
  let x ← pure_ .xor la lb
  let inv ← fresh
  pushHint (.resolved (.inverse x inv))
  let p ← fresh
  emit (.mul x inv p)
  setConst p W.one

/-- `assert log x < log GEN ** k` (`lower_assert_lt`). -/
partial def lowerAssertLt (e : Expr) (bound : LtBound) : M Unit := do
  let kcell ← match bound with
    | .const k => do
        if k < 1 then fail "range-check bound GEN ** 0 names the empty set"
        if k > 2 ^ 30 then fail s!"range-check bound GEN ** {k} exceeds 2^30 (the largest memory size)"
        constCell (gPow (k - 1))
    | .runtime b => do
        if (← tryFieldConst b).isSome then
          fail "a compile-time range-check bound must be written as `log GEN ** k` or an \
integer, so that its cap applies"
        if let some ga ← gaddrOf b then
          if ga.base.isSome && ga.exp ≥ 1 && ga.run.isNone then
            let kcell ← materialize { ga with exp := ga.exp - 1 }
            let x ← expr e
            rangeCheckCells x kcell
            return
        let bcell ← expr b
        let inv ← constCell gInv
        pure_ .mul bcell inv
  let x ← expr e
  rangeCheckCells x kcell

/-- Before a loop helper's self-call, every capture bound back to the parameter it arrived in
(`settle_loop_captures`). -/
partial def settleLoopCaptures (args : List Expr) : M Unit := do
  let params := (← read).params
  for ((p, arg), i) in (params.zip args).zipIdx do
    if !arg.isVarNamed p.name then continue
    let arrived ← paramBinding params i
    let kept := match arrived, (← boundVal p.name) with
      | .scalar a, some (.scalar b) => a == b
      | .stack a n, some (.stack b m) => a == b && n == m
      | _, _ => false
    if !kept then
      modify fun s => { s with
        rebound := s.rebound.push p.name
        scope.names := s.scope.names.insert p.name { val := arrived } }

/-- `for i in mul_range(GEN**lo, GEN**hi)` as a tail-recursive helper (`lower_for`). -/
partial def lowerFor (var : String) (lo : Nat) (hi : ForBound) (body : List Source.Stmt) : M Unit := do
  let R := recOf ()
  let ctx ← read
  let id := (← get).loopCtr
  modify fun s => { s with loopCtr := s.loopCtr + 1 }
  let loopName := s!"__loop{id}_{ctx.fnName}"
  let shadowed := Stmt.bindsList false body
  if !Stmt.hasRetList body && !shadowed.contains var then
    let hiC := match hi with
      | .const h => some h
      | .runtime _ => none
    modify fun s => { s with loopBounds := s.loopBounds.insert loopName (lo, hiC) }
  let boundStr := match hi with
    | .const h => s!"g^{lo}..g^{h}"
    | .runtime e => s!"g^{lo}..{e.debug}"
  modify fun s => { s with dbgLoops := s.dbgLoops.push s!"DBG_LOOPS {loopName} in {ctx.fnName} for {var} in {boundStr}" }
  let boundVar := s!"{loopName}__bound"
  let (exit, entryBound) : Expr × Expr := match hi with
    | .const h => (.gpow h, .gpow h)
    | .runtime e => (.var boundVar, e)
  let (referenced, bound) := Stmt.freeVarsList false body ([], [var])
  let (liveRefs, liveBound) := Stmt.freeVarsList true body ([], [var])
  let readsOuter (r : String) : Bool := liveRefs.contains r && !liveBound.contains r
  let own := Stmt.bindsList true body
  let mut captures : Array (String × Shape) := #[]
  let mut seen : Std.HashSet String := {}
  for r in referenced do
    if bound.contains r && !readsOuter r then continue
    let val := (← boundVal r)
    if let some (.stack _ len) := val then
      if !shadowed.contains r || (readsOuter r && !own.contains r) then
        if !seen.contains r then
          seen := seen.insert r
          captures := captures.push (r, .stackBuf len)
        continue
    let capturable := match val with
      | some (.scalar _) | some (.gaddr _) | some (.fconst _) => true
      | _ => false
    if capturable && !seen.contains r then
      seen := seen.insert r
      captures := captures.push (r, .scalar)
  let runtime := hi matches .runtime _
  let params : List (String × Shape) :=
    [(var, .scalar)] ++ (if runtime then [(boundVar, .scalar)] else []) ++ captures.toList
  let capArgs (first bnd : Expr) : List Expr :=
    [first] ++ (if runtime then [bnd] else []) ++ captures.toList.map fun (c, _) => .var c
  let nextVar := s!"{loopName}__next"
  let line := (← get).curLine
  let loopBody := body ++ [
    .mk line (.let_ nextVar (.mul (.var var) .gen)),
    .mk line (.callIfNe (.var nextVar) exit loopName (capArgs (.var nextVar) (.var boundVar))),
    .mk line (.ret [])]
  let f : Func := {
    name := loopName
    params := params.map fun (n, s) => { name := n, kind := .runtime s }
    returnShapes := []
    body := loopBody
    inline := false }
  modify fun s => { s with queue := s.queue.push f }
  match hi with
  | .const h =>
      if lo != h then
        let _ ← call R loopName (capArgs (.gpow lo) (.gpow h)) 0
  | .runtime _ =>
      let entryBound ← if callsOrAllocates entryBound then do
          let name := s!"{loopName}__entry"
          stmt (.mk (← get).curLine (.let_ name entryBound))
          pure (Expr.var name)
        else pure entryBound
      stmt (.mk (← get).curLine (.callIfNe (.gpow lo) entryBound loopName (capArgs (.gpow lo) entryBound)))

/-- One statement (`stmt`). -/
partial def stmt (s : Source.Stmt) : M Unit := do
  let R := recOf ()
  let st ← get
  if st.path.isEmpty && st.chainIn.isNone then
    modify fun s => { s with stmtStart := (s.code.size, s.pending.size) }
  let tail := (← get).tailCall
  modify fun st => { st with
    tailCall := false
    curLine := s.line
    letName := match s.kind with
      | .let_ name _ => some name
      | _ => none }
  match s.kind with
  | .let_ name e =>
      match e with
      | .stackBuf n =>
          let base ← allocStack n
          rebind name (.stack base n)
      | .list es =>
          let base ← allocStack es.length
          for (el, k) in es.zipIdx do exprInto el (base + k)
          rebind name (.stack base es.length)
      | .call "addr" cargs =>
          let ga ← stackAddr cargs
          rebind name (.gaddr ga)
      | _ =>
          let known ← eval e
          let b ← letBinding e known
          rebind name b
          if let some k := known.int then
            modify fun s => { s with scope.names := s.scope.names.modify name fun bd => { bd with int := some k } }
  | .letTuple names f args =>
      let bs ← call R f args names.length
      for (n, b) in names.zip bs do rebind n b
  | .assertEq a b =>
      let la ← expr a
      let lb ← expr b
      copy la lb
  | .assertNe a b => lowerAssertNe a b
  | .assertLt e bound => lowerAssertLt e bound
  | .hintWitness dest name => lowerHintWitness R dest name
  | .letHintWitness name stream =>
      let dst ← fresh
      pushHint (.resolved (.witnessStack stream dst 1))
      rebind name (.scalar dst)
  | .print label value =>
      let cell ← expr value
      pushHint (.resolved (.print label cell))
      anchor
  | .ite eq lhs rhs thn els fc => lowerIf eq lhs rhs thn els fc
  | .match_ targets x arms => lowerMatch targets x arms
  | .call f args =>
      if !(← lowerBuiltin R f args) then
        let nRet := (((← read).defs[f]?).map (·.returnShapes.length)).getD 0
        let _ ← call R f args nRet
  | .store arr idx val =>
      match ← frameCell arr idx with
      | some c => exprInto val c
      | none =>
          let v ← expr val
          let (ptr, o2) ← heapAddr R arr idx
          deref ptr o2 v .cell
  | .ret es => lowerReturn R es
  | .callIfNe lhs rhs callee args =>
      if callee == (← read).fnName then settleLoopCaptures args
      let la ← expr lhs
      let lb ← expr rhs
      let x ← pure_ .xor la lb
      lowerCall R callee args (some x) [] tail
  | .for_ var lo hi body => lowerFor var lo hi body
  | .unroll var lo hi body =>
      let bound (e : Expr) : M Nat := do
        let some k ← tryConstIndex e | fail s!"unroll bounds must be compile-time integers, got `{e.debug}`"
        pure k
      let lo ← bound lo
      let hi ← bound hi
      if lo > hi then fail s!"unroll(a, b) needs a <= b, got ({lo}, {hi})"
      let stmts := ((List.range (hi - lo)).flatMap fun j => Stmt.substList var (.lit (lo + j)) body).toArray
      for i in [0:stmts.size] do
        let s := stmts[i]!
        if let .match_ targets _ arms := s.kind then
          if let some next := stmts[i + 1]? then
            if let .match_ _ nx narms := next.kind then
              if (← allInline arms) && (← allInline narms) then
                if let some xo ← freeCell nx targets then
                  modify fun st => { st with chainNext := some { xo, n := narms.length } }
        stmt s

end

/-- What one function's lowering leaves the program: the queue, the loops, the tables. -/
structure Global where
  queue : Array Func
  loopBounds : Std.HashMap String (Nat × Option Nat)
  tables : JumpTables

/-- The program's definitions and constant arrays, which every function's lowering reads. -/
structure Defs where
  defs : Std.HashMap String Func
  constArrays : Std.HashMap String (Array W)

/-- The statements of `f`'s body, `main`'s end or the implicit `return`, the next-frame copies
placed, the reservations hoisted (`lower_func`'s pass); the hoisting's error, if any. -/
def lowerBody (f : Func) : M (Option String) := do
  let ctx ← read
  if ctx.isMain then
    for (s, i) in f.body.zipIdx do
      let trailing := i + 1 == f.body.length && s.kind matches .ret _
      if !(trailing || !Stmt.hasReturn s) then
        throw s!"line {s.line}: `return` in `main` is allowed only as its last statement"
      if let .ret es := s.kind then
        if !es.isEmpty then
          throw s!"line {s.line}: `return` in `main` takes no value: `main` has no caller, so the value would never \
be computed. Bind it first, or call it as a statement"
  let body := f.body.toArray
  for i in [0:body.size] do
    let s := body[i]!
    let isCallIf : StmtKind → Bool := fun
      | .callIfNe .. => true
      | _ => false
    let isBareRet : Option Source.Stmt → Bool := fun
      | some (.mk _ (.ret [])) => true
      | _ => false
    let tail := !ctx.isMain && f.returnShapes.isEmpty && isCallIf s.kind && isBareRet body[i + 1]?
    modify fun st => { st with tailCall := tail }
    stmt s
  if ctx.isMain then halt
  else if !(f.body.getLast?.any (·.kind matches .ret _)) then
    let last := (f.body.getLast?.map (·.line)).getD 0
    stmt (.mk last (.ret []))
  let st ← get
  let mut code := st.code
  for i in st.nextFrameCopies do
    if let .copy src o dst := code[i]!.op then
      if st.next + dst ≥ u32Bound then throw "frame offset overflow"
      code := code.modify i fun ins => { ins with op := .copy src o (st.next + dst) }
  modify fun s => { s with code }
  let hoisted ← hoistHeapBufs
  if hoisted.isNone then hoistPastFirstBranch
  return hoisted

/-- Lower one function to its instructions and frame size (`lower_func`), with the `DBG_LOOPS`
lines of the pass kept. -/
partial def lowerFunc (f : Func) (D : Defs) (G : Global) : Except String (Lowered × Array String × Global) := do
  let rec pass (own : Array String) (G : Global) : Except String (Lowered × Array String × Global) := do
    let queued := G.queue.size
    let slots := G.tables.slots.size
    for p in f.params do
      if D.constArrays.contains p.name then
        throw s!"`{f.name}`: parameter `{p.name}` collides with a top-level constant array, whose name is \
reserved (zkDSL.md §Global constants)"
    let ctx0 : Ctx := {
      argCells := 0
      returnShapes := f.returnShapes
      isMain := f.name == "main"
      fnName := f.name
      params := f.params
      defs := D.defs
      constArrays := D.constArrays }
    let st0 : St := {
      scope := {}
      next := 0
      loopBounds := G.loopBounds
      queue := G.queue
      tables := G.tables }
    let setup : M (Nat × Nat × Bool) := do
      let mut names : Std.HashMap String Bound := {}
      for (p, i) in f.params.zipIdx do
        if !own.contains p.name then names := names.insert p.name { val := ← paramBinding f.params i }
      let nRetCells ← Abi.fit (Abi.width f.returnShapes)
      let argCells ← Abi.argCells f.paramShapes
      let abiEnd ← Abi.end_ argCells nRetCells
      let loopFrame := (← get).loopBounds.contains f.name
      modify fun s => { s with
        scope := { names, selfFpOff := if loopFrame then some abiEnd else none }
        next := abiEnd + (if loopFrame then 1 else 0) }
      return (argCells, abiEnd, loopFrame)
    let ((argCells, abiEnd, loopFrame), st1) ← (setup.run ctx0).run st0
    let ctx : Ctx := { ctx0 with argCells }
    let (hoisted, st) ← ((lowerBody f).run ctx).run st1
    let G' : Global := { queue := st.queue, loopBounds := st.loopBounds, tables := st.tables }
    let own' := st.rebound.foldl (fun o n => if o.contains n then o else o.push n) own
    if own'.size == own.size then
      if let some e := hoisted then throw e
      let retsLo ← ((Abi.ret argCells 0).run ctx).run' st
      let l : Lowered := {
        name := f.name
        code := st.code
        frameSize := st.next
        keep := abiEnd + (if loopFrame then 1 else 0)
        retsLo := retsLo
        retsHi := abiEnd
        fixed := st.addrTaken }
      return (l, st.dbgLoops, G')
    -- The pass is abandoned: the helpers and specializations it queued, their reserved frames and its
    -- jump tables go with it.
    let left := G'.queue.extract queued G'.queue.size
    let loopBounds := left.foldl (fun m l => m.erase l.name) G'.loopBounds
    let tables : JumpTables := {
      slots := G'.tables.slots.extract 0 slots
      shared := G'.tables.shared.filter fun _ first => first < slots }
    pass own' { queue := G'.queue.extract 0 queued, loopBounds, tables }
  pass #[] G

end
end LeanVM.Frontend.Lower
