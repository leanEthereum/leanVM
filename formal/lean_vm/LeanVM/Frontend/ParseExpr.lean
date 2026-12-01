/-
  LeanVM.Frontend.ParseExpr

  The zkDSL parser's expressions: precedence by splitting at top-level operators, atoms, calls,
  buffers, indexing and list literals.
-/

module

public import LeanVM.Frontend.Scan
public import LeanVM.Guest.Source

/-!
# Expressions

`parseExpr` reads an expression by splitting it at its loosest top-level operators first: `+` and
`-`, then `*`, `/`, `//` and `%`, all left-associative; then `**`, split at its first occurrence
and so right-associative. There is no unary minus, field subtraction being `+`. What is left is an
atom: a parenthesised expression, `GEN`, an integer literal below `2^128`, a list literal or
comprehension, an index or slice, a call, or a name. `GEN ** k` folds to `g^k` when `k` is a
parse-time integer, and `HeapBuf(n)` and `StackBuf(n)` are allocations rather than calls. A keyword
argument `key=value` is the call `__kw_key(value)`.

`Expr.debug` prints an expression as the diagnostics quote it.
-/

namespace LeanVM.Frontend

open LeanVM.Guest.Source Str

public section

/-- An expression as the diagnostics print it, in the form of Rust's derived `Debug`. -/
def _root_.LeanVM.Guest.Source.Expr.debug : Expr → String
  | .lit n => s!"Lit({n})"
  | .gen => "Gen"
  | .gpow k => s!"GPow({k})"
  | .genPow e => s!"GenPow({e.debug})"
  | .pow a b => s!"Pow({a.debug}, {b.debug})"
  | .var x => s!"Var({Str.debug x})"
  | .add a b => s!"Add({a.debug}, {b.debug})"
  | .mul a b => s!"Mul({a.debug}, {b.debug})"
  | .sub a b => s!"Sub({a.debug}, {b.debug})"
  | .div a b => s!"Div({a.debug}, {b.debug})"
  | .mod a b => s!"Mod({a.debug}, {b.debug})"
  | .fdiv a b => s!"FieldDiv({a.debug}, {b.debug})"
  | .call f args => s!"Call({Str.debug f}, {debugList args})"
  | .heapBuf n => s!"HeapBuf({n})"
  | .heapBufDyn e => s!"HeapBufDyn({e.debug})"
  | .stackBuf n => s!"StackBuf({n})"
  | .index a i => s!"Index({a.debug}, {i.debug})"
  | .slice a lo hi => s!"Slice({a.debug}, {lo.debug}, {hi.debug})"
  | .list es => s!"ListLit({debugList es})"
  | .listComp b v lo hi => s!"ListComp({b.debug}, {Str.debug v}, {lo.debug}, {hi.debug})"
where
  /-- A list of expressions, bracketed. -/
  debugList : List Expr → String
    | [] => "[]"
    | e :: es => "[" ++ es.foldl (fun acc e => acc ++ ", " ++ e.debug) e.debug ++ "]"

/-- A decimal literal below `2^128`, an optional `+` first (Rust's `u128::from_str`). -/
def parseU128 (s : String) : Option Nat :=
  let d := if startsWith s "+" then drop s 1 else s
  if d.utf8ByteSize == 0 || !allBytes d isDigit then none
  else
    let n := d.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0
    if n < 2 ^ 128 then some n else none

mutual

/-- Parse an expression (`parse_expr`). -/
partial def parseExpr (s0 : String) : Except String Expr := do
  let s := trim s0
  let (segs, ops) := splitAdd s
  if !ops.isEmpty then
    return ← foldOps segs ops fun op l r => if op == '+' then .add l r else .sub l r
  let (segs, ops) := splitMul s
  if !ops.isEmpty then
    return ← foldOps segs ops fun op l r =>
      match op with
      | '*' => .mul l r
      | '/' => .div l r
      | 'd' => .fdiv l r
      | _ => .mod l r
  if let some (base, exp) := splitOnceTop s "**" then
    let base ← parseExpr base
    let expE ← parseExpr exp
    return match base with
      | .gen => match expE.constInt with
        | some k => .gpow k
        | none => .genPow expE
      | _ => .pow base expE
  let n := s.utf8ByteSize
  if startsWith s "(" && endsWith s ")" then
    return ← parseExpr (sub s 1 (n - 1))
  if s == "GEN" then return .gen
  if let some k := parseU128 s then return .lit k
  if startsWith s "[" && endsWith s "]" then
    let inner := trim (sub s 1 (n - 1))
    if inner.isEmpty then throw "a list literal needs at least one element"
    if let some (body, range) := splitOnceTop inner " for " then
      let bad := s!"a list comprehension is `[body for var in unroll(lo, hi)]`, got `{s}`"
      let some (var, range) := splitOnce? range " in " | throw bad
      let some args := (stripPrefix? (trim range) "unroll(").bind (stripSuffix? · ")") | throw bad
      let [lo, hi] := splitTop args ',' | throw bad
      if let .error _ := bindingName var "comprehension variable" then throw bad
      return .listComp (← parseExpr body) (trim var) (← parseExpr lo) (← parseExpr hi)
    return .list (← (splitTop inner ',').mapM parseExpr)
  if endsWith s "]" then
    let some o := find? s "[" | throw s!"unbalanced `]` in `{s}`"
    let base ← parseExpr (take s o)
    let inner := sub s (o + 1) (n - 1)
    if let some (lo, hi) := splitOnceTop inner ":" then
      return .slice base (← parseExpr lo) (← parseExpr hi)
    return .index base (← parseExpr inner)
  if let some o := find? s "(" then
    if endsWith s ")" then
      return ← parseCall (trim (take s o)) (trim (sub s (o + 1) (n - 1)))
  if 0 < n && allBytes s isWordByte then
    notReserved s
    return .var s
  if n == 0 then throw "expected an expression"
  throw s!"cannot parse expression `{s}`"

/-- Combine one tier's operands left-associatively (`fold_ops`). An empty operand is an operator
missing a side. -/
partial def foldOps (segs : Array String) (ops : Array Char)
    (node : Char → Expr → Expr → Expr) : Except String Expr := do
  if let some i := segs.findIdx? (fun seg => (trim seg).isEmpty) then
    let (op, side) := if i == 0 then (ops[0]!, "left") else (ops[i - 1]!, "right")
    let shown := match op with
      | '/' => "//"
      | 'd' => "/"
      | c => c.toString
    let hint := if op == '-' && i == 0 then ": there is no unary minus, and field subtraction is \
        `+`" else ""
    throw s!"`{shown}` has no {side} operand{hint}"
  let mut acc ← parseExpr segs[0]!
  for i in [0:ops.size] do
    acc := node ops[i]! acc (← parseExpr segs[i + 1]!)
  return acc

/-- A call `name(args)`, its arguments' text given; `HeapBuf` and `StackBuf` are allocations. -/
partial def parseCall (name argsStr : String) : Except String Expr := do
  if (find? name "__").isSome then
    throw s!"`{name}`: a function's name may not contain `__`, which is reserved for the names the \
        compiler generates"
  if name == "match" then
    throw "`match(...)` is only the whole right-hand side of an assignment, `r = match(...)`: bind \
        its results, then return or store them"
  let args ← if argsStr.isEmpty then pure [] else (splitTop argsStr ',').mapM fun a => do
    if let some (key, value) := splitOnceTop a "=" then
      let key := trim key
      if key.isEmpty || !allBytes key isWordByte then throw s!"invalid keyword argument `{key}`"
      return .call s!"__kw_{key}" [← parseExpr value]
    parseExpr a
  if name == "HeapBuf" || name == "StackBuf" then
    let size := match args with
      | [a] => a.constInt
      | _ => none
    match size with
    | some k =>
      if 2 ^ 32 ≤ k then throw s!"{name} size {k} does not fit in u32"
      return if name == "HeapBuf" then .heapBuf k else .stackBuf k
    | none =>
      if name == "StackBuf" then throw "StackBuf(n) needs a parse-time integer size"
      let [a] := args | throw "HeapBuf(size) takes one argument"
      return .heapBufDyn a
  return .call name args

end

end
end LeanVM.Frontend
