/-
  LeanVM.Frontend.Parse

  The zkDSL parser: source text to the AST of `LeanVM.Frontend.Source`. Lines, the top level's
  global constants, functions, blocks by indentation, statements, `match`, and the inference of
  each function's return shapes.
-/

module

public import LeanVM.Frontend.Consts

/-!
# The zkDSL parser

`parse file text replacements` reads a zkDSL program (`zkDSL.md`), the Python-shaped language of
`guests/lean_ethereum.py`:

* The host's **placeholders** (`replacements`) are substituted into the text first
  (`applyReplacements`); a value holding a newline, `#` or `"` is rejected, since it would
  reshape a line.
* The text is read **line by line**. A comment runs from the first `#` outside a string literal;
  a line Python would read differently is rejected (a control character, a tab in the
  indentation, string syntax other than `"…"`, a non-ASCII character outside a string). The
  `snark_lib` import is skipped, and any other import rejected.
* The lines before the first `def` or decorator are **global constants**. A scalar one is
  evaluated (an integer, else a field element) and substituted as a decimal literal into every
  later line; a constant array `NAME = [a, b, …]` is kept in `Program.constArrays`.
* Each **function** is a header and a block. A block is the lines indented strictly more than
  its header, all at the indentation of its first line. A statement is one line; `if`, `for` and
  `elif`/`else` open blocks. `x OP= e` is read as `x = x OP (e)`, and
  `targets = match(log(x), range(a, b), lambda i: e, …)` is expanded into one arm per integer.
* Last, each function's **return shapes** are inferred: a returned `StackBuf` is a run of cells.

A diagnostic names the line it is about: the innermost statement or header that was being read
when it was raised.
-/

namespace LeanVM.Frontend

open Source Str

public section

/-- A parse error: the file, the 1-based line (`0` for the file as a whole, as a placeholder's
error), and the message. -/
structure Error where
  file : String
  line : Nat
  msg : String
  deriving Repr, BEq, Inhabited

instance : ToString Error where
  toString e := if e.line == 0 then s!"{e.file}: {e.msg}" else s!"{e.file}:{e.line}: {e.msg}"

end

/-- A diagnostic, at a line once `locate` stamps one: the innermost frame's wins. -/
structure Err where
  line : Option Nat := none
  msg : String

instance : MonadLift (Except String) (Except Err) where
  monadLift x := x.mapError fun msg => { msg }

/-- `e`, at `line` unless it is at one already. -/
def locate (line : Nat) (e : Err) : Err :=
  if e.line.isSome then e else { e with line := some line }

/-- `x`'s error, at `line`. -/
def atLine {α : Type} (line : Nat) (x : Except String α) : Except Err α :=
  x.mapError fun msg => { line := some line, msg }

/-- One significant source line: its 1-based number in the file, its indentation and its text,
comment and surrounding whitespace removed. -/
structure Line where
  src : Nat
  indent : Nat
  text : String
  deriving Inhabited

/-- The names a call resolves to a builtin before a function, so no `def` and no global constant
may take one. -/
def builtins : List String :=
  ["GEN", "log", "print", "range", "unroll", "mul_range", "addr", "assert_in_k", "assert_gpow",
    "keccak", "keccak_cells", "const", "hint_decompose_bits", "hint_decompose_bits_exponent",
    "hint_decompose_digits_exponent", "hint_windows_exponent", "hint_f128_limbs", "hint_log2_ceil",
    "hint_witness", "len", "match", "HeapBuf", "StackBuf"]

/-! ## Lines -/

/-- The lines of `src`: split at `\n`, a `\r` before it dropped (Rust's `str::lines`). -/
def sourceLines (src : String) : Array String := Id.run do
  let mut out := #[]
  let mut start := 0
  for i in [0:src.utf8ByteSize] do
    if byteAt src i == '\n'.toUInt8 then
      let e := if start < i && byteAt src (i - 1) == '\r'.toUInt8 then i - 1 else i
      out := out.push (sub src start e)
      start := i + 1
  if start < src.utf8ByteSize then out := out.push (drop src start)
  return out

/-- The first ASCII control character of `s` other than a tab. -/
def firstControl (s : String) : Option Char := Id.run do
  for i in [0:s.utf8ByteSize] do
    let c := byteAt s i
    if (c < 32 && c != 9) || c == 127 then return some (Char.ofUInt8 c)
  return none

/-- The significant lines of a program: blank lines, comments and the `snark_lib` import
skipped, every line checked for what Python would read otherwise. -/
def significantLines (src : String) : Except Err (Array Line) := do
  let mut out := #[]
  for (raw, k) in (sourceLines src).toList.zipIdx do
    let err (msg : String) : Err := { line := some (k + 1), msg }
    if let some c := firstControl raw then
      throw (err s!"control character {debugChar c}, which Python reads otherwise: a lone carriage \
          return ends a line, a form feed restarts the indentation")
    let noComment := stripComment raw
    if let some what := pythonStringMismatch noComment then
      throw (err s!"{what}: write a string literal as `\"…\"`, with no backslash, quote or \
          prefix")
    if let some c := nonAsciiCode noComment then
      throw (err s!"non-ASCII `{c}` outside a comment or string literal: Python reads a name \
          NFKC-normalized")
    let t := trim noComment
    if t.isEmpty then continue
    let indent := noComment.utf8ByteSize - (trimStart noComment).utf8ByteSize
    if (find? (take noComment indent) "\t").isSome then
      throw (err "a tab in the indentation: indent with spaces")
    if let kw :: rest := words t then
      if kw == "import" || kw == "from" then
        if rest.head? != some "snark_lib" then
          throw (err s!"file imports are not supported (only the `snark_lib` stub): `{t}`")
        let documented := if kw == "import" then rest.tail.isEmpty else rest.tail == ["import", "*"]
        if indent != 0 || !documented then
          throw (err s!"the `snark_lib` import must be `import snark_lib` or `from snark_lib \
              import *`, unindented and alone on its line: `{t}`")
        continue
    out := out.push { src := k + 1, indent, text := t }
  return out

/-! ## Global constants -/

/-- The top level's global constants: the scalar ones' decimal literals by name, their values in
declaration order, the constant arrays, and the index of the first function line. -/
structure Globals where
  consts : Std.HashMap String String := {}
  order : Array (String × Nat) := #[]
  arrays : Array (String × List (Nat × Nat)) := #[]
  start : Nat := 0

/-- Read the global constants off the leading lines, up to the first `def` or decorator. -/
def globals (lines : Array Line) : Except Err Globals := do
  let mut g : Globals := {}
  for l in lines do
    let line := l.text
    if l.indent == 0 && (startsWith line "def " || startsWith line "@") then break
    let err (msg : String) : Err := { line := some l.src, msg }
    if l.indent != 0 then throw (err s!"unexpected indentation at top level: `{line}`")
    let some (lhs, rhs) := splitAssign line
      | throw (err s!"top level: expected `def`, a global constant `NAME = value`, or the \
          `snark_lib` import, got `{line}`")
    let name := trim lhs
    if !isIdent name then throw (err s!"global constant name must be a plain identifier: `{name}`")
    atLine l.src (notReserved name)
    if g.consts.contains name || g.arrays.any (·.1 == name) then
      throw (err s!"global constant `{name}` is declared twice")
    if builtins.contains name then
      throw (err s!"`{name}` is a builtin, so a global constant of that name would be substituted \
          into its own call sites. Rename it")
    let rhs := trim (applyReplacements (trim rhs) g.consts)
    if let some inner := (stripPrefix? rhs "[").bind (stripSuffix? · "]") then
      let mut elems := #[]
      for part in splitTop inner ',' do
        let p := trim part
        if p.isEmpty then continue
        let arrayErr (e : String) : Err := err s!"global constant array `{name}`: {e}"
        if let .ok n := evalConstInt p then
          elems := elems.push (LeanVM.Core.limbsOf (LeanVM.Core.litField n))
        else if (parseExpr p).toOption.any Expr.isIntArith then
          throw (arrayErr s!"`{p}` overflows a u128, goes negative or divides by zero")
        else
          match parseConst p with
          | .ok v => elems := elems.push (LeanVM.Core.limbsOf v)
          | .error e => throw (arrayErr e)
      g := { g with arrays := g.arrays.push (name, elems.toList) }
    else
      let v ← match evalConstInt rhs with
        | .ok v => pure v
        | .error _ =>
          if (parseExpr rhs).toOption.any Expr.isIntArith then
            throw (err s!"global constant `{name}`: `{rhs}` overflows a u128, goes negative or \
                divides by zero")
          match parseConst rhs with
          | .ok v => pure (f128Value v)
          | .error e => throw (err s!"global constant `{name}`: {e}")
      g := { g with consts := g.consts.insert name (toString v), order := g.order.push (name, v) }
    g := { g with start := g.start + 1 }
  return g

/-! ## Statements -/

mutual
/-- Whether a block rebinds `name` inside an `if` arm or an `unroll` body, where a substitution
for it cannot know whether the binding outlives the block (`rebinds_in_block`). -/
def rebindsInBlock (name : String) : List Stmt → Bool
  | [] => false
  | s :: ss => rebindsIn name s || rebindsInBlock name ss

/-- `rebinds_in_block` on one statement. -/
def rebindsIn (name : String) : Stmt → Bool
  | .mk _ (.ite _ _ _ thn els _) =>
      Stmt.bindsThroughList name thn || rebindsInBlock name thn ||
        Stmt.bindsThroughList name els || rebindsInBlock name els
  | .mk _ (.unroll _ _ _ body) => Stmt.bindsThroughList name body || rebindsInBlock name body
  | .mk _ (.for_ v _ _ body) => v != name && rebindsInBlock name body
  | _ => false
end

/-- A `hint_witness` stream name: a string literal, not empty and with no whitespace, since the
hints' text form separates its fields with spaces (`stream_name`). -/
def streamName (s : String) : Except String String := do
  let some name := stringLit s | throw "hint_witness's stream name is a string literal: \"name\""
  if name.isEmpty || hasWs name then
    throw s!"hint_witness's stream name {s} must be non-empty, with no whitespace"
  return name

/-- The operand of a leading `log` (`log x`, `log(x)`), if `s` has one (`strip_log`). A
parenthesised operand must end the side: `log(x) * 2` is rejected. -/
def stripLog (s : String) : Except String (Option String) := do
  let some r := stripPrefix? (trim s) "log" | return none
  if !(startsWith r " " || startsWith r "(") then return none
  let r := trimStart r
  if startsWith r "(" && !wholeCall r then
    throw s!"`{trim s}`: put the whole operand inside `log(…)`"
  return some r

/-- `targets = match(log(x), range(a, b), lambda i: e, …)`, expanded into one arm per integer
of the ranges, which must run contiguously from `0` (`parse_match`). -/
def parseMatch (lhs rhs : String) : Except String StmtKind := do
  let targets ← (splitTop lhs ',').mapM fun t => do
    match ← parseExpr t with
    | e@(.var _) | e@(.index ..) => pure e
    | other => throw s!"a `match` target must be a name or a StackBuf element, got `{other.debug}`"
  let some chunks := callArgs rhs "match" | throw "malformed `match(…)`"
  let first :: pairs := chunks | throw "match needs arguments"
  let some x ← stripLog first | throw "`match` matches logs: `match(log(x), …)`"
  let x ← parseExpr x
  if pairs.isEmpty || pairs.length % 2 != 0 then
    throw "match needs `range(a, b), lambda i: …` pairs after the scrutinee"
  let pairs := pairs.toArray
  let mut arms : Array Expr := #[]
  for k in [0:pairs.size / 2] do
    let (lo, hi) ← match ← parseExpr pairs[2 * k]! with
      | .call "range" [.lit a, .lit b] =>
        if a < b then pure (a, b) else throw "match needs `range(a, b)` with integer literals, a < \
            b"
      | .call "range" _ => throw "match needs `range(a, b)` with integer literals, a < b"
      | other => throw s!"expected `range(a, b)`, got `{other.debug}`"
    if lo != arms.size then
      throw s!"match ranges must be contiguous from 0: expected a range starting at {arms.size}, \
          got {lo}"
    let some lam := stripPrefix? (trim pairs[2 * k + 1]!) "lambda "
      | throw "expected `lambda i: …` after each range"
    let some (param, body) := splitOnceTop lam ":" | throw "`lambda` needs `:`"
    let param ← bindingName param "lambda parameter"
    let body ← parseExpr body
    for j in [lo:hi] do
      arms := arms.push (body.subst param (.lit j))
  return .match_ targets x arms.toList

/-- The parser over the function lines: the lines, and the cursor. -/
abbrev P := ReaderT (Array Line) (StateT Nat (Except Err))

/-- Fail with an unlocated message: the enclosing statement or header names the line. -/
def fail {α : Type} (msg : String) : P α := throw { msg }

/-- `x`, its error at `line` unless it is at one already. -/
def withLine {α : Type} (line : Nat) (x : P α) : P α :=
  tryCatch x fun e => throw (locate line e)

/-- The line under the cursor, if any. -/
def cur? : P (Option Line) := do
  return (← read)[← get]?

/-- The cursor's source line, or the last line's at the end (`here`). -/
def here : P Nat := do
  let ls ← read
  return match ls[← get]? with
    | some l => l.src
    | none => (ls.back?.map (·.src)).getD 0

/-- Fail at the cursor's line. -/
def failHere {α : Type} (msg : String) : P α := do
  throw (locate (← here) { msg })

/-- Move the cursor to the next line. -/
def advance : P Unit := modify (· + 1)

/-- A `StackBuf(n)` parameter annotation's kind. -/
def stackBufParam (fname ann : String) : Except String ParamKind := do
  let some size := (stripPrefix? ann "StackBuf(").bind (stripSuffix? · ")")
    | throw s!"unsupported parameter annotation `{ann}` (`Const`, or `StackBuf(n)` to pass a run \
        of cells)"
  let k ← (evalConstInt size).mapError fun e => s!"`def {fname}`: StackBuf parameter size: {e}"
  if 2 ^ 32 ≤ k then throw s!"`def {fname}`: StackBuf({k}) is too large"
  if k == 0 then throw s!"`def {fname}`: a StackBuf parameter needs at least one cell"
  return .runtime (.stackBuf k)

mutual

/-- A block: the statements indented strictly more than `parent`, all at its first line's
indentation. -/
partial def block (parent : Nat) : P (List Stmt) := do
  let blockIndent ← match ← cur? with
    | some l => if l.indent > parent then pure l.indent else failHere "expected an indented block"
    | none => failHere "expected an indented block"
  let mut stmts := #[]
  repeat
    let some l ← cur? | break
    if l.indent != blockIndent then
      if l.indent > parent && l.indent > blockIndent then
        failHere "inconsistent indentation"
      break
    stmts := stmts.push (← stmt blockIndent)
  return stmts.toList

/-- One statement, at the line it starts on. -/
partial def stmt (indent : Nat) : P Stmt := do
  let line := ((← cur?).map (·.src)).getD 0
  return .mk line (← withLine line (stmtKind indent))

/-- What the statement under the cursor does. -/
partial def stmtKind (indent : Nat) : P StmtKind := do
  let line := ((← cur?).map (·.text)).getD ""
  if let some rest := stripPrefix? line "for " then
    let some rest := stripSuffix? rest ":" | fail "`for` needs `:`"
    let some (var, iter) := splitOnce? rest " in " | fail "`for` needs `in`"
    if let some parts := callArgs iter "unroll" then
      let [lo, hi] := parts | fail "unroll needs `a, b` (compile-time integers)"
      let lo ← parseExpr lo
      let hi ← parseExpr hi
      let var ← bindingName var "loop counter"
      advance
      let body ← block indent
      if rebindsInBlock var body then
        fail s!"the `unroll` counter `{var}` is substituted as a literal into each copy of the \
            body, so it cannot be rebound inside an `if` or an `unroll`; bind a new name"
      return .unroll var lo hi body
    let some parts := callArgs iter "mul_range"
      | fail "`for` needs `mul_range(start, stop)` or `unroll(a, b)`"
    let [start, stop] := parts | fail "mul_range needs `start, stop`"
    let lo ← parseGpowBound start
    let hi ← match parseGpowBound stop with
      | .ok hi =>
        if lo > hi then fail s!"mul_range: start GEN**{lo} must not exceed stop GEN**{hi}"
        else pure (ForBound.const hi)
      | .error _ => do
        let stop ← parseExpr stop
        if let .lit n := stop then
          fail s!"mul_range stop bound `{n}` is not a power of GEN, so the multiplicative walk \
              never reaches it: write `GEN ** k`"
        pure (.runtime stop)
    advance
    let body ← block indent
    return .for_ (← bindingName var "loop counter") lo hi body
  if let some rest := stripPrefix? line "if " then
    return ← ifStmt rest indent
  advance
  if line == "return" then return .ret []
  if let some rest := stripPrefix? line "return " then
    return .ret (← ((splitTop rest ',').mapM parseExpr : Except String _))
  if let some parts := callArgs line "print" then
    let (label, value) ← match parts with
      | [l, v] =>
        if startsWith (trim l) "\"" then
          match stringLit l with
          | some l => pure (l, trim v)
          | none => fail "print's label is a string literal: print(\"label\", expr)"
        else fail "print takes `print(expr)` or `print(\"label\", expr)`"
      | [v] => pure (trim v, trim v)
      | _ => fail "print takes `print(expr)` or `print(\"label\", expr)`"
    return .print label (← parseExpr value)
  if let some parts := callArgs line "hint_witness" then
    if wholeCall line then
      let [dest, name] := parts | fail "hint_witness(dest, \"name\") takes two arguments"
      return .hintWitness (← parseExpr dest) (← streamName name)
  if let some rest := stripPrefix? line "assert " then
    if let some (a, b) := splitOnceTop rest "==" then
      return .assertEq (← parseExpr a) (← parseExpr b)
    if let some (a, b) := splitOnceTop rest "!=" then
      return .assertNe (← parseExpr a) (← parseExpr b)
    if let some (a, b) := splitOnceTop rest "<" then
      let some x ← stripLog a
        | fail "a `<` assert compares logs: `assert log X < log Y` or `assert log X < k`"
      let bound ← match ← stripLog b with
        | some y => do
          let y ← parseExpr y
          match gpowBound y with
          | .ok k => pure (LtBound.const k)
          | .error e => if y.constInt.isSome then fail e else pure (.runtime y)
        | none => do
          match (← parseExpr b).constInt with
          | some k =>
            if 2 ^ 64 ≤ k then fail s!"log bound {k} does not fit in u64" else pure (.const k)
          | none => fail s!"a log bound must be `log _` or a parse-time integer, got `{b}`"
      return .assertLt (← parseExpr x) bound
    fail "`assert` needs `==`, `!=`, or `log _ < _`"
  let line ← match ← splitAug line with
    | some (lhs, op, rhs) => pure s!"{lhs} = {lhs} {op} ({rhs})"
    | none => pure line
  if let some (lhs, rhs) := splitAssign line then
    if startsWith (trimStart rhs) "match(" then
      return ← parseMatch lhs rhs
    if let some parts := callArgs (trim rhs) "hint_witness" then
      if wholeCall (trim rhs) then
        let [stream] := parts
          | fail "`x = hint_witness(\"stream\")` takes one argument; to fill a run, write \
              `hint_witness(dest, \"stream\")` as a statement"
        return .letHintWitness (← bindingName lhs "binding name") (← streamName stream)
    let rhsE ← parseExpr rhs
    if endsWith (trimEnd lhs) "]" then
      let lhs := trim lhs
      let some o := find? lhs "[" | fail "malformed store target"
      let idx ← parseExpr (sub lhs (o + 1) (lhs.utf8ByteSize - 1))
      return .store (← parseExpr (take lhs o)) idx rhsE
    match splitTop lhs ',' with
    | [t] => return .let_ (← bindingName t "binding name") rhsE
    | targets =>
      if let .call f args := rhsE then
        let names ← (targets.mapM (bindingName · "binding name") : Except String _)
        return .letTuple names f args
      fail "tuple assignment requires a call on the right"
  let keyword := ["while ", "elif ", "else", "for ", "def "].any (startsWith line ·)
  if !keyword then
    if let some op := topLevelCmp line then
      let fix := if op == "==" || op == "!=" then s!"write `assert {line}`"
        else s!"`{op}` is not a predicate: order facts come from `assert log x < k`"
      fail s!"`{line}` is a comparison, not a statement: {fix}"
  if let .call f args ← parseExpr line then return .call f args
  fail s!"statement has no effect: `{line}`"

/-- `if a == b:` or `if a != b:`, its `if `/`elif ` already stripped into `header`, with an
`elif`/`else` at the same indentation (an `elif` is an `else` holding an `if`). -/
partial def ifStmt (header : String) (indent : Nat) : P StmtKind := do
  let some cond := stripSuffix? header ":" | fail "`if` needs `:`"
  let (cond, forceConst) ← match stripConstWrapper cond with
    | some inner => pure (inner, true)
    | none =>
      if (topLevelCmp cond).isNone &&
          (stripPrefix? (trimStart cond) "const").any fun r => startsWith (trimStart r) "(" then
        fail "`const(...)` must wrap the WHOLE condition and balance its brackets: `if const(a == \
            b):`"
      else pure (cond, false)
  let (eq, l, r) ← match splitOnceTop cond "==", splitOnceTop cond "!=" with
    | some (l, r), _ => pure (true, l, r)
    | none, some (l, r) => pure (false, l, r)
    | none, none => fail "an `if` condition must be `a == b` or `a != b`"
  let lhs ← parseExpr l
  let rhs ← parseExpr r
  advance
  let thn ← block indent
  let mut els := []
  if let some l ← cur? then
    if l.indent == indent then
      if l.text == "else:" then
        advance
        els ← block indent
      else if let some rest := stripPrefix? l.text "elif " then
        let atElif ← here
        els := [.mk atElif (← withLine atElif (ifStmt rest indent))]
  return .ite eq lhs rhs thn els forceConst

end

/-! ## Functions -/

/-- A function header `def name(params):` and its body; `inline` when an `@inline` preceded it. -/
def funcHeader (inline : Bool) (indent : Nat) (line : String) : P Func := do
  let some header := stripPrefix? line "def " | fail s!"expected `def`, got `{line}`"
  let some header := stripSuffix? header ":" | fail "function header needs `:`"
  let some o := find? header "(" | fail "function header needs `(`"
  let name := trim (take header o)
  let some close := (rfindByte? header ')'.toUInt8).filter (o < ·)
    | fail "function header needs `)` after `(`"
  if !isIdent name then
    fail s!"function name `{name}` is not a plain identifier. A top-level constant's name is \
        reserved, and is substituted before parsing, so a function may not reuse one"
  let paramsStr := trim (sub header (o + 1) close)
  let mut params : Array Param := #[]
  if !paramsStr.isEmpty then
    for part in splitByte paramsStr ','.toUInt8 do
      if (trim part).isEmpty then fail s!"`def {name}`: empty parameter (a trailing comma?)"
      let (pname, ann) := match splitOnce? part ":" with
        | some (n, a) => (n, some (trim a))
        | none => (part, none)
      let kind ← match ann with
        | none => pure (.runtime .scalar)
        | some "Const" => pure .const
        | some a => stackBufParam name a
      params := params.push { name := ← bindingName pname "parameter name", kind }
  let dup? := params.zipIdx.find? fun (p, i) => (params.extract 0 i).any (·.name == p.name)
  if let some (dup, _) := dup? then fail s!"parameter `{dup.name}` is declared twice"
  advance
  let body ← block indent
  if let some p := params.find? (fun p => p.kind == .const && rebindsInBlock p.name body) then
    fail s!"`def {name}`: `{p.name}` is a Const parameter, substituted as a literal into the body, \
        so it cannot be rebound inside an `if` or an `unroll`; bind a new name"
  let nRet := body.foldl (fun m s => match s.kind with
    | .ret es => max m es.length
    | _ => m) 0
  let returnShapes := List.replicate nRet .scalar
  return { name, params := params.toList, returnShapes, body, inline }

/-- A function, an optional `@inline` line first, and the line of its `def`. -/
def func : P (Func × Nat) := do
  let first := ((← cur?).map (·.src)).getD 0
  withLine first do
    let line := (← read)[← get]!
    let (inline, line) ← match stripPrefix? line.text "@" with
      | some dec =>
        if trim dec != "inline" then fail s!"unknown decorator `@{trim dec}` (only `@inline`)"
        advance
        let some l ← cur? | fail "`@inline` must precede a `def`"
        pure (true, l)
      | none => pure (false, line)
    let atDef ← here
    return (← withLine atDef (funcHeader inline line.indent line.text), atDef)

/-- Every function, each with the line of its `def`. -/
def funcs : P (Array (Func × Nat)) := do
  let mut out := #[]
  while (← get) < (← read).size do
    out := out.push (← func)
  return out

/-! ## Return shapes -/

/-- The shape of a returned or bound expression (`expr_shape`). -/
def exprShape (locals : Std.HashMap String Shape) (known : Std.HashMap String (List Shape)) :
    Expr → Shape
  | .var v => locals.getD v .scalar
  | .stackBuf n => .stackBuf n
  | .list es => .stackBuf es.length
  | .call f _ => match known.get? f with
    | some [s] => s
    | _ => .scalar
  | _ => .scalar

/-- A function's return shapes, given every function's current ones (`scan`): its last top-level
`return`'s, a name taking the shape of its last binding. -/
def scanShapes (known : Std.HashMap String (List Shape)) (f : Func) : List Shape := Id.run do
  let mut locals : Std.HashMap String Shape :=
    f.params.foldl (fun m p => m.insert p.name p.shape) {}
  let mut returns := List.replicate f.returnShapes.length Shape.scalar
  for s in f.body do
    match s.kind with
    | .let_ x e => locals := locals.insert x (exprShape locals known e)
    | .letTuple xs g _ =>
      let shapes := (known.get? g).getD []
      for (x, i) in xs.zipIdx do
        locals := locals.insert x (shapes[i]?.getD .scalar)
    | .unroll v _ _ body =>
      locals := locals.insert v .scalar
      for t in body do
        if let .let_ x e := t.kind then locals := locals.insert x (exprShape locals known e)
    | .letHintWitness x _ => locals := locals.insert x .scalar
    | .ret es => returns := es.map (exprShape locals known)
    | _ => pure ()
  return returns

/-- Every function's return shapes, iterated to a fixed point so a wrapper may return a buffer
a later function makes (`infer_return_shapes`). -/
def inferReturnShapes (fs : List Func) : List Func := Id.run do
  let mut known := fs.map (·.returnShapes)
  for _ in [0:fs.length + 1] do
    let table := (fs.zip known).foldl (fun m (f, r) => m.insert f.name r) ({} : Std.HashMap _ _)
    let next := fs.map (scanShapes table)
    if next == known then break
    known := next
  return (fs.zip known).map fun (f, r) => { f with returnShapes := r }

/-! ## The program -/

/-- The program, after the functions and constant arrays of `lib` (empty, or another file's program, its
`main` dropped, whose scalar global constants are among `replacements`), and its scalar global constants
in declaration order, each with its value. Every function's return shapes are inferred over both. -/
def parseProgram (text : String) (replacements : List (String × String)) (lib : Program := ⟨[], []⟩) :
    Except Err (Program × List (String × Nat)) := do
  let reshapes (v : String) := ["\n", "#", "\""].any fun c => (find? v c).isSome
  if let some k := (((replacements.filter (reshapes ·.2)).map (·.1)).mergeSort (· ≤ ·)).head? then
    throw { msg := s!"placeholder `{k}` contains a newline, `#` or `\"`, which would reshape the \
        line" }
  let lines ← significantLines (applyReplacements text (Std.HashMap.ofList replacements))
  let g ← globals lines
  let arrays := lib.constArrays ++ g.arrays.toList
  if let some (a, _) := g.arrays.find? fun (a, _) => lib.constArrays.any (·.1 == a) then
    throw { msg := s!"global constant `{a}` is declared twice" }
  let funcLines := (lines.extract g.start lines.size).map fun l =>
    { l with text := applyReplacements l.text g.consts }
  let (fs, _) ← (funcs.run funcLines).run 0
  for h : k in [0:fs.size] do
    let (f, line) := fs[k]
    let err (msg : String) : Err := { line := some line, msg }
    if lib.funcs.any (·.name == f.name) || (fs.extract 0 k).any (·.1.name == f.name) then
      throw (err s!"function `{f.name}` is defined twice")
    if (find? f.name "__").isSome then
      throw (err s!"function name `{f.name}` may not contain `__`, which is reserved for the names \
          the compiler generates (a loop helper, a `Const` specialization)")
    if builtins.contains f.name then
      throw (err s!"`{f.name}` is a builtin, so a function of that name could never be called: the \
          builtin takes every call site. Rename it")
    if arrays.any (·.1 == f.name) then
      throw (err s!"`{f.name}` is a top-level constant array, so the name is reserved: rename the \
          function")
  let program := { funcs := inferReturnShapes (lib.funcs ++ (fs.map (·.1)).toList), constArrays := arrays }
  return (program, g.order.toList)

public section

/-- Parse the zkDSL program `text` of the file `file`, with the host's placeholders
`replacements` substituted first; also the scalar global constants in declaration order, each
with its value. -/
def parseWithConstants (file text : String) (replacements : List (String × String)) :
    Except Error (Program × List (String × Nat)) :=
  (parseProgram text replacements).mapError fun e => { file, line := e.line.getD 0, msg := e.msg }

/-- Parse the zkDSL program `text` of the file `file`, with the host's placeholders
`replacements` substituted first. -/
def parse (file text : String) (replacements : List (String × String)) : Except Error Program :=
  (parseWithConstants file text replacements).map (·.1)

/-- Parse the zkDSL program `text` of the file `file` over a library: `lib`, another file's program, and its scalar
global constants `libConsts`. The library's functions but its `main` come first, and its constants and constant
arrays are the program's, as if `text` followed its functions; its line numbers stay its own. -/
def parseOver (lib : Program × List (String × Nat)) (file text : String) (replacements : List (String × String)) :
    Except Error (Program × List (String × Nat)) :=
  let (lp, lc) := lib
  let lp := { lp with funcs := lp.funcs.filter (·.name != "main") }
  (parseProgram text (replacements ++ lc.map fun (n, v) => (n, toString v)) lp).mapError
    fun e => { file, line := e.line.getD 0, msg := e.msg }

end
end LeanVM.Frontend
