/-
  Guest.DataLit

  `data% t`: a data literal read by its own reader and built as a term without elaborating each of
  its nodes.
-/

module

public meta import Lean.Elab.SyntheticMVars
public meta import Lean.Elab.MutualDef
public meta import Lean.Meta.AbstractNestedProofs
public meta import Lean.Meta.LetToHave
public meta import Lean.Parser.Extension
public meta import Lean.PrettyPrinter.Formatter
public meta import Lean.PrettyPrinter.Parenthesizer
public meta import Guest.Packed.NatLit
public import Guest.Packed.NatLit

/-!
# Data literals as terms

The generated data of the guest's certificates (a pack's copy of a function's code,
`Pack/*/Bundle.lean`; its core IR, `Pack/*/Core*.lean`) is hundreds of thousands of constructor
applications of numerals, strings and lists. Lean's term parser reads such text slowly (it tries the
term notations of every imported module at each token), and the elaborator elaborates every
application, numeral and list against its expected type, synthesizes each numeral's instance and
unifies the results.

`data% t` takes the text of `t` as one token, without the term parser: the literal runs to the end
of its brackets, or at its outer level to a `,`, a closing bracket, a blank line or a line that is
not indented. Its own reader then reads the forms below, and the term is built directly from the
expected type: an application `.c a₁ … aₙ` (or `c a₁ … aₙ`, `⟨a₁, …, aₙ⟩`) of a constant whose
binders after the type's parameters are the `n` explicit arguments, each built at its binder's
type; `List.flatten l` at a list type; a numeral at `ℕ` as the elaborator writes it
(`OfNat.ofNat ℕ n (instOfNatNat n)`), a raw one (`nat_lit n`, `nat_hex% "…"`, `Packed/NatLit.lean`);
a string; a list `[a, …]` or `a :: l`; a tuple `(a, b, …)`. A bracketed part of another form, or a constructor applied to other than its fields (a
flattened `⟨a, b, c⟩` at a structure of two fields), is parsed and elaborated as usual. Nothing here
is trusted: the kernel checks each definition's value against its type. It is for the proofs'
generated data only: the statement's data (`formal/apps/aggregation/Guest/Statement/`) stays plain Lean. Lake compiles
this module (`precompileModules` in `lakefile.toml`).

A generated module's `noncomputable def x : T := data% t`, in an exposed public section, is added by
this module's own `declaration` elaborator (`elabDataDef`): the definition Lean's `def` would add,
without the passes over its value that change nothing in a term of constructor applications and
literals (`plainData`) and cost more than building it. Any other declaration falls through to
Lean's `def`.
-/

namespace LeanVM.Guest.DataLit

open Lean Elab Term Meta Parser

public meta section

/-! ## The literal's extent -/

/-- Whether `ch` opens a bracket. -/
def isOpen (ch : Char) : Bool := ch == '(' || ch == '[' || ch == '⟨' || ch == '{'

/-- Whether `ch` closes a bracket. -/
def isClose (ch : Char) : Bool := ch == ')' || ch == ']' || ch == '⟩' || ch == '}'

/-- The position after a string literal whose body starts at `i`. -/
partial def skipStr (c : ParserContext) (i : String.Pos.Raw) : String.Pos.Raw :=
  if c.atEnd i then i
  else
    let ch := c.get i
    if ch == '"' then c.next i
    else if ch == '\\' then skipStr c (c.next (c.next i))
    else skipStr c (c.next i)

/-- Whether the line from `i` is blank. -/
partial def blankFrom (c : ParserContext) (i : String.Pos.Raw) : Bool :=
  if c.atEnd i then true
  else
    let ch := c.get i
    if ch == '\n' then true else if ch == ' ' then blankFrom c (c.next i) else false

/-- The number of spaces from `i`. -/
partial def indentFrom (c : ParserContext) (i : String.Pos.Raw) (n : Nat := 0) : Nat :=
  if !c.atEnd i && c.get i == ' ' then indentFrom c (c.next i) (n + 1) else n

/-- The start of the line holding `i`. -/
partial def lineStart (c : ParserContext) (i : String.Pos.Raw) : String.Pos.Raw :=
  if i.byteIdx == 0 then i
  else
    let j := c.prev i
    if c.get j == '\n' then i else lineStart c j

/-- The end of a literal from `i`, `d` brackets deep, whose first line is indented by `base`: at its
outer level it ends at a `,`, a closing bracket, or a line break not followed by a line indented
further. -/
partial def scan (c : ParserContext) (base : Nat) (i : String.Pos.Raw) (d : Nat) : String.Pos.Raw :=
  if c.atEnd i then i
  else
    let ch := c.get i
    if ch == '"' then scan c base (skipStr c (c.next i)) d
    else if isOpen ch then scan c base (c.next i) (d + 1)
    else if isClose ch then if d == 0 then i else scan c base (c.next i) (d - 1)
    else if d == 0 && ch == ',' then i
    else if d == 0 && ch == '\n' then
      let j := c.next i
      if !blankFrom c j && indentFrom c j > base then scan c base j d else i
    else scan c base (c.next i) d

/-- The last position from `i` back to `lo` that follows no whitespace. -/
partial def trimBack (c : ParserContext) (lo i : String.Pos.Raw) : String.Pos.Raw :=
  if i ≤ lo then i
  else
    let j := c.prev i
    if (c.get j).isWhitespace then trimBack c lo j else i

/-- The literal's text, one atom. -/
def dataBodyFn : ParserFn := fun c s =>
  let lo := s.pos
  let hi := trimBack c lo (scan c (indentFrom c (lineStart c lo)) lo 0)
  if hi ≤ lo then s.mkError "data literal"
  else rawFn (fun _ s => s.setPos hi) (trailingWs := true) c s

/-- The literal's text, one atom. -/
def dataBody : Parser := { fn := dataBodyFn }

@[combinator_formatter dataBody]
def dataBody.formatter : PrettyPrinter.Formatter := PrettyPrinter.Formatter.visitAtom .anonymous

@[combinator_parenthesizer dataBody]
def dataBody.parenthesizer : PrettyPrinter.Parenthesizer := PrettyPrinter.Parenthesizer.visitToken

/-- `data% t`: the data literal `t`, built at the expected type. -/
@[term_parser] def dataLit := leading_parser:maxPrec "data% " >> dataBody

/-! ## Reading the literal -/

/-- A literal's parts, each with the byte range `[a, b)` of its text. -/
inductive D where
  /-- A numeral, `raw` if the kernel's literal itself (`nat_lit`, `nat_hex%`). -/
  | nat (a b : Nat) (n : Nat) (raw : Bool)
  | str (a b : Nat) (s : String)
  /-- `c a₁ … aₙ`, or `.c a₁ … aₙ` if `dot`. -/
  | app (a b : Nat) (dot : Bool) (c : Name) (args : Array D)
  /-- `[x₁, …]`, or `x₁ :: … :: tl`. -/
  | list (a b : Nat) (xs : Array D) (tl : Option D)
  | tuple (a b : Nat) (xs : Array D)
  | anon (a b : Nat) (xs : Array D)
  /-- Text read by Lean's parser. -/
  | src (a b : Nat)
  deriving Inhabited

/-- The byte range of `d`'s text. -/
def D.range : D → Nat × Nat
  | .nat a b .. | .str a b .. | .app a b .. | .list a b .. | .tuple a b .. | .anon a b .. | .src a b => (a, b)

/-- A literal's text as bytes. -/
abbrev Txt := ByteArray

/-- The byte at `i`, `0` past the end. -/
@[inline] def byte (t : Txt) (i : Nat) : UInt8 := t[i]?.getD 0

/-- The character at `i` and its length in bytes (UTF-8). -/
def charAt (t : Txt) (i : Nat) : Char × Nat :=
  let b0 := (byte t i).toNat
  if b0 < 0x80 then (Char.ofNat b0, 1)
  else if b0 < 0xE0 then (Char.ofNat (((b0 &&& 0x1F) <<< 6) ||| ((byte t (i + 1)).toNat &&& 0x3F)), 2)
  else if b0 < 0xF0 then
    (Char.ofNat (((b0 &&& 0x0F) <<< 12) ||| (((byte t (i + 1)).toNat &&& 0x3F) <<< 6) |||
      ((byte t (i + 2)).toNat &&& 0x3F)), 3)
  else
    (Char.ofNat (((b0 &&& 0x07) <<< 18) ||| (((byte t (i + 1)).toNat &&& 0x3F) <<< 12) |||
      (((byte t (i + 2)).toNat &&& 0x3F) <<< 6) ||| ((byte t (i + 3)).toNat &&& 0x3F)), 4)

/-- The position after the whitespace from `i`. -/
partial def ws (t : Txt) (i : Nat) : Nat :=
  let b := byte t i
  if b == 32 || b == 10 || b == 13 || b == 9 then ws t (i + 1) else i

/-- The position after a string literal whose body starts at byte `i`. -/
partial def skipStrB (t : Txt) (i : Nat) : Nat :=
  if i ≥ t.size then i else if byte t i == 34 then i + 1
  else if byte t i == 92 then skipStrB t (i + 2) else skipStrB t (i + 1)

/-- The position after the bracket opened before `i`, `d` deep, or `none` if it is not closed. -/
partial def skipGroup (t : Txt) (i : Nat) (d : Nat) : Option Nat :=
  if i ≥ t.size then none
  else
    let (ch, n) := charAt t i
    if ch == '"' then skipGroup t (skipStrB t (i + 1)) d
    else if isOpen ch then skipGroup t (i + n) (d + 1)
    else if isClose ch then if d == 0 then some (i + n) else skipGroup t (i + n) (d - 1)
    else skipGroup t (i + n) d

/-- The text `[a, b)` of `t`. -/
def slice (t : Txt) (a b : Nat) : String := String.fromUTF8! (t.extract a b)

/-- The position of the `»` closing an escaped part from `j`. -/
partial def escEnd (t : Txt) (j : Nat) : Option Nat :=
  if j ≥ t.size then none else if (charAt t j).1 == '»' then some j else escEnd t (j + (charAt t j).2)

/-- The position after an identifier part's rest from `j`. -/
partial def idRest (t : Txt) (j : Nat) : Nat :=
  let (ch, k) := charAt t j
  if j < t.size && isIdRest ch then idRest t (j + k) else j

/-- An identifier from `i` (`«…»` parts allowed), after the parts `n`, and the position after it. -/
partial def ident (t : Txt) (i : Nat) (n : Name := .anonymous) : Option (Name × Nat) :=
  let (ch, k) := charAt t i
  let r : Option (Name × Nat) :=
    if ch == '«' then (escEnd t (i + k)).map fun j => (n.str (slice t (i + k) j), j + 2)
    else if isIdFirst ch then
      let j := idRest t (i + k)
      some (n.str (slice t i j), j)
    else none
  match r with
  | none => none
  | some (n, j) =>
    if byte t j == 46 then
      let ch := (charAt t (j + 1)).1
      if ch == '«' || isIdFirst ch then ident t (j + 1) n else some (n, j)
    else some (n, j)

/-- The position after the hexadecimal digits from `j`. -/
partial def hexEnd (t : Txt) (j : Nat) : Nat :=
  let h := byte t j
  if (48 ≤ h && h ≤ 57) || (97 ≤ h && h ≤ 102) || (65 ≤ h && h ≤ 70) then hexEnd t (j + 1) else j

/-- A decimal numeral from `i`. -/
partial def numeral (t : Txt) (i : Nat) (acc : Nat := 0) : Nat × Nat :=
  let b := byte t i
  if 48 ≤ b && b ≤ 57 then numeral t (i + 1) (acc * 10 + (b - 48).toNat) else (acc, i)

/-- A string literal whose body starts at `i`: its value and the position after it. -/
partial def strLit (t : Txt) (i : Nat) (acc : String := "") : Option (String × Nat) :=
  if i ≥ t.size then none
  else
    let (ch, k) := charAt t i
    if ch == '"' then some (acc, i + 1)
    else if ch == '\\' then
      match (charAt t (i + 1)).1 with
      | '\\' => strLit t (i + 2) (acc.push '\\')
      | '"' => strLit t (i + 2) (acc.push '"')
      | 'n' => strLit t (i + 2) (acc.push '\n')
      | 't' => strLit t (i + 2) (acc.push '\t')
      | _ => none
    else strLit t (i + k) (acc.push ch)

mutual

/-- A term from `i`: an application, or `x :: l`. -/
partial def term (t : Txt) (i : Nat) : Option (D × Nat) := do
  let i := ws t i
  let (x, j) ← app t i
  let k := ws t j
  if byte t k == 58 && byte t (k + 1) == 58 then
    let (l, m) ← term t (k + 2)
    return (match l with
      | .list _ b xs tl => .list i b (#[x] ++ xs) tl
      | _ => .list i l.range.2 #[x] (some l), m)
  return (x, j)

/-- An application `c a₁ …`, `.c a₁ …`, or an argument. -/
partial def app (t : Txt) (i : Nat) : Option (D × Nat) := do
  let b := byte t i
  if b == 46 then
    let (c, j) ← ident t (i + 1)
    let (args, k) := argsFrom t j #[]
    return (.app i k true c args, k)
  match ident t i with
  | some (c, j) =>
    if c == `nat_lit then
      let j := ws t j
      let (n, k) := numeral t j
      if k == j then none else return (.nat i k n true, k)
    if c == `nat_hex && byte t j == 37 then return ← hexLit t i (j + 1)
    let (args, k) := argsFrom t j #[]
    return (.app i k false c args, k)
  | none => arg t i

/-- `nat_hex% "…"`, whose `nat_hex%` is at `[a, i)`. -/
partial def hexLit (t : Txt) (a i : Nat) : Option (D × Nat) := do
  let i := ws t i
  unless byte t i == 34 do none
  let (s, j) ← strLit t (i + 1)
  let n ← Packed.NatLit.ofHex s
  return (.nat a j n true, j)

/-- The arguments of an application from `i`. -/
partial def argsFrom (t : Txt) (i : Nat) (acc : Array D) : Array D × Nat :=
  let j := ws t i
  let b := byte t j
  -- an argument starts with a bracket, a digit, a quote, a `.` or an identifier
  let starts := b == 40 || b == 91 || b == 34 || b == 46 || (48 ≤ b && b ≤ 57) ||
    (let ch := (charAt t j).1; ch == '⟨' || ch == '«' || isIdFirst ch)
  if j ≥ t.size || !starts then (acc, i)
  else
    let x? : Option (D × Nat) :=
      if b == 46 then (ident t (j + 1)).map fun (c, k) => (.app j k true c #[], k)
      else match ident t j with
        | some (c, k) =>
          if c == `nat_hex && byte t k == 37 then hexLit t j (k + 1)
          else some (.app j k false c #[], k)
        | none => arg t j
    match x? with
    | some (x, k) => argsFrom t k (acc.push x)
    | none => (acc, i)

/-- A numeral, a string, or a bracket: `(x)`, `(x, …)`, `[x, …]`, `⟨x, …⟩`. A bracket whose
contents are of another form is read as text (`src`). -/
partial def arg (t : Txt) (i : Nat) : Option (D × Nat) := do
  let b := byte t i
  if 48 ≤ b && b ≤ 57 then
    let x := byte t (i + 1)
    if b == 48 && (x == 120 || x == 88) then
      let j := hexEnd t (i + 2)
      let n ← Packed.NatLit.ofHex (slice t (i + 2) j)
      return (.nat i j n false, j)
    let (n, j) := numeral t i
    return (.nat i j n false, j)
  if b == 34 then
    let (s, j) ← strLit t (i + 1)
    return (.str i j s, j)
  let (ch, k) := charAt t i
  unless isOpen ch do none
  let close : Char := if ch == '(' then ')' else if ch == '[' then ']' else if ch == '⟨' then '⟩' else '}'
  let inner : Option (D × Nat) := do
    unless ch != '{' do none
    let j := ws t (i + k)
    let (xs, j) ← if (charAt t j).1 == close && ch != '(' then pure (#[], j) else elems t j #[]
    let (c, n) := charAt t j
    unless c == close do none
    let e := j + n
    if ch == '(' then
      if xs.size == 1 then return (xs[0]!, e) else return (.tuple i e xs, e)
    else if ch == '[' then return (.list i e xs none, e)
    else return (.anon i e xs, e)
  match inner with
  | some r => return r
  | none =>
    let e ← skipGroup t (i + k) 0
    return (.src i e, e)

/-- Terms separated by `,` from `i`, up to the closing bracket. -/
partial def elems (t : Txt) (i : Nat) (acc : Array D) : Option (Array D × Nat) := do
  let (x, j) ← term t i
  let j := ws t j
  if byte t j == 44 then elems t (j + 1) (acc.push x) else return (acc.push x, j)

end

/-- The literal `t`'s parts, or the whole text read by Lean's parser. -/
def read (t : Txt) : D :=
  match term t 0 with
  | some (d, j) => if ws t j ≥ t.size then d else .src 0 t.size
  | none => .src 0 t.size

/-! ## Building the term -/

/-- `stx` with no source positions: it was parsed from a part of the literal's text. -/
partial def noInfo : Syntax → Syntax
  | .node _ k args => .node .none k (args.map noInfo)
  | .atom _ v => .atom .none v
  | .ident _ raw v pre => .ident .none raw v pre
  | s => s

/-- `t` elaborated as usual at type `ty`. -/
def elabUsual (stx : Syntax) (ty : Expr) : TermElabM Expr := do
  let e ← elabTermEnsuringType stx ty
  synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

/-- `t` if it is a `∀`, else its weak head normal form. -/
def whnfPi (t : Expr) : MetaM Expr := if t.isForall then pure t else whnf t

/-- The constant `.id` names at type `ty`, as the elaborator resolves it: in the namespace of the
type's head, then of each unfolding. -/
partial def dotName (id : Name) (ty : Expr) : MetaM (Option Name) := do
  let ty ← instantiateMVars ty
  if let .const I _ := ty.cleanupAnnotations.getAppFn then
    if (← getEnv).contains (I ++ id) then return some (I ++ id)
  let some ty ← unfoldDefinition? ty | return none
  dotName id (← whnfCore ty)

/-- Constant `c` at type `ty`, and its type: a constructor of `ty`'s inductive type applied to `ty`'s
parameters, or a constant without universe parameters. -/
def constAt (c : Name) (ty : Expr) : MetaM (Option (Expr × Expr)) := do
  let some ci := (← getEnv).find? c | return none
  let .ctorInfo v := ci | return if ci.levelParams.isEmpty then some (.const c [], ci.type) else none
  let ty ← whnfR ty
  let .const I us := ty.getAppFn | return none
  unless I == v.induct && ty.getAppNumArgs == v.numParams do return none
  let ps := ty.getAppArgs
  return some (mkAppN (.const c us) ps, ← instantiateForall (ci.instantiateTypeLevelParams us) ps)

/-- What a literal's build resolves once rather than at each of its nodes: the types' weak head
normal forms, the constants `.c` and `c` name, and a constant at a type with its type. A name the
environment lacks is looked up slowly (among the reserved names), and a type such as `List Core.Stmt`
recurs at every node. -/
structure Cache where
  whnf : Std.HashMap Expr Expr := {}
  dot : Std.HashMap (Name × Expr) (Option Name) := {}
  glob : Std.HashMap Name (Option Name) := {}
  atTy : Std.HashMap (Name × Expr) (Option (Expr × Expr)) := {}

/-- The build's monad: the elaborator's, with the literal's `Cache`. -/
abbrev B := ReaderT (IO.Ref Cache) TermElabM

/-- `f`'s value at key `k`, computed once per literal. -/
@[inline] def memo {κ ν : Type} [BEq κ] [Hashable κ] (get : Cache → Std.HashMap κ ν)
    (put : Cache → Std.HashMap κ ν → Cache) (k : κ) (f : B ν) : B ν := do
  let r ← readThe (IO.Ref Cache)
  if let some v := (get (← r.get))[k]? then return v
  let v ← f
  r.modify fun c => put c ((get c).insert k v)
  return v

/-- `whnfR ty`, once per type without metavariables. -/
def whnfRC (ty : Expr) : B Expr :=
  if ty.hasMVar then whnfR ty else memo (·.whnf) ({ · with whnf := · }) ty (whnfR ty)

/-- `dotName id ty`, once per name and type without metavariables. -/
def dotNameC (id : Name) (ty : Expr) : B (Option Name) :=
  if ty.hasMVar then dotName id ty else memo (·.dot) ({ · with dot := · }) (id, ty) (dotName id ty)

/-- The constant `c` names, once per name. -/
def globalC (c : Name) : B (Option Name) :=
  memo (·.glob) ({ · with glob := · }) c
    (try some <$> realizeGlobalConstNoOverload (mkIdent c) catch _ => pure none)

/-- `constAt c ty`, once per constant and type without metavariables. -/
def constAtC (c : Name) (ty : Expr) : B (Option (Expr × Expr)) :=
  if ty.hasMVar then constAt c ty else memo (·.atTy) ({ · with atTy := · }) (c, ty) (constAt c ty)

mutual

/-- `d` built at type `ty`, or its text elaborated as usual where it is not of a form built here. -/
partial def build (t : Txt) (d : D) (ty : Expr) : B Expr := do
  match ← tryBuild t d ty with
  | some e => return e
  | none =>
    let (a, b) := d.range
    match Parser.runParserCategory (← getEnv) `term (slice t a b) with
    | .ok stx => elabUsual (noInfo stx) ty
    | .error e => throwError "data%: {e}"

/-- `d` built at type `ty`, if it is of a form built here. -/
partial def tryBuild (t : Txt) (d : D) (ty : Expr) : B (Option Expr) := do
  match d with
  | .nat _ _ n raw =>
    return if (← whnfRC ty).isConstOf ``Nat then some (if raw then mkRawNatLit n else mkNatLit n) else none
  | .str _ _ s => return if (← whnfRC ty).isConstOf ``String then some (mkStrLit s) else none
  | .list _ _ xs tl => listOf t xs tl (← whnfRC ty)
  | .tuple _ _ xs => tupleOf t xs.toList (← whnfRC ty)
  | .anon _ _ xs =>
    let ty ← whnfRC ty
    let .const I _ := ty.getAppFn | return none
    let some (.inductInfo v) := (← getEnv).find? I | return none
    let [c] := v.ctors | return none
    appConst t c xs ty
  | .app _ _ true c args =>
    let some c ← dotNameC c ty | return none
    appConst t c args ty
  | .app _ _ false c args =>
    let some c ← globalC c | return none
    if c == ``List.flatten && args.size == 1 then flattenOf t args[0]! (← whnfRC ty) else
    appConst t c args ty
  | .src .. => return none

/-- The list of the elements `xs` followed by the list `tl` (`[]` if absent) at type `ty`. -/
partial def listOf (t : Txt) (xs : Array D) (tl : Option D) (ty : Expr) : B (Option Expr) := do
  let .app (.const ``List us) α := ty | return none
  let mut l ← match tl with
    | some tl => build t tl ty
    | none => pure (mkApp (.const ``List.nil us) α)
  for a in xs.reverse do
    l := mkApp3 (.const ``List.cons us) α (← build t a α) l
  return some l

/-- `List.flatten l` at type `ty`, a list type `List α`, with `l` at `List (List α)`. -/
partial def flattenOf (t : Txt) (l : D) (ty : Expr) : B (Option Expr) := do
  let .app (.const ``List us) α := ty | return none
  return some (mkApp2 (.const ``List.flatten us) α (← build t l (mkApp (.const ``List us) ty)))

/-- The tuple `(x₀, x₁, …)` at type `ty`, a product `α × β` with `(x₁, …)` at `β`. -/
partial def tupleOf (t : Txt) (xs : List D) (ty : Expr) : B (Option Expr) := do
  match xs with
  | [] => return none
  | [x] => return some (← build t x ty)
  | x :: r =>
    let .app (.app (.const ``Prod us) α) β := ty | return none
    let some r ← tupleOf t r (← whnfRC β) | return none
    return some (mkApp4 (.const ``Prod.mk us) α β (← build t x α) r)

/-- Constant `c` applied to `args` at type `ty` (`constAt`), each argument at its binder's type, the
binders after the type's parameters exactly the arguments, all explicit (a constructor's fields
counted before any is built). -/
partial def appConst (t : Txt) (c : Name) (args : Array D) (ty : Expr) : B (Option Expr) := do
  if let some (.ctorInfo v) := (← getEnv).find? c then
    unless v.numFields == args.size do return none
  let some (f, fty) ← constAtC c ty | return none
  let mut e := f
  let mut ft := fty
  for a in args do
    let .forallE _ d b .default ← whnfPi ft | return none
    let x ← build t a d
    e := mkApp e x
    ft := b.instantiate1 x
  if (← whnfPi ft).isForall then return none
  return some e

end

@[term_elab dataLit] def elabDataLit : TermElab := fun stx ty? => do
  tryPostponeIfNoneOrMVar ty?
  let some ty := ty? | throwError "data%: the expected type is not known"
  let t := stx[1].getAtomVal.toUTF8
  (build t (read t) (← instantiateMVars ty)).run (← IO.mkRef {})

/-! ## Data definitions -/

/-- Whether no application of constant `c`, to any arguments, is a proof: its type's final codomain
lives in a universe that is never `Prop`. -/
def neverProof (c : Name) : MetaM Bool := do
  let some ci := (← getEnv).find? c | return false
  forallTelescopeReducing ci.type fun _ b => do
    let .sort u ← whnfD (← inferType b) | return false
    return u.isNeverZero

/-- Whether Lean's definition pipeline would leave `e` as it is: `e` is applications of constants
to literals, sorts and such applications, and no application of its constants is a proof, so
`abstractNestedProofs` finds nothing to abstract and `letToHave` no `let`. -/
def plainData (e : Expr) : MetaM Bool := do
  if (e.find? fun x => !(x.isApp || x.isConst || x.isLit || x.isSort)).isSome then return false
  e.getUsedConstants.allM neverProof

open Command in
/-- `noncomputable def x : T := data% t`, in an exposed public section (the generated modules' form):
the value is built as `data%` builds it and added as Lean's definition pipeline adds it
(`Lean.Elab.addNonRec`), without the pipeline's passes over the value where they would leave it
unchanged (`plainData`): `abstractNestedProofs` infers the type of every subterm, which costs more
than building the term. The value, its sharing, the definition's reducibility hints, docstring and
`noncomputable` mark are the pipeline's, and the kernel checks the definition. A declaration of
any other form is elaborated by Lean's `def` (`throwUnsupportedSyntax` hands it on). -/
@[command_elab Lean.Parser.Command.declaration] def elabDataDef : CommandElab := fun stx => do
  let `($mods:declModifiers def $id:ident : $tyStx:term := $v:term) := stx | throwUnsupportedSyntax
  unless v.raw.isOfKind ``dataLit do throwUnsupportedSyntax
  let m ← elabModifiers mods
  let sc ← getScope
  -- as Lean's `declaration` elaborator: a public section's declarations are elaborated exporting
  withExporting (isExporting := sc.isPublic) do
  let env ← getEnv
  let exposeSection := sc.attrs.all fun a => a.raw[1][0].getId.eraseMacroScopes == `expose
  unless m.computeKind == .noncomputable && m.attrs.isEmpty && !m.isUnsafe && m.recKind matches .default &&
    !m.isProtected && sc.levelNames.isEmpty && sc.varDecls.isEmpty &&
    (!env.header.isModule || (m.isInferredPublic env && !sc.attrs.isEmpty && exposeSection)) do
    throwUnsupportedSyntax
  let declName ← liftTermElabM do return (← Elab.expandDeclId (← getCurrNamespace) [] id m).declName
  liftTermElabM do
    modifyEnv (addNoncomputable · declName)
    withDeclName declName <| withSaveInfoContext do
      let ty ← elabType tyStx
      let val ← elabTermEnsuringType v ty
      synthesizeSyntheticMVarsNoPostponing
      let ty ← instantiateMVars ty
      let val ← instantiateMVars val
      if ty.hasMVar || val.hasMVar || ty.hasLevelParam || val.hasLevelParam then
        throwError "data%: the definition's type or value is not closed"
      let #[ty, val] := ShareCommon.shareCommon' #[ty, val] | unreachable!
      let cleanup := cleanup.letToHave.get (← getOptions)
      let val ← if ← plainData val then pure val else do
        let val ← withDeclNameForAuxNaming declName (Meta.abstractNestedProofs val)
        if cleanup then letToHave val else pure val
      let ty ← if cleanup then letToHave ty else pure ty
      let hints := .regular (getMaxHeight (← getEnv) val + 1)
      addDecl <| .defnDecl { name := declName, levelParams := [], type := ty, value := val, hints, safety := .safe }
      addDocString' declName .missing m.docString?
      addTermInfo' id (← mkConstWithLevelParams declName) (isBinder := true)
  addDeclarationRangesForBuiltin declName m.stx stx

end

end LeanVM.Guest.DataLit
