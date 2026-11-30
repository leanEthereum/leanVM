module

public import Lean
public import Kraken.X64.Parser

/-!
# The program, from rustc's assembly

`lake exe ingest` reads the assembly `formal/x86/build.sh` links the binary from and writes the program the proofs
are about as Lean. The program is the functions reachable from the entry `leanvm_fv_prove` by calls, jumps and
references, in the assembly's order, then the data they refer to, directly or through data words. A thread-local
symbol (`sym@TPOFF`) is no data item: its offset from the thread pointer is the host's (`Labels.tpoff`). Each
function's local labels are renamed after the function (`.LBB<n>_<b>` to `.L<Fn>_<b>`, in jump tables too; its
constant pools and jump tables likewise; `.Ltmp<k>` and `.Lfunc_begin<n>` dropped), other local data labels after
their contents, and a function's Lean name depends on its demangled name alone (`cli/Ingest.lean`), so a function
rustc emits identically in two builds ingests identically. Inside a function, loop alignment (`.p2align`) is Kraken's
`.align`; call-frame directives are dropped, line directives (`.loc`) kept as data beside the code.

Adapted from Kevaundray Wedderburn's `RustcIngest` (leanVM PR #837): the text utilities, function splitting, label
renaming, data directives and the Lean source of a term are his; reachability, data items by section, thread-local
symbols and names from the demangled symbols are new.
-/

open Lean

namespace X86.Ingest

@[expose] public section

/-! ## Text utilities -/

def isIdentChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '.' || c == '$'

def trimStr (s : String) : String := s.trimAscii.toString

/-- The line without a trailing comment starting with `marker`. -/
def stripComment (marker s : String) : String :=
  match s.splitOn marker with
  | [] => ""
  | c :: _ => c

/-- `s` with every token `t` (a maximal run of identifier characters starting with `.L`, after a non-identifier
character or an immediate's `$`) replaced by `f t`. -/
def mapLocalTokens (f : String → String) (s : String) : String := Id.run do
  let cs := s.toList.toArray
  let mut out : Array Char := #[]
  let mut i := 0
  while i < cs.size do
    let c := cs[i]!
    let prevIdent := i > 0 && isIdentChar cs[i-1]! && cs[i-1]! != '$'
    if !prevIdent && c == '.' && i + 1 < cs.size && cs[i+1]! == 'L' then
      let mut j := i
      while j < cs.size && isIdentChar cs[j]! do j := j + 1
      out := out ++ (f (String.ofList (cs.extract i j).toList)).toList.toArray
      i := j
    else
      out := out.push c
      i := i + 1
  return String.ofList out.toList

/-- The tokens starting with `.L` in `s`. -/
def localTokens (s : String) : Array String := Id.run do
  let mut acc := #[]
  let cs := s.toList.toArray
  let mut i := 0
  while i < cs.size do
    let prevIdent := i > 0 && isIdentChar cs[i-1]! && cs[i-1]! != '$'
    if !prevIdent && cs[i]! == '.' && i + 1 < cs.size && cs[i+1]! == 'L' then
      let mut j := i
      while j < cs.size && isIdentChar cs[j]! do j := j + 1
      acc := acc.push (String.ofList (cs.extract i j).toList)
      i := j
    else
      i := i + 1
  return acc

/-- The label a line `name:` defines. -/
def labelOf? (line : String) : Option String :=
  let t := trimStr line
  if t.endsWith ":" && !t.isEmpty && (t.dropEnd 1).toString.all isIdentChar then
    some (t.dropEnd 1).toString
  else none

/-- The line's first word and the rest, tabs read as spaces. -/
def splitDirective (line : String) : String × String :=
  match (trimStr line).replace "\t" " " |>.splitOn " " with
  | d :: rest => (d, trimStr (" ".intercalate rest))
  | [] => ("", "")

/-! ## Functions -/

/-- A function of the assembly: its symbol, the `n` of its `.Lfunc_begin<n>`, and its lines from `name:`
(included) to `.Lfunc_end<n>:` (excluded). -/
structure AsmFn where
  name : String
  index : Nat
  lines : Array String

/-- The functions of the assembly, in order. -/
def functions (ls : Array String) : Except String (Array AsmFn) := do
  let mut fns := #[]
  let mut i := 0
  while i + 1 < ls.size do
    match labelOf? ls[i]!, labelOf? ls[i+1]! with
    | some name, some begin =>
      if begin.startsWith ".Lfunc_begin" then
        let n := (begin.drop ".Lfunc_begin".length).toString
        let endLabel := s!".Lfunc_end{n}:"
        let mut j := i + 2
        while j < ls.size && trimStr ls[j]! != endLabel do j := j + 1
        if j == ls.size then throw s!"{name}: no {endLabel}"
        fns := fns.push { name, index := n.toNat!, lines := ls.extract i j }
        i := j
      else i := i + 1
    | _, _ => i := i + 1
  return fns

/-! ## Data items -/

/-- A data item: a label of a data section, the line it is defined at, the log of its alignment (the largest
`.p2align` between it and the data before it), its directives, up to the next label or section, and whether its
section is writable (`.data`, `.bss`). -/
structure DataItem where
  label : String
  pos : Nat
  align : Nat
  body : Array String
  writable : Bool

/-- Whether a section holds data: neither code nor debug information. -/
def isDataSection (name : String) : Bool :=
  !(name.startsWith ".text" || name.startsWith ".debug" || name == ".note.GNU-stack" || name == ".comment")

/-- Whether a directive is a data directive (its bytes are the item's). -/
def isDataDirective (d : String) : Bool :=
  [".byte", ".short", ".value", ".word", ".long", ".quad", ".ascii", ".asciz", ".zero"].contains d

/-- Whether a data section is writable: `.data` or `.bss` (`.data.rel.ro` is not). -/
def isWritableSection (name : String) : Bool :=
  name == ".data" || name == ".bss" || name.startsWith ".bss." ||
    (name.startsWith ".data." && !name.startsWith ".data.rel.ro")

/-- The data items of the assembly, by label. -/
def dataItems (ls : Array String) : Except String (Std.HashMap String DataItem) := do
  let mut m := {}
  let mut inData := false
  let mut writable := false
  let mut i := 0
  while i < ls.size do
    let (d, arg) := splitDirective ls[i]!
    if d == ".section" then
      let name := trimStr (stripComment "," arg)
      inData := isDataSection name
      writable := isWritableSection name
    else if d == ".text" then inData := false
    else if d == ".data" || d == ".bss" then
      inData := true
      writable := true
    else if let some l := labelOf? ls[i]! then
      if inData then
        let mut j := i + 1
        let mut body := #[]
        while j < ls.size do
          let t := trimStr ls[j]!
          if t.isEmpty then j := j + 1; continue
          if !isDataDirective (splitDirective t).1 then break
          body := body.push t
          j := j + 1
        let mut k := i
        let mut align := 0
        while k > 0 do
          k := k - 1
          let (d', arg') := splitDirective ls[k]!
          if d' == ".p2align" then
            let some a := (trimStr (stripComment "," arg')).toNat? | throw s!"bad alignment: {ls[k]!}"
            align := max align a
          else if !(d'.isEmpty || [".section", ".type", ".globl", ".size", ".prefalign", ".weak"].contains d') then
            break
        m := m.insert l { label := l, pos := i, align, body, writable }
    i := i + 1
  return m

/-- A data item's contents: bytes, or a data word of a size whose value Kraken's constant gives. -/
inductive Datum
  | bytes (bs : Array UInt8)
  | word (size : Nat) (src : String)

/-- The most bytes of one `.byteArray` directive. -/
def bytesChunk : Nat := 256

/-- The bytes of a GNU assembler string literal (without its quotes). -/
def unescape (s : String) : Except String (Array UInt8) := do
  let cs := s.toList.toArray
  let mut out : Array UInt8 := #[]
  let mut i := 0
  while i < cs.size do
    let c := cs[i]!
    if c == '\\' then
      let d := cs[i+1]!
      if d.isDigit then
        let mut v := 0
        let mut j := i + 1
        while j < cs.size && j < i + 4 && cs[j]!.isDigit do
          v := v * 8 + (cs[j]!.toNat - '0'.toNat)
          j := j + 1
        out := out.push v.toUInt8
        i := j
      else
        let b ← match d with
          | 'n' => pure 10 | 't' => pure 9 | 'r' => pure 13 | 'b' => pure 8 | 'f' => pure 12
          | '"' => pure 34 | '\\' => pure 92
          | _ => throw s!"unknown escape \\{d} in {s}"
        out := out.push b
        i := i + 2
    else
      if c.toNat ≥ 128 then throw s!"non-ASCII character in {s}"
      out := out.push c.toNat.toUInt8
      i := i + 1
  return out

/-- The size of a data word directive. -/
def dataSize : String → Option Nat
  | ".byte" => some 1 | ".short" | ".value" | ".word" => some 2 | ".long" => some 4 | ".quad" => some 8
  | _ => none

/-- The contents a data item's directives give, adjacent bytes merged and cut in runs of at most `bytesChunk` (a
longer array literal exceeds the elaborator's recursion depth); a word naming a label keeps its directive's line. -/
def parseData (label : String) (body : Array String) : Except String (Array Datum) := do
  let mut out : Array Datum := #[]
  for line in body do
    let (dir, arg) := splitDirective line
    match dir, dataSize dir with
    | ".ascii", _ | ".asciz", _ =>
      unless arg.startsWith "\"" && arg.endsWith "\"" do throw s!"{label}: bad string {arg}"
      let bs ← unescape ((arg.drop 1).dropEnd 1).toString
      out := out.push (.bytes (if dir == ".asciz" then bs.push 0 else bs))
    | ".zero", _ =>
      -- `.zero n` or `.zero n, fill`.
      let (n, fill) ← match (arg.splitOn ",").map trimStr with
        | [n] => pure (n.toNat?, some 0)
        | [n, f] => pure (n.toNat?, f.toNat?)
        | _ => throw s!"{label}: bad .zero {arg}"
      let (some n, some fill) := (n, fill) | throw s!"{label}: bad .zero {arg}"
      unless fill < 256 do throw s!"{label}: bad .zero {arg}"
      out := out.push (.bytes (Array.replicate n fill.toUInt8))
    | _, some size =>
      match arg.toInt? with
      | some v =>
        let v := (v % (2 ^ (8 * size) : Int)).toNat
        out := out.push (.bytes ((List.range size).toArray.map fun k => (v / 2 ^ (8 * k) % 256).toUInt8))
      | none =>
        unless size == 4 || size == 8 do throw s!"{label}: a {size}-byte word naming {arg}"
        out := out.push (.word size s!"{dir} {arg}")
    | _, none => throw s!"{label}: unsupported data directive {line}"
  let mut merged : Array Datum := #[]
  for d in out do
    match merged.back?, d with
    | some (.bytes a), .bytes b => merged := merged.pop.push (.bytes (a ++ b))
    | _, _ => merged := merged.push d
  return merged.flatMap fun
    | .bytes bs => ((List.range ((bs.size + bytesChunk - 1) / bytesChunk)).map fun k =>
        Datum.bytes (bs.extract (k * bytesChunk) ((k + 1) * bytesChunk))).toArray
    | d => #[d]

/-! ## Lean terms as source -/

/-- Whether the constant `n` has an implicit or instance argument among its first `k`. -/
def hasImplicit (env : Environment) (n : Name) (k : Nat) : Bool :=
  match env.find? n with
  | none => true
  | some ci => go ci.type k
where
  go : Expr → Nat → Bool
    | .forallE _ _ b bi, k + 1 => !bi.isExplicit || go b k
    | _, _ => false

/-- An integer literal of type `ty`, from `toExpr`'s `OfNat.ofNat ty n _` or `-(OfNat.ofNat ty n _)`. -/
def numLit? (e : Expr) : Option (Int × Expr) :=
  match e.getAppFn, e.getAppArgs with
  | .const ``OfNat.ofNat _, #[ty, .lit (.natVal n), _] => some (n, ty)
  | .const ``Neg.neg _, #[_, _, x] =>
    match x.getAppFn, x.getAppArgs with
    | .const ``OfNat.ofNat _, #[ty, .lit (.natVal n), _] => some (-n, ty)
    | _, _ => none
  | _, _ => none

/-- The source of a closed term `toExpr` builds from constructors, string and number literals: every constant fully
qualified and applied to all its arguments (`@` when some are implicit), every number with its type, so that it
elaborates the same whatever the expected type. -/
partial def termSrc (env : Environment) (e : Expr) : Except String String := do
  if let some (n, ty) := numLit? e then
    return s!"({n} : {← termSrc env ty})"
  match e with
  | .lit (.strVal s) => return s.quote
  | .lit (.natVal n) => return toString n
  | _ =>
  match e.getAppFn with
  | .const n _ =>
    let args := e.getAppArgs
    let head := if hasImplicit env n args.size then s!"@{n}" else toString n
    if args.isEmpty then return head
    let srcs ← args.mapM (termSrc env)
    return s!"({head} {" ".intercalate srcs.toList})"
  | _ => throw s!"unexpected term {e}"

/-- The string literals of a term outside `ConstExpr.tpoff`: in Kraken's syntax, the labels it names. -/
partial def labelsIn (e : Expr) : Array String :=
  match e with
  | .lit (.strVal s) => #[s]
  | _ => if e.isAppOf ``ConstExpr.tpoff then #[] else e.getAppArgs.foldl (fun acc a => acc ++ labelsIn a) #[]

/-- The thread-local symbols a term names (`ConstExpr.tpoff`). -/
partial def tpoffsIn (e : Expr) : Array String :=
  if e.isAppOf ``ConstExpr.tpoff then
    e.getAppArgs.filterMap fun | .lit (.strVal s) => some s | _ => none
  else e.getAppArgs.foldl (fun acc a => acc ++ tpoffsIn a) #[]

/-- The source of a directive. -/
def directiveSrc (env : Environment) : Directive → Except String String
  | .label l => pure s!"@Kraken.Directive.label Instr ConstExpr {l.quote}"
  | .instr i => return s!"@Kraken.Directive.instr Instr ConstExpr {← termSrc env (toExpr i)}"
  | .byteArray bs =>
    let elems := bs.toList.map fun b => s!"({b} : UInt8)"
    pure s!"@Kraken.Directive.byteArray Instr ConstExpr (ByteArray.mk #[{", ".intercalate elems}])"
  | .word n e => return s!"@Kraken.Directive.word Instr ConstExpr ({n} : Nat) {← termSrc env (toExpr e)}"

/-- The labels a directive refers to, thread-local symbols aside. -/
def referencedLabels : Directive → Array String
  | .instr i => labelsIn (toExpr i)
  | .word _ e => labelsIn (toExpr e)
  | _ => #[]

/-- The thread-local symbols a directive refers to. -/
def referencedTpoffs : Directive → Array String
  | .instr i => tpoffsIn (toExpr i)
  | .word _ e => tpoffsIn (toExpr e)
  | _ => #[]

end

end X86.Ingest
