import LeanVM.Guest.Program
import LeanVM.Dsl.Program
import LeanVM.Generated
import LeanVM.Core.Interp
import LeanVM.Core.Renumber
import LeanVM.Guest.PackHash

/-!
# `guest-core`: the guest's core IR as data

`lake exe guest-core` elaborates the guest (`Dsl.Program.assemble` of the program list
`LeanVM.Guest.Program.program`: the calls by index, `FnId`, the compiler's order), renumbers
each function's values (`Fn.renumber`: value `n` is `V.n n = ⟨[], 0, n⟩`, written `.n n`) and writes
each function, keyed by its stable name (below), as `Fn.<key>.core`, its body `Fn.<key>.core.body`;
the definitions a long body is split into live in the namespace `Fn.<key>.core`, named by position:
`c3` is chunk 3 of the body, `s40_a3` arm 3 of statement 40 (`_t`, `_e` the branches of an `if`),
`s40_a3_c0` a chunk of that arm. The functions sit in packs (`packCount`): function `key` in
`LeanVM/Guest/Pack/P{packOf packCount key}/Core.lean`, or, when long, in its own
`LeanVM/Guest/Pack/<key>/Core.lean`, continued in `Core1.lean`, `Core2.lean`, … beside it. The glue
`LeanVM/Guest/Data/Core.lean` lists the functions in the compiler's order (`coreFunctions`) and
keeps `Data.core{j}` and `Data.core{j}.body` as abbreviations of function `j`. It also writes the guest's
constants as data, `LeanVM/Guest/Data/Consts.lean` (`Data.const_NAME`, `Data.arr_NAME`, from
`Guest/Program/Config.lean`: what the proofs and the generators in `scripts/` read). `lake exe guest-core --check`
writes nothing and fails when the files differ; `lake exe guest-core --values f` prints the elaboration's
name of each value of the function `f`, `--show f` the function, renumbered, `--dump FILE` every function so into
`FILE`, and `--names` every function's value names and its top-level statements by the first value each names
(`scripts/val-names`). Run it from `lean_vm`.
-/

open LeanVM.Parameters LeanVM.Core LeanVM.Guest

namespace GuestCore

/-- A definition is split once its text is longer than this. -/
def maxDef : Nat := 24000

/-- A statement's nested blocks get definitions of their own once longer than this together. -/
def maxNested : Nat := 6000

/-- A file is closed once longer than this. -/
def maxFile : Nat := 750000

def dataDir : System.FilePath := "LeanVM/Guest/Data"

def fnDir : System.FilePath := "LeanVM/Guest/Fn"

def packDir : System.FilePath := "LeanVM/Guest/Pack"

/-! ## Values -/

def pSeg : Seg → String
  | .s i => s!".s {i}"
  | .u j => s!".u {j}"
  | .t => ".t"
  | .e => ".e"
  | .a j => s!".a {j}"
  | .i f k => s!".i {f.quote} {k}"

/-- A value in a list. -/
def pItem (v : V) : String :=
  if v.path.isEmpty && v.tag == 0 then s!".n {v.idx}"
  else s!"⟨[{", ".intercalate (v.path.map pSeg)}], {v.tag}, {v.idx}⟩"

/-- A value as an argument. -/
def pV (v : V) : String :=
  if v.path.isEmpty && v.tag == 0 then s!"(.n {v.idx})" else pItem v

/-- Lean's list literal elaborates a list of 32 or more through `have`s: such a list is written
with `::`, its term then plain constructors. -/
def shortList : Nat := 32

def pList (items : List String) : String :=
  if items.length < shortList then s!"[{", ".intercalate items}]"
  else s!"({" :: ".intercalate items} :: [])"

def pVs (vs : List V) : String := pList (vs.map pItem)

def pStrs (ss : List String) : String := pList (ss.map String.quote)

/-- A word, its top limb left to `word`'s default when zero. -/
def pE (x : E) : String :=
  let (c0, c1, c2) := limbsOf x
  if c2 = 0 then s!"(word {c0} {c1})" else s!"(word {c0} {c1} {c2})"

def pDest : Dest → String
  | .stack cs => s!"(.stack {pVs cs})"
  | .heap p off len => s!"(.heap {pV p} {off} {len})"

def pHint : Hint → String
  | .witness s d => s!"(.witness {s.quote} {pDest d})"
  | .bits v st n d => s!"(.bits {pV v} {st} {n} {pDest d})"
  | .bitsExp v n d => s!"(.bitsExp {pV v} {n} {pDest d})"
  | .digitsExp v nb nd db st sc d =>
      let psc := match sc with
        | some c => s!"(some {pV c})"
        | none => "none"
      s!"(.digitsExp {pV v} {nb} {nd} {db} {st} {psc} {pDest d})"
  | .windowsExp v st w n d => s!"(.windowsExp {pV v} {st} {w} {n} {pDest d})"
  | .limbs v d => s!"(.limbs {pV v} {pVs d})"
  | .log2Ceil b n fl dst => s!"(.log2Ceil {pDest b} {n} {fl} {pV dst})"
  | .inverse x d => s!"(.inverse {pV x} {pV d})"
  | .alloc d n => s!"(.alloc {pV d} {n})"
  | .allocDyn d s => s!"(.allocDyn {pV d} {pV s})"

def pAtom : Atom → String
  | .const d k => s!".const {pV d} {pE k}"
  | .add d a b => s!".add {pV d} {pV a} {pV b}"
  | .mul d a b => s!".mul {pV d} {pV a} {pV b}"
  | .copy d s => s!".copy {pV d} {pV s}"
  | .load d p off => s!".load {pV d} {pV p} {off}"
  | .assertEq a b => s!".assertEq {pV a} {pV b}"
  | .assertNe x inv p => s!".assertNe {pV x} {pV inv} {pV p}"
  | .rangeCheck x y t1 t2 k => s!".rangeCheck {pV x} {pV y} {pV t1} {pV t2} {pV k}"
  | .assertInK a b => s!".assertInK {pV a} {pV b}"
  | .keccak ins outs f => s!".keccak {pVs ins} {pVs outs} {keccakFlagsTerm f}"
  | .frameAddr p run => s!".frameAddr {pV p} {pVs run}"
  | .hint h => s!".hint {pHint h}"
  | .touch t p => s!".touch {pV t} {pV p}"

/-! ## Blocks

A term is a list of lines. -/

abbrev Lines := List String

def len (ls : Lines) : Nat := ls.foldl (fun n l => n + l.length + 1) 0

def indent (ls : Lines) : Lines := ls.map ("  " ++ ·)

/-- `a b`, the first line of `b` after the last of `a`. -/
def hjoin (a b : Lines) : Lines :=
  match a.getLast?, b with
  | none, _ => b
  | _, [] => a
  | some l, b0 :: bs => a.dropLast ++ ((l ++ " " ++ b0) :: bs)

def suffix (ls : Lines) (s : String) : Lines :=
  match ls.getLast? with
  | none => [s]
  | some l => ls.dropLast ++ [l ++ s]

/-- A list, one item per line. -/
def listLit (items : List Lines) : Lines :=
  match items with
  | [] => ["[]"]
  | _ =>
      let n := items.length
      if n < shortList then
        let body := (items.zipIdx.map fun (it, k) => if k + 1 = n then it else suffix it ",").flatten
        "[" :: suffix (indent body) "]"
      else "(" :: indent ((items.map (suffix · " ::")).flatten ++ ["[])"])

/-- A definition in a function's namespace, and the definitions of the function it refers to. -/
structure Def where
  doc : String
  name : String
  ty : String
  term : Lines
  refs : List String := []

/-- The mark of a definition's value, built as a data literal (`Guest/DataLit.lean`). The files'
split points are measured without it. -/
def dataMark : String := "data% "

/-- The text of `d`, its value marked `mark`. -/
def Def.text (d : Def) (mark := dataMark) : String :=
  let t := match d.term with
    | l :: ls => s!"noncomputable def {d.name} : {d.ty} := {mark}{l}" :: ls
    | [] => []
  s!"/-- {d.doc} -/\n" ++ "\n".intercalate t ++ "\n"

def Def.size (d : Def) : Nat := (d.text "").length

structure Ctx where
  /-- The function's stable name, for the documentation. -/
  fnName : String
  /-- The compiler's names, by index (`FnId`, from `1`): a callee is laid out under its name, quoted, and written as
  its index (`toIds`), so that an index does not move the definitions' split points. -/
  names : Array String

abbrev M := ReaderT Ctx (StateM (Array Def))

def define (doc name : String) (term : Lines) : M Unit := do
  let fnName := (← read).fnName
  modify (·.push { doc := s!"`{fnName}`: {doc}.", name, ty := "List Core.Stmt", term })

/-- The definitions `m` emits, apart. -/
def captured {α : Type} (m : M α) : M (α × Array Def) := do
  let saved ← get
  set (#[] : Array Def)
  let r ← m
  let ds ← get
  set saved
  return (r, ds)

def child (n x : String) : String := if n.isEmpty then x else s!"{n}_{x}"

/-- A callee as laid out: its name, quoted (`Ctx.names`). -/
def callee (f : FnId) : M String := return ((← read).names.getD (f - 1) "").quote

mutual
/-- The block named `n` (the body is `""`): its list literal, or its chunks joined by `Core.flatR` once too
long. -/
partial def pBlock (n : String) (b : List Stmt) : M Lines := do
  let items ← b.zipIdx.mapM fun (s, i) => captured (pStmt n i s)
  if len (listLit (items.map (·.1))) ≤ maxDef then
    for (_, ds) in items do modify (· ++ ds)
    return listLit (items.map (·.1))
  let mut chunks : Array (Nat × Array (Lines × Array Def)) := #[]
  let mut cur : Array (Lines × Array Def) := #[]
  let mut size := 0
  let mut start := 0
  for (it, i) in items.zipIdx do
    if size + len it.1 > maxDef && !cur.isEmpty then
      chunks := chunks.push (start, cur)
      cur := #[]
      size := 0
      start := i
    cur := cur.push it
    size := size + len it.1
  chunks := chunks.push (start, cur)
  let mut names := #[]
  for ((st, c), k) in chunks.toList.zipIdx do
    for (_, ds) in c do modify (· ++ ds)
    let name := child n s!"c{k}"
    define s!"statements {st} to {st + c.size - 1} of {if n.isEmpty then "the body" else n}"
      name (listLit (c.toList.map (·.1)))
    names := names.push name
  let t := "Core.flatR [" ++ ", ".intercalate names.toList ++ "]"
  -- a nested block is an argument of its `ite` or `match`
  return [if n.isEmpty then t else "(" ++ t ++ ")"]

/-- Nested blocks, defined apart when they are long together. -/
partial def pNested (bs : List (String × List Stmt)) : M (List Lines) := do
  let ts ← bs.mapM fun (m, b) => captured (pBlock m b)
  if (ts.map (len ·.1)).sum ≤ maxNested then
    for (_, ds) in ts do modify (· ++ ds)
    return ts.map (·.1)
  (bs.zip ts).mapM fun ((m, _), (t, ds)) => do
    modify (· ++ ds)
    define s!"block {m}" m t
    return [m]

/-- Statement `i` of the block `n`. -/
partial def pStmt (n : String) (i : Nat) : Stmt → M Lines
  | .atom a => return [s!".atom ({pAtom a})"]
  | .ite c z e => do
      let ts ← pNested [(child n s!"s{i}_t", z), (child n s!"s{i}_e", e)]
      return ts.foldl hjoin [s!".ite {pV c}"]
  | .match_ x arms => do
      let ts ← pNested (arms.zipIdx.map fun (a, k) => (child n s!"s{i}_a{k}", a))
      return hjoin [s!".match_ {pV x}"] (listLit ts)
  | .call f args rets => do
      return [s!".call {← callee f} {pVs args} {pVs rets}"]
  | .callIf c f args => do
      return [s!".callIf {pV c} {← callee f} {pVs args}"]
  | .dispatch x fs args rets => do
      return [s!".dispatch {pV x} {pList (← fs.mapM callee)} {pVs args} {pVs rets}"]
  | .ret vs => return [s!".ret {pVs vs}"]
end

/-- The identifiers of a text. -/
def tokens (s : String) : List String :=
  let (acc, cur) := s.toList.foldl (fun (acc, cur) c =>
    if c.isAlphanum || c == '_' then (acc, cur.push c)
    else (if cur.isEmpty then acc else acc.push cur, "")) ((#[] : Array String), "")
  (if cur.isEmpty then acc else acc.push cur).toList

/-- A function: the definitions of its body (the body last), and its own definition, which
sits outside its namespace. -/
structure FnDefs where
  name : String
  body : List Def
  fn : String

/-- The definitions of `f`, renumbered, of stable name `key`. -/
def pFn (names : Array String) (key : String) (f : Fn) : FnDefs :=
  let f := f.renumber
  let (body, defs) := ((pBlock "" f.body).run { fnName := key, names }).run #[]
  let defs := defs.push
    { doc := s!"`{key}`: the body.", name := "body", ty := "List Core.Stmt", term := body }
  let names : Std.HashSet String := defs.foldl (·.insert ·.name) {}
  let withRefs (d : Def) : Def :=
    { d with refs := ((tokens (String.join d.term)).filter fun t =>
        names.contains t && t != d.name).eraseDups }
  let fn := s!"/-- `{key}`. -/
noncomputable def core : Core.Fn where
  id := {f.id}
  params := {pVs f.params}
  body := core.body
"
  { name := "core", body := defs.toList.map withRefs, fn }

/-! ## Files -/

def header (mod what : String) : String :=
  s!"/-
  LeanVM.Guest.{mod}

  Generated by `lake exe guest-core` (Proofs/lean_vm/cli/GuestCore.lean); do not edit.
  {what}
-/

module

"

/-- A file: the files it imports, and its parts, each a definition in a function's namespace
or (`""`) a function's own definition. -/
structure File where
  imports : List Nat := []
  parts : Array (String × String) := #[]
  size : Nat := 0
  deriving Inhabited

/-- Consecutive parts of one namespace, in one block. -/
def blocks (parts : List (String × String)) : List String :=
  let groups := parts.splitBy (·.1 == ·.1)
  groups.map fun g =>
    let ns := g.head!.1
    let body := "\n".intercalate (g.map (·.2))
    if ns.isEmpty then body else s!"namespace {ns}\n\n{body}\nend {ns}\n"

/-- The module of a function's file `i` of `n`: the last, holding the function, `Core`, the
others `Core{i + 1}`. -/
def fnFileName (n i : Nat) : String := if i + 1 = n then "Core" else s!"Core{i + 1}"

/-- File `i` of the `n` files of the function of stable name `key`. -/
def File.text (key : String) (n i : Nat) (f : File) : String :=
  header s!"Pack.{key}.{fnFileName n i}" s!"The core IR of `{key}`." ++
  "public import LeanVM.Core.Renumber\nmeta import LeanVM.Guest.DataLit\n" ++
  String.join (f.imports.map fun k => s!"public import LeanVM.Guest.Pack.{key}.{fnFileName n k}\n") ++ s!"
namespace LeanVM.Guest.Fn.«{key}»

open LeanVM.Core LeanVM.Guest

set_option maxRecDepth 20000

@[expose] public section

" ++ "\n".intercalate (blocks f.parts.toList) ++ s!"
end
end LeanVM.Guest.Fn.«{key}»
"

/-- A long function's definitions by level, a block coming after the blocks it refers to; a file
holds one level, so the files of a level import only the levels below. -/
def ordered (f : FnDefs) : List (List Def) := Id.run do
  let mut lvl : Std.HashMap String Nat := {}
  for d in f.body do
    lvl := lvl.insert d.name ((d.refs.filterMap fun r => (lvl.get? r).map (· + 1)).foldl max 0)
  let top := f.body.foldl (fun m d => max m (lvl.getD d.name 0)) 0
  return (List.range (top + 1)).map fun l => f.body.filter (lvl.getD ·.name 0 == l)

/-- Pack the functions into files in order, a file closed once longer than `maxFile`, a function
that fits kept in one file; a file imports those holding the definitions it refers to. The
functions after one split over files start a file of their own, which so imports none of them. -/
def pack (fns : List FnDefs) : Array File := Id.run do
  let mut files : Array File := #[{}]
  let mut split := false
  for f in fns do
    let whole := f.body.foldl (· + ·.size) 0 + f.fn.length
    let groups := if whole ≤ maxFile then [f.body] else ordered f
    if (split || files.back!.size + whole > maxFile) && files.back!.size > 0 then
      files := files.push {}
    split := whole > maxFile
    let mut loc : Std.HashMap String Nat := {}
    for g in groups do
      if whole > maxFile && files.back!.size > 0 then files := files.push {}
      for d in g do
        if files.back!.size + d.size > maxFile && files.back!.size > 0 then files := files.push {}
        let i := files.size - 1
        let imps := (d.refs.filterMap loc.get?).filter (· != i)
        files := files.modify i fun fl => { fl with
          imports := fl.imports ++ (imps.filter (!fl.imports.contains ·)).eraseDups,
          parts := fl.parts.push (f.name, d.text), size := fl.size + d.size }
        loc := loc.insert d.name i
    let i := files.size - 1
    let imps := ((loc.get? "body").toList).filter (· != i)
    files := files.modify i fun fl => { fl with
      imports := fl.imports ++ (imps.filter (!fl.imports.contains ·)).eraseDups,
      parts := fl.parts.push ("", f.fn), size := fl.size + f.fn.length }
  return files.map fun fl => { fl with imports := fl.imports.mergeSort }

/-- The glue: every function's module, the functions in the compiler's order, and function `j` as
`Data.core{j}`, its body `Data.core{j}.body`. -/
def indexFile (keys : List String) (mods : List String) : String :=
  let imports := mods.map fun m => s!"public import LeanVM.Guest.{m}\n"
  let refs := keys.map fun k => s!"Fn.«{k}».core"
  let rows := (List.range ((keys.length + 7) / 8)).map fun r =>
    "  " ++ " ".intercalate (((refs.drop (8 * r)).take 8).map (· ++ " ::"))
  let compat := keys.zipIdx.map fun (k, j) =>
    s!"noncomputable abbrev core{j} : Core.Fn := Fn.«{k}».core\n" ++
    s!"noncomputable abbrev core{j}.body : List Core.Stmt := Fn.«{k}».core.body\n"
  header "Data.Core" "The core IR of the aggregation guest, `Dsl.Program.assemble LeanVM.Guest.Program.program`." ++
  String.join imports ++ "
namespace LeanVM.Guest.Data

open LeanVM.Core LeanVM.Guest

set_option maxRecDepth 20000

@[expose] public section

/-- The core functions, in the compiler's order: `main` first. -/
noncomputable def coreFunctions : List Core.Fn :=
" ++ "\n".intercalate rows ++ " []

/-! Function `j` by its index, for the modules that name it so. -/

" ++ String.join compat ++ "
end
end LeanVM.Guest.Data
"

/-! ## Stable names

A proof names a core function by its name, not by its index, which an added function shifts; a
loop helper (`__loop{k}_f`, the `k`-th loop the compiler lowers in `f`) by its caller and its
place among the caller's loops: `{caller}_loop{k}`, the `k`-th loop the caller's body names. -/

/-- The functions a block names, in order. -/
partial def callees (names : Array String) : List Stmt → List String
  | [] => []
  | s :: ss =>
    let name := fun (f : FnId) => names.getD (f - 1) ""
    let here := match s with
      | .call f _ _ => [name f]
      | .callIf _ f _ => [name f]
      | .dispatch _ fs _ _ => fs.map name
      | .ite _ z e => callees names z ++ callees names e
      | .match_ _ arms => arms.flatMap (callees names)
      | .atom _ | .ret _ => []
    here ++ callees names ss

def isLoop (name : String) : Bool := name.startsWith "__loop"

/-- Each function's stable name: its own, a loop's from its first caller (`{caller}_loop{k}`); `names` the
functions' names by index (`FnId`, from `1`). -/
partial def stableNames (names : Array String) (P : Program) : Array String := Id.run do
  -- a loop's first caller other than itself, and its place among that caller's loops
  let mut parent : Std.HashMap String (Nat × Nat) := {}
  for (f, j) in P.zipIdx do
    let me := names.getD j ""
    let loops := ((callees names f.body).filter fun g => isLoop g && g != me).eraseDups
    for (g, k) in loops.zipIdx do
      if !parent.contains g then parent := parent.insert g (j, k)
  let rec go (fuel j : Nat) : String :=
    match fuel, parent.get? (names.getD j "") with
    | fuel + 1, some (p, k) => if isLoop (names.getD j "") then s!"{go fuel p}_loop{k}" else names.getD j ""
    | _, _ => names.getD j ""
  return (List.range names.size).toArray.map (go names.size)

def namesFile (names : Array String) (P : Program) : String :=
  let st := stableNames names P
  let rows (f : String → Nat → String) : String :=
    String.join ((P.zipIdx.map fun (_, j) => f (st.getD j "") j))
  header "Data.Names" "The core functions by their stable names." ++ "public import LeanVM.Guest.Data.Core
public import LeanVM.Guest.Data.NameStrings

/-!
# The core functions by stable name

`F.«s»` is the core function of stable name `s` (`NameStrings`: `I.«s»` its index in `coreProgram`,
`N.«s»` its name): a function's own name, a loop helper's `{caller}_loop{k}` (the
`k`-th loop its first caller names). Proofs name functions so, through `fn% s`, `idx% s` and
`name% s` (`Guest/CoreRef.lean`), which elaborate to these values, and an added or removed
function changes no proof.
-/

namespace LeanVM.Guest.Data

@[expose] public section

namespace F
" ++ rows (fun s _ => s!"noncomputable abbrev «{s}» : Core.Fn := Fn.«{s}».core\n") ++ "end F

end
end LeanVM.Guest.Data
"

def nameStringsFile (names : Array String) (P : Program) : String :=
  let st := stableNames names P
  header "Data.NameStrings" "The core functions' names by their stable names." ++ "public import LeanVM.Guest.CoreRef

/-!
# The core functions' names by stable name

`N.«s»` is the name of the core function of stable name `s` (`Names`) and `I.«s»` its index in `coreProgram`
(`fn_idx% s` its `FnId`, one past it), without the core IR: what a module naming a callee imports. `loopIds` is the
set of the loop helpers' indices. `coreCount` is the number of core functions (`core_count%`).
-/

namespace LeanVM.Guest.Data

@[expose] public section

abbrev coreCount : Nat := " ++ toString P.length ++ "

/-- The loop helpers (`__loop…`), as a bit set over their indices (`FnId`): bit `f` set when function `f` is one. -/
abbrev loopIds : Nat := " ++ toString (((List.range P.length).filter (isLoop <| names.getD · "")).foldl (fun acc j => acc ||| (1 <<< (j + 1))) 0) ++ "

namespace N
" ++ String.join (P.zipIdx.map fun (_, j) => s!"abbrev «{st.getD j ""}» : String := {(names.getD j "").quote}\n") ++ "end N

namespace I
" ++ String.join (P.zipIdx.map fun (_, j) => s!"abbrev «{st.getD j ""}» : Nat := {j}\n") ++ "end I

end
end LeanVM.Guest.Data
"

/-! ## Packs -/

/-! **The layout's one choice**: the core IR's `packCount` packs (`PackHash.lean`), `Pack/P{i}/Core.lean`, function
`key` in pack `packOf packCount key` (shared with the other per-function
generators), so that an edit of one function rebuilds its pack only and an added, removed or
renumbered function moves no other; a function longer than `ownSize`, or split over files, is a
pack of its own, `Pack/<key>/Core.lean` (`Core1.lean`, … beside it). -/

/-- A function longer than this has a pack of its own. -/
def ownSize : Nat := 300000

/-- A pack's file: its functions, in the order of their stable names, each in its namespace. -/
def packText (i : Nat) (fs : List (String × String)) : String :=
  header s!"Pack.P{i}.Core" s!"The core IR of the functions of pack {i}." ++
  "public import LeanVM.Core.Renumber\nmeta import LeanVM.Guest.DataLit\n\n" ++
  "set_option maxRecDepth 20000\n" ++
  String.join (fs.map fun (key, body) => s!"
namespace LeanVM.Guest.Fn.«{key}»

open LeanVM.Core LeanVM.Guest

@[expose] public section

" ++ body ++ s!"
end
end LeanVM.Guest.Fn.«{key}»
")

/-- A text with each quoted callee name written as its index (`Ctx.names`): no other quoted word of the core IR (a
hint's stream) is a function's name. -/
def toIds (ids : Std.HashMap String Nat) (t : String) : String := Id.run do
  let parts := t.splitOn "\""
  let mut out := ""
  for (p, i) in parts.zipIdx do
    if i % 2 == 1 then
      out := out ++ match ids.get? p with
        | some j => toString j
        | none => "\"" ++ p ++ "\""
    else out := out ++ p
  return out

open Lean Elab Term in
/-- `config_consts%`: the guest's constants (`Guest/Program/Config.lean`, namespace `LeanVM.Guest.Program`) in
their source order, each `(NAME, value)`: a number `Sum.inl n`, an array `Sum.inr l` (a list of numbers as words
`(n, 0, 0)`). -/
elab "config_consts%" : term => do
  let env ← getEnv
  let some mod := env.getModuleIdx? `LeanVM.Guest.Program.Config
    | throwError "config_consts%: LeanVM.Guest.Program.Config is not imported"
  let nat := Lean.mkConst ``Nat
  let list (α : Lean.Expr) := Lean.mkApp (Lean.mkConst ``List [.zero]) α
  let prod (α β : Lean.Expr) := Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) α β
  let words := list (prod nat (prod nat nat))
  let nats := list nat
  let mut found : Array (Nat × Lean.Name × Nat) := #[]
  for (n, ci) in env.constants.map₁.toList do
    unless env.getModuleIdxFor? n == some mod && n.getPrefix == `LeanVM.Guest.Program && !n.isInternal do continue
    let some kind := if ci.type == nat then some 0 else if ci.type == words then some 1
      else if ci.type == nats then some 2 else none | continue
    let line := ((← Lean.findDeclarationRanges? n).map (·.range.pos.line)).getD 0
    found := found.push (line, n, kind)
  let items ← (found.qsort fun a b => a.1 < b.1).mapM fun (_, n, kind) => do
    let s := Lean.Syntax.mkStrLit n.getString!
    let id := Lean.mkCIdent n
    match kind with
    | 0 => `(term| ($s, Sum.inl $id))
    | 1 => `(term| ($s, Sum.inr $id))
    | _ => `(term| ($s, Sum.inr (($id).map (·, 0, 0))))
  elabTerm (← `(term| ([$items,*] : List (String × (Nat ⊕ List (Nat × Nat × Nat)))))) none

/-- The guest's constants (`Guest/Program/Config.lean`) as data, `Data/Consts.lean`: `Data.const_NAME` a number,
`Data.arr_NAME` an array, what the proofs and the generators in `scripts/` read. -/
def constsFile : String :=
  -- the source names of the constants whose Lean names differ (`V_CHAINS`: `V` would shadow `Core.V`)
  let source (n : String) : String := if n == "V_CHAINS" then "V" else n
  let cs : List (String × (Nat ⊕ List (Nat × Nat × Nat))) :=
    (config_consts% : List (String × (Nat ⊕ List (Nat × Nat × Nat)))).map fun (n, v) => (source n, v)
  let w (p : Nat × Nat × Nat) : String := s!"({p.1}, {p.2.1}, {p.2.2})"
  let nums := cs.filterMap fun
    | (n, .inl v) => some s!"/-- The global constant `{n}`. -/\ndef const_{n} : Nat := {v}\n\n"
    | _ => none
  let arrs := cs.filterMap fun
    | (n, .inr l) => some s!"/-- The constant array `{n}`. -/\ndef arr_{n} : List (Nat × Nat × Nat) :=\n  \
        {dataMark}[{", ".intercalate (l.map w)}]\n\n"
    | _ => none
  "/-
  LeanVM.Guest.Data.Consts

  Generated by `guest-core` (Proofs/lean_vm/cli/GuestCore.lean); do not edit. The aggregation guest's constants
  at the deployed placeholders.
-/

module

meta import LeanVM.Guest.DataLit

/-!
# The aggregation guest's constants

The guest's constants (`LeanVM.Guest.Program`, `Guest/Program/Config.lean`), `const_NAME`, at the deployed
placeholders (`Data/Placeholders.lean`, at the bytecode's log size `bytecodeLog`), and its constant arrays,
`arr_NAME`, as literals: what reads only constants does not see the guest's program.
-/

namespace LeanVM.Guest.Data

@[expose] public section

-- This changes how the module is compiled, not its terms.
set_option compiler.extract_closed false

/-- The log size of the bytecode the placeholders are computed for. -/
" ++ s!"def bytecodeLog : Nat := {LeanVM.Guest.Placeholders.bytecodeLog}\n\n" ++
  String.join nums ++ String.join arrs ++ "end\nend LeanVM.Guest.Data\n"

/-- The files, by path below `LeanVM/Guest`: the own packs', the packs', then the glue's and the constants'.
`names` are the functions' names by index (`FnId`, from `1`). -/
def files (names : Array String) (P : LeanVM.Core.Program) : List (String × String) :=
  let st := stableNames names P
  let keys := (List.range P.length).map fun j => st.getD j ""
  let defs := (P.zip keys).map fun (f, key) => (key, pack [pFn names key f])
  let text (fs : Array File) : String := "\n".intercalate (blocks fs[0]!.parts.toList)
  let own (fs : Array File) : Bool :=
    fs.size > 1 || ((text fs).replace dataMark "").length > ownSize
  let ownFiles := defs.flatMap fun (key, fs) =>
    if own fs then fs.toList.zipIdx.map fun (fl, i) =>
      (s!"Pack/{key}/{fnFileName fs.size i}.lean", fl.text key fs.size i)
    else []
  let packed := (defs.filter fun (_, fs) => !own fs).map fun (k, fs) => (packOf packCount k, k, text fs)
  let packFiles := (List.range packCount).filterMap fun i =>
    let fs := ((packed.filter (·.1 == i)).map (·.2)).mergeSort fun a b => a.1 ≤ b.1
    if fs.isEmpty then none else some (s!"Pack/P{i}/Core.lean", packText i fs)
  let mods := (defs.map fun (k, fs) =>
    if own fs then s!"Pack.{k}.Core" else s!"Pack.P{packOf packCount k}.Core").eraseDups
  let ids := Std.HashMap.ofList (names.toList.zipIdx.map fun (n, i) => (n, i + 1))
  (ownFiles ++ packFiles).map (fun (path, t) => (path, toIds ids t)) ++ [("Data/Core.lean", indexFile keys mods),
    ("Data/Names.lean", namesFile names P), ("Data/NameStrings.lean", nameStringsFile names P),
    ("Data/Consts.lean", constsFile)]

/-- The generated files on disk, by path below `LeanVM/Guest`: the old `Data/Core{k}` and
`Fn/<key>/Core*.lean`, and the packs' `Pack/*/Core*.lean`. -/
def existing : IO (List String) := do
  let numbered (pre n : String) : Bool :=
    let cs := n.toList
    cs.take pre.length == pre.toList && cs.reverse.take 5 == ".lean".toList.reverse &&
      ((cs.drop pre.length).take (cs.length - pre.length - 5)).all Char.isDigit
  let isCore (n : String) : Bool := numbered "Core" n
  let data := ((← dataDir.readDir).toList.map (·.fileName)).filter fun n => isCore n && n != "Core.lean"
  let mut fns : List String := []
  for (dir, top) in [(fnDir, "Fn"), (packDir, "Pack")] do
    if ← dir.isDir then
      for d in ← dir.readDir do
        if ← d.path.isDir then
          for e in ← d.path.readDir do
            if isCore e.fileName then fns := s!"{top}/{d.fileName}/{e.fileName}" :: fns
  return data.map ("Data/" ++ ·) ++ fns

/-! ## Value names

The guest written in Lean names its values by their elaboration (`#t[k]`, the `t`-th allocation's
`k`-th cell); the proofs cite the names the zkDSL guest gave them, its source names and expansion
paths (`val% f "acc"`). `scripts/val-names/names.tsv` keeps those names for the functions the
proofs cite whose core IR equals the zkDSL guest's (`scripts/val-names/freeze.py`), each function
with the hash of its renumbered text (`--dump`): a line `key h hash`, then `key kind i name` per
name, tab-separated. A function whose text has another hash has changed, and `--names` gives it the
elaboration's names. -/

def namesTsv : System.FilePath := "scripts/val-names/names.tsv"

/-- The recorded names by stable name: the hash of the function's text, and its rows. -/
def namesTable (p : System.FilePath) : IO (Std.HashMap String (UInt64 × Array String)) := do
  unless ← p.pathExists do return {}
  let mut t : Std.HashMap String (UInt64 × Array String) := {}
  for line in (← IO.FS.readFile p).splitOn "\n" do
    match line.splitOn "\t" with
    | [key, "h", h] => t := t.insert key (h.toNat!.toUInt64, #[])
    | key :: rest@(_ :: _ :: _ :: []) =>
        if let some (h, rows) := t[key]? then t := t.insert key (h, rows.push ("\t".intercalate rest))
    | _ => pure ()
  return t

end GuestCore

open GuestCore in
def main (args : List String) : IO UInt32 := do
  let E ← match LeanVM.Dsl.Program.assemble LeanVM.Guest.Program.program with
    | .ok E => pure E
    | .error e => do IO.eprintln s!"the guest does not elaborate: {e}"; return 1
  let P : Program := E.map (·.1.core)
  let names : Array String := (E.map (·.1.name)).toArray
  -- the function of a name
  let byName (name : String) : Option Fn := names.toList.idxOf? name |>.bind (P[·]?)
  if let ["--values", name] := args then
    let some f := byName name | do IO.eprintln s!"no function {name}"; return 1
    for (v, n) in f.numbering.2.toList.zipIdx do
      IO.println s!"{n}: {Interp.showV v}"
    return 0
  if let ["--dump", out] := args then
    -- every function renumbered, after a line `## key name hash` (`hash` of its text), for
    -- comparing the elaboration's core IR with another's (`scripts/val-names/freeze.py`)
    let st := stableNames names P
    let text := String.join (P.zipIdx.map fun (f, j) =>
      let shown := Interp.showFn f.renumber
      s!"## {st.getD j ""} {names.getD j ""} {hash shown}\n{shown}\n")
    IO.FS.writeFile out text
    return 0
  if args == ["--names"] then
    -- each function's values by number (`v`) and its top-level statements by the first value each
    -- names first, the final `ret` as `ret` (`s`), for `scripts/val-names`; a function whose text
    -- has the hash `scripts/val-names/names.tsv` records gets that file's names instead (`n`,
    -- source names, and the `v` and `s` names the proofs cite)
    let st := stableNames names P
    let table ← namesTable namesTsv
    for (f, j) in P.zipIdx do
      let key := st.getD j ""
      if let some (h, rows) := table[key]? then
        if h == hash (Interp.showFn f.renumber) then
          for r in rows do IO.println s!"{key}\t{r}"
          continue
      let (_, t) := f.numbering
      for (v, i) in t.toList.zipIdx do
        IO.println s!"{key}\tv\t{i}\t{(Interp.showV v).drop 1}"
      let mut seen : Std.HashSet V := f.params.foldl (·.insert ·) {}
      for (s, i) in f.body.zipIdx do
        let new := (Stmt.vals s).filter (!seen.contains ·)
        if let some v := new.head? then IO.println s!"{key}\ts\t{i}\t{(Interp.showV v).drop 1}"
        -- the final `ret`, by that name
        else if let .ret _ := s then
          if i + 1 == f.body.length then IO.println s!"{key}\ts\t{i}\tret"
        seen := (Stmt.vals s).foldl (·.insert ·) seen
    return 0
  if let ["--show", name] := args then
    let some f := byName name | do IO.eprintln s!"no function {name}"; return 1
    IO.println (Interp.showFn f.renumber)
    return 0
  let check := args == ["--check"]
  unless args.isEmpty || check do
    IO.eprintln "usage: guest-core [--check | --values FUNCTION | --show FUNCTION | --dump FILE | --names]"
    return 2
  unless ← dataDir.isDir do
    IO.eprintln s!"{dataDir} not found: run from lean_vm"
    return 2
  let guest : System.FilePath := "LeanVM/Guest"
  let fs := (files names P).map fun (n, t) => (n, LeanVM.Generated.mark t)
  let fnames := fs.map (·.1)
  let stale := (← existing).filter (!fnames.contains ·)
  let mut bad := false
  for (n, text) in fs do
    let path := guest / n
    let old ← if ← path.pathExists then IO.FS.readFile path else pure ""
    if old != text then
      if check then
        IO.eprintln s!"{path} is stale"
        bad := true
      else
        if let some dir := path.parent then IO.FS.createDirAll dir
        IO.FS.writeFile path text
  for n in stale do
    if check then
      IO.eprintln s!"{guest / n} is not generated"
      bad := true
    else
      IO.FS.removeFile (guest / n)
  if bad then
    IO.eprintln "regenerate with `lake exe guest-core`"
    return 1
  unless check do
    IO.println s!"{P.length} functions in {fs.length - 4} files"
  return 0
