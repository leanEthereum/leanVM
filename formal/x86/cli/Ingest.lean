module


public import X86.Ingest

/-!
# `lake exe ingest ASM [OUT]`

Writes the program of the assembly `ASM` (`target/fv/fv_entry.s`, which `formal/x86/build.sh` writes) under `OUT`
(default `.`, from `formal/x86`), as `X86.Ingest` says: `X86/Code/F/<Fn>.lean` per function (its blocks `b<k>`, one
starting at each label and after each branch, call or return, and `code`; each block's offset `b<k>Offset` with
`b<k>_end`, `b<k>_in_code`, and each label's index, `<label>_at`, checked by the kernel), `X86/Code/Data.lean` (the data) and
`X86/Code.lean` (`prog`, the whole program, and `pieces`, which `print-code` lays out in sections). A function's Lean
name is its demangled path's last two segments, generic arguments dropped, numbered in the assembly's order where two
agree. A function the proofs assume, or one of the C library's the program calls (`external`), is its label and a
trap; `print-code` leaves the C library's undefined.
-/

open Lean X86.Ingest

/-- The C library's functions the program may call, through the PLT: the allocator. -/
def external : List String := ["malloc", "calloc", "realloc", "free", "posix_memalign"]

/-- Data written as a computation (`X86.Tables`), by the end of its symbol: the label, then these bytes. -/
def computed : List (String × String) :=
  [("3isa7program5G_LOW", "X86.Tables.gLow"), ("3isa7program6G_HIGH", "X86.Tables.gHigh")]

/-- Most directives in one definition of data: a long list literal of large directives exceeds the elaborator's
recursion depth. -/
def dataChunk : Nat := 8

/-- Demangled names, by `c++filt`. -/
def demangle (syms : Array String) : IO (Array String) := do
  let child ← IO.Process.spawn { cmd := "c++filt", stdin := .piped, stdout := .piped }
  let (stdin, child) ← child.takeStdin
  stdin.putStr ("\n".intercalate syms.toList ++ "\n")
  stdin.flush
  let out ← child.stdout.readToEnd
  let _ ← child.wait
  return ((out.splitOn "\n").toArray.extract 0 syms.size)

/-- A demangled path without generic arguments, crate disambiguators and hash. -/
def plainPath (d : String) : String := Id.run do
  let mut out := ""
  let mut depth := 0
  for c in d.toList do
    if c == '<' || c == '[' then depth := depth + 1
    else if c == '>' || c == ']' then depth := depth - 1
    else if depth == 0 then out := out.push c
  return out

/-- An identifier from the last two segments of a path. -/
def shortOf (d : String) : String :=
  let segs := (plainPath d).splitOn "::" |>.filter (!·.isEmpty)
  let tail := segs.drop (segs.length - 2)
  let raw := "_".intercalate tail
  let cs := raw.toList.map fun c => if c.isAlphanum then c else '_'
  let s := String.ofList cs
  let s := (s.splitOn "_").filter (!·.isEmpty) |> "_".intercalate
  let s := if s.isEmpty then "fn" else s
  if s.front.isDigit then "f" ++ s else s.capitalize

/-- The lines of a function's text, local labels renamed (`.LBB<n>_` to `.L<Fn>_` by `rename`, a function's index to
its name): instructions, labels, and `.p2align` as Kraken's `.align`. -/
def cleanLines (f : AsmFn) (rename : String → String) : Except String (Array String) := do
  let mut kept : Array String := #[]
  for raw in f.lines do
    let l := (trimStr (stripComment "#" raw)).replace "\t" " "
    if l.isEmpty then continue
    if l.startsWith "." && labelOf? l == none then
      let (d, arg) := splitDirective l
      if d == ".p2align" then
        let some k := (trimStr (stripComment "," arg)).toNat? | throw s!"{f.name}: {l}"
        kept := kept.push s!".align {2 ^ k}"
      else if !(d.startsWith ".cfi_" || d == ".loc" || d == ".file") then
        throw s!"{f.name}: unexpected directive {l}"
      continue
    -- A call through the PLT is a call: the linker resolves the symbol, which `link_check.py` checks. A string
    -- instruction's operands, which rustc prints, are implicit in Kraken's (the same encoding).
    let l := (l.replace "@PLT" "").trimAscii.toString
    let words := (l.splitOn " ").filter (!·.isEmpty)
    let l := match words with
      | "rep" :: op :: _ :: _ => if op.startsWith "movs" || op.startsWith "stos" then s!"rep {op}" else l
      | _ => l
    kept := kept.push l
  let defined := kept.filterMap labelOf? |>.filter (·.startsWith ".L")
  let referenced := kept.filter (labelOf? · == none) |>.flatMap localTokens
  let mut drop : Std.HashSet String := {}
  for l in defined do
    if l.startsWith ".LBB" then pure ()
    else if l.startsWith ".Ltmp" || l.startsWith ".Lfunc_begin" then
      if referenced.contains l then throw s!"{f.name}: refers to {l}"
      drop := drop.insert l
    else throw s!"{f.name}: unexpected local label {l}"
  return (kept.filter fun l => match labelOf? l with
    | some lab => !drop.contains lab
    | none => true).map (mapLocalTokens rename)

/-- `.LBB<n>_<b>` as `.L<Fn>_<b>`, `Fn` function `n`'s name. -/
def renameWith (names : Std.HashMap Nat String) (t : String) : String :=
  if t.startsWith ".LBB" then
    match ((t.drop 4).toString).splitOn "_" with
    | [n, b] => match n.toNat? >>= names.get? with
      | some short => s!".L{short}_{b}"
      | none => t
    | _ => t
  else t

/-- An ingested function: its symbol, Lean name, demangled name and directives with their assembly. -/
structure Fn where
  sym : String
  short : String
  demangled : String
  lines : Array String
  prog : Array Directive

/-- The first directive of each basic block. -/
def blockStarts (prog : Array Directive) : Array Nat := Id.run do
  let mut starts := #[0]
  let mut hasInstr := false
  for h : k in [0:prog.size] do
    match prog[k] with
    | .label _ =>
      if hasInstr then
        starts := starts.push k
        hasInstr := false
    | .instr i =>
      hasInstr := true
      let ends := match i with
        | .regular _ _ (.jcc _ _) | .regular _ _ (.jmp _) | .regular _ _ (.call _) | .regular _ _ .ret => true
        | _ => false
      if ends && k + 1 < prog.size then
        starts := starts.push (k + 1)
        hasInstr := false
    | _ => hasInstr := true
  return starts

def header (doc : String) (imports : List String) : String :=
  "module\n\n" ++ String.join (imports.map (s!"public import {·}\n")) ++ s!"\n/-!\n{doc}\n-/\n\n"

/-- A list literal of directives, one per line with its assembly as a comment. -/
def listSrc (items : Array (String × String)) : String := Id.run do
  if items.isEmpty then return "[]"
  let mut out := "[\n"
  for h : k in [0:items.size] do
    let (src, asm) := items[k]
    let sep := if k + 1 < items.size then "," else ""
    let cmt := if asm.isEmpty then "" else s!"  -- {asm.replace "\t" " "}"
    out := out ++ s!"  {src}{sep}{cmt}\n"
  return out ++ "]"

/-- A trap: the label and `ud2`. -/
def trapSrc (l : String) : Array (String × String) :=
  #[(s!"@Kraken.Directive.label Instr ConstExpr {l.quote}", s!"{l}:"),
    ("@Kraken.Directive.byteArray Instr ConstExpr (ByteArray.mk #[(15 : UInt8), (11 : UInt8)])", "ud2")]

def writeFile (out : System.FilePath) (path : String) (text : String) : IO Unit := do
  let p := out / path
  if let some d := p.parent then IO.FS.createDirAll d
  IO.FS.writeFile p text

def run (asm : String) (out : System.FilePath) : IO Unit := do
  let ls := ((← IO.FS.readFile asm).splitOn "\n").toArray
  let fns ← IO.ofExcept (functions ls)
  let byName : Std.HashMap String AsmFn := fns.foldl (fun m f => m.insert f.name f) {}
  let data ← IO.ofExcept (dataItems ls)
  -- Lean names, unique, in the assembly's order.
  let demangled ← demangle (fns.map (·.name))
  let mut shorts : Std.HashMap String String := {}
  let mut taken : Std.HashMap String Nat := {}
  for (f, d) in fns.zip demangled do
    let s := shortOf d
    let k := taken.getD s 0
    taken := taken.insert s (k + 1)
    shorts := shorts.insert f.name (if k == 0 then s else s!"{s}_{k + 1}")
  let byIndex : Std.HashMap Nat String := fns.foldl (fun m f => m.insert f.index (shorts.getD f.name "")) {}
  let dem : Std.HashMap String String := (fns.zip demangled).foldl (fun m (f, d) => m.insert f.name d) {}
  -- Reachability from the entry.
  let mut todo := #["leanvm_fv_prove"]
  let mut parsed : Std.HashMap String Fn := {}
  let mut traps : Array String := #[]
  let mut dataRefs : Array String := #[]
  let mut failures : Array String := #[]
  let mut items : Array (DataItem × Array Datum) := #[]
  let mut i := 0
  -- One fixpoint: functions reach functions and data, data reaches data and functions (vtables).
  while !todo.isEmpty || i < dataRefs.size do
    if todo.isEmpty then
      let l := dataRefs[i]!
      i := i + 1
      let some item := data[l]? | throw <| IO.userError s!"no data {l}"
      let ds ← IO.ofExcept (parseData l item.body)
      for d in ds do
        if let .word _ src := d then
          for t in (src.splitOn " ").drop 1 do
            for tok in ((t.splitOn "+").head!.splitOn "-") do
              let tok := trimStr tok
              if tok.isEmpty || tok.front.isDigit then continue
              if data.contains tok then
                unless dataRefs.contains tok do dataRefs := dataRefs.push tok
              else if byName.contains tok || external.contains tok then todo := todo.push tok
              else if !tok.startsWith ".L" then throw <| IO.userError s!"{l}: data word names {tok}"
      items := items.push (item, ds)
      continue
    let name := todo.back!
    todo := todo.pop
    if parsed.contains name || traps.contains name then continue
    if isAssumed name || external.contains name then
      traps := traps.push name
      continue
    let some f := byName[name]? | throw <| IO.userError s!"no function {name}"
    let lines ← IO.ofExcept (cleanLines f (renameWith byIndex))
    let prog ← try Kraken.X64.Parser.parse ("\n".intercalate lines.toList)
      catch _ => do
        -- Line by line, to name every line Kraken cannot parse.
        let mut ds : List Directive := []
        for l in lines do
          try ds := ds ++ (← Kraken.X64.Parser.parse l)
          catch e => failures := failures.push s!"{name}: {l}: {e}"
        pure ds
    unless prog.length == lines.size || !failures.isEmpty do
      throw <| IO.userError s!"{name}: {prog.length} directives for {lines.size} lines"
    let prog := prog.toArray
    let localLabels := prog.filterMap fun | .label l => some l | _ => none
    for d in prog do
      for l in referencedLabels d do
        if localLabels.contains l then continue
        if byName.contains l || external.contains l then todo := todo.push l
        else if data.contains l then
          unless dataRefs.contains l do dataRefs := dataRefs.push l
        else throw <| IO.userError s!"{name}: unknown label {l}"
    parsed := parsed.insert name
      { sym := name, short := shorts.getD name "", demangled := dem.getD name "", lines, prog }
  unless failures.isEmpty do
    for f in failures do IO.eprintln f
    throw <| IO.userError s!"{failures.size} lines Kraken cannot parse"
  let core := fns.filterMap fun f => parsed[f.name]?
  items := items.qsort fun a b => a.1.pos < b.1.pos
  let env ← importModules #[{ module := `Kraken.X64.Syntax }] {}
  -- Functions.
  let mut fnMods : Array String := #[]
  for f in core do
    let srcs ← IO.ofExcept (f.prog.mapM (directiveSrc env))
    let starts := blockStarts f.prog
    let ends := (starts.toList.drop 1).toArray.push f.prog.size
    let mut body := ""
    for h : b in [0:starts.size] do
      let blk := (List.range (ends[b]! - starts[b]!)).toArray.map fun k =>
        (srcs[starts[b]! + k]!, f.lines[starts[b]! + k]!)
      body := body ++ s!"/-- Block {b}. -/\ndef b{b} : List Directive := {listSrc blk}\n\n"
    -- The suffixes of the list of blocks, named so that each block's position costs a constant.
    body := body ++ s!"/-- The blocks from {starts.size} on. -/\ndef bs{starts.size} : List (List Directive) := []\n\n"
    for b in (List.range starts.size).reverse do
      body := body ++ s!"/-- The blocks from {b} on. -/\ndef bs{b} : List (List Directive) := b{b} :: bs{b + 1}\n\n"
    let mod := s!"X86.Code.F.{f.short}"
    -- Where each block and label sits in `code`: offsets as literals, checked by the kernel block after block, so
    -- that the cost is linear in the function.
    let mut facts := ""
    for h : b in [0:starts.size] do
      facts := facts ++ s!"/-- Block {b}'s index in `code`. -/\nabbrev b{b}Offset : Nat := {starts[b]}\n\n"
    for h : b in [0:starts.size] do
      let next := if b + 1 < starts.size then s!"b{b + 1}Offset" else s!"{ends[b]!}"
      let drop := if b = 0 then "rfl" else s!"List.drop_succ_of (a := b{b - 1}) (t := bs{b}) b{b - 1}_drop"
      let sum := if b = 0 then "rfl" else
        s!"(List.sum_take_succ (List.getElem?_of_drop (a := b{b - 1}) b{b - 1}_drop) b{b - 1}_sum).trans b{b - 1}_end"
      facts := facts ++ s!"/-- Where block {b} ends. -/\ntheorem b{b}_end : b{b}Offset + b{b}.length = {next} := by decide +kernel\n\n" ++
        s!"theorem b{b}_drop : blocks.drop {b} = bs{b} :=\n  {drop}\n\n" ++
        s!"theorem b{b}_sum : ((blocks.take {b}).map List.length).sum = b{b}Offset :=\n  {sum}\n\n" ++
        s!"theorem b{b}_in_code : b{b}.IsInfixAt code b{b}Offset :=\n" ++
        s!"  List.isInfixAt_flatten_of (List.getElem?_of_drop (a := b{b}) b{b}_drop) b{b}_sum\n\n"
    let mut seen : Std.HashSet String := {}
    for h : b in [0:starts.size] do
      for k in [starts[b]:ends[b]!] do
        if let some (.label l) := f.prog[k]? then
          unless seen.contains l do
            seen := seen.insert l
            let nm := if l == f.sym then "entry" else
              "l_" ++ String.ofList ((if l.startsWith s!".L{f.short}_" then (l.drop (f.short.length + 3)).toString
                else l).toList.map fun c => if c.isAlphanum then c else '_')
            facts := facts ++ s!"theorem {nm}_at : code[{k}]? = some (.label {l.quote}) :=\n" ++
              s!"  b{b}_in_code.getElem? (i := {k - starts[b]}) rfl\n\n"
    -- Each branch's target label, by directive index: a hint for `X86.Sym.run`, which checks it.
    let mut first : Std.HashMap String Nat := {}
    for h : k in [0:f.prog.size] do
      if let .label l := f.prog[k] then
        unless first.contains l do first := first.insert l k
    let mut jumps : Array String := #[]
    for h : k in [0:f.prog.size] do
      let tgt := match f.prog[k] with
        | .instr (.regular _ _ (.jcc _ l)) => some l
        | .instr (.regular _ _ (.jmp (.rel (.sub (.label l) _)))) => some l
        | _ => none
      if let some j := tgt >>= first.get? then jumps := jumps.push s!"({k}, {j})"
    facts := facts ++ s!"/-- Each branch's target, by directive index. -/\ndef jumps : List (Nat × Nat) := [{", ".intercalate jumps.toList}]\n\n"
    let text := header s!"`{f.demangled}` (`{f.sym}`), written by `lake exe ingest`."
        ["Kraken.X64.Syntax", "X86.Infix"] ++
      s!"namespace {mod}\n\n@[expose] public section\n\n/-- The symbol. -/\ndef sym : String := {f.sym.quote}\n\n" ++
      body ++ "/-- The blocks. -/\ndef blocks : List (List Directive) := bs0\n\n" ++
      "/-- The function. -/\ndef code : List Directive := blocks.flatten\n\n" ++ facts ++
      s!"end\n\nend {mod}\n"
    writeFile out s!"X86/Code/F/{f.short}.lean" text
    fnMods := fnMods.push f.short
  -- Data.
  let mut dataSrc := ""
  let mut dataPieces : Array String := #[]
  let mut dataLens : Array Nat := #[]
  for h : k in [0:items.size] do
    let (item, ds) := items[k]
    let mut dirs : Array (String × String) :=
      #[(s!"@Kraken.Directive.label Instr ConstExpr {item.label.quote}", s!"{item.label}:")]
    match computed.find? (item.label.endsWith ·.1) with
    | some (_, term) => dirs := dirs.push (s!"@Kraken.Directive.byteArray Instr ConstExpr {term}", "")
    | none =>
      for d in ds do
        match d with
        | .bytes bs =>
          let elems := bs.toList.map fun b => s!"({b} : UInt8)"
          dirs := dirs.push
            (s!"@Kraken.Directive.byteArray Instr ConstExpr (ByteArray.mk #[{", ".intercalate elems}])", "")
        | .word _ src =>
          let src := mapLocalTokens (renameWith byIndex) src
          let p ← try Kraken.X64.Parser.parse src catch e => throw <| IO.userError s!"{item.label}: {src}: {e}"
          let [dir] := p | throw <| IO.userError s!"{item.label}: {src}"
          dirs := dirs.push (← IO.ofExcept (directiveSrc env dir), src)
    dataLens := dataLens.push dirs.size
    let doc := s!"/-- `{item.label}`. -/\n"
    if dirs.size ≤ dataChunk then
      dataSrc := dataSrc ++ doc ++ s!"def d{k} : List Directive := {listSrc dirs}\n\n"
    else
      let n := (dirs.size + dataChunk - 1) / dataChunk
      for j in [0:n] do
        dataSrc := dataSrc ++
          s!"def d{k}_{j} : List Directive := {listSrc (dirs.extract (j * dataChunk) ((j + 1) * dataChunk))}\n\n"
      dataSrc := dataSrc ++ doc ++
        s!"def d{k} : List Directive := List.flatten [{", ".intercalate ((List.range n).map (s!"d{k}_{·}"))}]\n\n"
    dataPieces := dataPieces.push
      s!"⟨{(".rodata." ++ item.label).quote}, false, {item.align}, X86.Code.Data.d{k}⟩"
  writeFile out "X86/Code/Data.lean" <|
    header "The data the program refers to, written by `lake exe ingest`." ["Kraken.X64.Syntax", "X86.Tables"] ++
    s!"namespace X86.Code.Data\n\n@[expose] public section\n\n{dataSrc}end\n\nend X86.Code.Data\n"
  -- The program.
  let trapDefs := String.join (traps.toList.zipIdx.map fun (t, k) =>
    s!"/-- `{t}`, a trap. -/\ndef trap{k} : List Directive := {listSrc (trapSrc t)}\n\n")
  let fnPieces := fnMods.map fun s => s!"⟨\".text.\" ++ X86.Code.F.{s}.sym, true, 4, X86.Code.F.{s}.code⟩"
  let trapPieces := (traps.toList.zipIdx.filter fun (t, _) => !external.contains t).map fun (t, k) =>
    s!"⟨{(".text." ++ t).quote}, true, 4, trap{k}⟩"
  -- The program's pieces: their terms, lengths and labels (with their indices in the piece).
  let mut parts : Array (String × Nat × Array (String × Nat)) := #[]
  for h : q in [0:core.size] do
    let f := core[q]
    let labs := (f.prog.zipIdx.filterMap fun (d, j) => match d with | .label l => some (l, j) | _ => none)
    parts := parts.push (s!"X86.Code.F.{fnMods[q]!}.code", f.prog.size, labs)
  for h : k in [0:traps.size] do
    parts := parts.push (s!"trap{k}", 2, #[(traps[k], 0)])
  for h : k in [0:items.size] do
    parts := parts.push (s!"X86.Code.Data.d{k}", dataLens[k]!, #[(items[k].1.label, 0)])
  let mut offs : Array Nat := #[]
  let mut off := 0
  for (_, n, _) in parts do
    offs := offs.push off
    off := off + n
  let suffixes := String.join ((List.range (parts.size + 1)).reverse.map fun q =>
    if q = parts.size then s!"/-- The pieces from {q} on. -/\ndef ps{q} : List (List Directive) := []\n\n"
    else s!"def ps{q} : List (List Directive) := {parts[q]!.1} :: ps{q + 1}\n\n")
  let pieces := ",\n  ".intercalate (fnPieces.toList ++ trapPieces ++ dataPieces.toList)
  writeFile out "X86/Code.lean" <|
    header ("The program, written by `lake exe ingest`: `prog` and its sections, `pieces` (`print-code`); the " ++
      "C library's functions are traps in `prog`, undefined in `pieces`.")
      ("Kraken.X64.Syntax" :: "X86.Code.Data" :: (fnMods.map (s!"X86.Code.F.{·}")).toList) ++
    s!"namespace X86.Code\n\n@[expose] public section\n\n{trapDefs}{suffixes}/-- The program. -/\n" ++
    "def prog : Program := ps0.flatten\n\n" ++
    "/-- A section: its name, whether it is code, the log of its alignment and its directives. -/\n" ++
    "structure Piece where\n  name : String\n  code : Bool\n  align : Nat\n  dirs : List Directive\n\n" ++
    s!"/-- The program's sections, as `print-code` writes them. -/\ndef pieces : List Piece := [\n  {pieces}]\n\n" ++
    "end\n\nend X86.Code\n"
  -- Where each piece sits, block after block as for a function's blocks, each function's placement, and the
  -- labels' tree with its check.
  let mut placed := ""
  for h : q in [0:parts.size] do
    placed := placed ++ s!"abbrev p{q}Offset : Nat := {offs[q]!}\n\n"
  for h : q in [0:parts.size] do
    let (term, n, _) := parts[q]
    let next := if q + 1 < parts.size then s!"p{q + 1}Offset" else s!"{offs[q]! + n}"
    let drop := if q = 0 then "rfl" else
      s!"List.drop_succ_of (a := {parts[q - 1]!.1}) (t := ps{q}) p{q - 1}_drop"
    let sum := if q = 0 then "rfl" else
      s!"(List.sum_take_succ (List.getElem?_of_drop (a := {parts[q - 1]!.1}) p{q - 1}_drop) p{q - 1}_sum).trans " ++
        s!"p{q - 1}_end"
    placed := placed ++ s!"theorem p{q}_end : p{q}Offset + {term}.length = {next} := by decide +kernel\n\n" ++
      s!"theorem p{q}_drop : ps0.drop {q} = ps{q} :=\n  {drop}\n\n" ++
      s!"theorem p{q}_sum : ((ps0.take {q}).map List.length).sum = p{q}Offset :=\n  {sum}\n\n" ++
      s!"theorem p{q}_in : {term}.IsInfixAt prog p{q}Offset :=\n" ++
      s!"  List.isInfixAt_flatten_of (List.getElem?_of_drop (a := {term}) p{q}_drop) p{q}_sum\n\n"
  -- The tree: each label's key, its bytes base 256, to its position, balanced.
  let mut keyed : Array (Nat × Nat × String) := #[]
  for h : q in [0:parts.size] do
    for (l, j) in parts[q].2.2 do
      keyed := keyed.push (l.toUTF8.data.foldl (fun acc b => acc * 256 + b.toNat) 0, offs[q]! + j, l)
  let sorted := keyed.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 < b.2.1)
  for h : q in [1:sorted.size] do
    if sorted[q]!.1 == sorted[q - 1]!.1 then
      throw <| IO.userError s!"label {sorted[q]!.2.2} defined twice"
  let rec tree (lo hi : Nat) (fuel : Nat) : String :=
    match fuel with
    | 0 => ".leaf"
    | fuel + 1 =>
      if lo ≥ hi then ".leaf" else
        let mid := (lo + hi) / 2
        let (k, p, _) := sorted[mid]!
        s!"(.node {tree lo mid fuel} {k} {p} {tree (mid + 1) hi fuel})"
  let mut placedFns := ""
  for h : q in [0:core.size] do
    placedFns := placedFns ++ s!"/-- Where `{core[q].demangled}` sits in the program. -/\n" ++
      s!"abbrev _root_.X86.Code.F.{fnMods[q]!}.offset : Nat := p{q}Offset\n\n" ++
      s!"/-- `{core[q].demangled}` is placed where it sits. -/\n" ++
      s!"theorem _root_.X86.Code.F.{fnMods[q]!}.placed [Host] (h : Host.prog = prog) :\n" ++
      s!"    Placed X86.Code.F.{fnMods[q]!}.code X86.Code.F.{fnMods[q]!}.offset :=\n" ++
      s!"  Placed.of_labelsAt (by rw [h]; exact labels_ok) (by rw [h]; exact p{q}_in)\n\n"
  -- The check piece by piece, each its own declaration so that the kernel's caches stay small, in modules of
  -- about equal numbers of labels that build in parallel; chained from the last piece.
  writeFile out "X86/Code/LabelTree.lean" <|
    header "The program's labels' tree (`X86.Labels`), written by `lake exe ingest`." ["X86.Labels"] ++
    s!"namespace X86.Code\n\n@[expose] public section\n\n" ++
    s!"/-- Each label's key to its position (not compiled: only the kernel reads it). -/\n" ++
    s!"noncomputable def labelTree : LabelTree :=\n  {tree 0 sorted.size 64}\n\nend\n\nend X86.Code\n"
  let chunks := 16
  let perChunk := (sorted.size + chunks - 1) / chunks
  let mut chunkOf : Array Nat := #[]
  let mut seen := 0
  for (_, _, labs) in parts do
    chunkOf := chunkOf.push (min (chunks - 1) (seen / perChunk))
    seen := seen + labs.size
  for c in [0:chunks] do
    let mut body := ""
    for h : q in [0:parts.size] do
      if chunkOf[q]! == c then
        body := body ++
          s!"theorem c{q}_ok : labelsAt labelTree {offs[q]!} {parts[q].1} = true := by decide +kernel\n\n"
    writeFile out s!"X86/Code/LabelCheck/C{c}.lean" <|
      header s!"Part {c} of the labels' check (`X86.Code.Placed`), written by `lake exe ingest`."
        ["X86.Code", "X86.Code.LabelTree"] ++
      s!"namespace X86.Code\n\npublic section\n\n{body}end\n\nend X86.Code\n"
  let mut checks := s!"theorem l{parts.size}_ok : labelsAt labelTree {off} (ps{parts.size}).flatten = true := rfl\n\n"
  for q in (List.range parts.size).reverse do
    checks := checks ++
      s!"theorem l{q}_ok : labelsAt labelTree p{q}Offset (ps{q}).flatten = true :=\n" ++
      s!"  labelsAt_flatten_cons c{q}_ok p{q}_end l{q + 1}_ok\n\n"
  writeFile out "X86/Code/Placed.lean" <|
    header ("Where each function sits in the program, written by `lake exe ingest`: the pieces' offsets, block " ++
      "after block, and the labels' tree, checked once (`X86.Labels`).")
      (["X86.Code", "X86.Labels", "X86.Code.LabelTree"] ++ (List.range chunks).map (s!"X86.Code.LabelCheck.C{·}")) ++
    s!"namespace X86.Code\n\n@[expose] public section\n\n" ++
    placed ++ checks ++ "/-- Every label is found at its own position. -/\n" ++
    "theorem labels_ok : labelsAt labelTree 0 prog = true :=\n  l0_ok\n\n" ++ placedFns ++
    "end\n\nend X86.Code\n"
  IO.println s!"{core.size} functions, {traps.size} traps, {items.size} data items"

public def main (args : List String) : IO UInt32 := do
  match args with
  | [asm] => run asm "." *> pure 0
  | [asm, out] => run asm out *> pure 0
  | _ => IO.eprintln "usage: ingest ASM [OUT]" *> pure 2
