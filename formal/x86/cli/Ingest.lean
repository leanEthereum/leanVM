module


public import X86.Ingest

/-!
# `lake exe ingest [--record] ASM [OUT]`

Writes the program of the assembly `ASM` (`target/fv/fv_entry.s`, which `formal/x86/build.sh` writes) under `OUT`
(default `.`, from `formal/x86`), as `X86.Ingest` says: `X86/Code/F/<Fn>.lean` per function (its blocks `b<k>`, one
starting at each label and after each branch, call or return, and `code`; each block's offset `b<k>Offset` with
`b<k>_end`, `b<k>_in_code`, and each label's index, `<label>_at`, checked by the kernel), `X86/Code/Data.lean` (the
data), `X86/Code.lean` (`prog`, the whole program, and `pieces`, which `print-code` lays out in sections),
`X86/Code/Image.lean` (`image`, the read-only data items with their addresses in the binary, `ImageLoaded`, and
`statics`, the writable ones, which the program or its caller write) and
`X86/Code/HostExists.lean` (`host_exists`: a host with every data item at its address in the binary), and
`X86/Code/Loc/<Fn>.lean` per function (the source locations of its directives, from rustc's `.loc` directives: data
beside the code, which the proofs may read to name a place in the function, and which leaves `X86/Code/F/<Fn>.lean`
unchanged when only a line number moves). A function of the C library the program calls (`external`) is its label and
a trap; `print-code` leaves it undefined. A thread-local symbol (`sym@TPOFF`) is not laid out: `X86/Code.lean`'s
`tpoffs` gives its offset from the thread pointer in the binary, which `host0` takes.

Names depend on nothing but what they name, so that a function rustc emits identically in two builds ingests to the
same file: a Rust function's Lean name is its demangled path's last two segments, generic arguments dropped, and 8
hexadecimal digits of the hash of its whole demangled name without crate disambiguators (`Drop_1f0e3c2a`); a C
symbol's (`leanvm_fv_prove`, `memcpy`), unique in the binary, is the first part alone. A function's local labels are
`.L<Fn>_<b>`, its constant pools `.LCPI.<Fn>.<k>` and jump tables `.LJTI.<Fn>.<k>` (rustc's `<n>` is the function's
position in the assembly); any other local data label (`.Lanon.<crate>.<k>`, `.Lswitch.table.<sym>.<k>`) is named by
the hash of its contents, the labels it names renamed first (`.Lanon.<h>`, `.Lswitch.<h>`). In `pieces`, a data
item's section keeps rustc's label, which its `__fvd` symbol in the binary names (`link_check.py`).

`prog`'s data is in the binary's order, each item at the address of its `__fvd` symbol (`build.sh`) in the binary
linked from `ASM` (`ASM` without `.s`, read by `nm`), the bytes between two items zeros (`pad<k>`). `fv-binary.lock`
(in the working directory) pins the SHA-256 of the assembly, of the binary and of `fv-functions.tsv`, the list of each
reachable function's normalized hash that `build.sh` writes beside the assembly (`functions.tsv`); the ingest checks
the three, and `--record` writes them and copies the list to `fv-functions.tsv`.
-/

open Lean X86.Ingest

/-- The C library's functions the program may call, through the PLT: the allocator, and the pool's threads and futex
calls. -/
def external : List String :=
  ["malloc", "calloc", "realloc", "free", "posix_memalign", "syscall", "pthread_attr_init", "pthread_attr_setstacksize",
    "pthread_create", "pthread_attr_destroy"]

/-- Data written as a computation (`X86.Tables`), by the end of its symbol: the label, then these bytes (whose size
`<term>_size` gives). -/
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

/-- A demangled name without its crate disambiguators (`alloc[7f734c4cd07eb3d6]` to `alloc`) or legacy hash. -/
def keyOf (d : String) : String := Id.run do
  let cs := d.toList.toArray
  let mut out : Array Char := #[]
  let mut i := 0
  while i < cs.size do
    let c := cs[i]!
    if c == '[' && i > 0 && (cs[i-1]!.isAlphanum || cs[i-1]! == '_') then
      let mut j := i + 1
      while j < cs.size && j ≤ i + 16 && (cs[j]!.isDigit || ('a' ≤ cs[j]! && cs[j]! ≤ 'f')) do j := j + 1
      if j > i + 1 && j < cs.size && cs[j]! == ']' then
        i := j + 1
        continue
    out := out.push c
    i := i + 1
  let s := String.ofList out.toList
  -- A legacy symbol's `::h<16 hex digits>`.
  match s.splitOn "::h" |>.reverse with
  | h :: _ :: _ =>
    if h.length == 16 && h.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f') then (s.dropEnd 19).toString else s
  | _ => s

/-- FNV-1a over a string's UTF-8 bytes. -/
def fnv64 (s : String) : UInt64 :=
  s.toUTF8.foldl (fun h b => (h ^^^ b.toUInt64) * 0x100000001b3) 0xcbf29ce484222325

/-- The low `n` hexadecimal digits of `h`. -/
def hexDigits (n : Nat) (h : UInt64) : String :=
  String.ofList ((List.range n).reverse.map fun k => Nat.digitChar (h.toNat / 16 ^ k % 16))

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

/-- A base-62 digit's value (`0-9a-zA-Z`). -/
def b62 (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat) else if 'a' ≤ c && c ≤ 'z' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'Z' then some (c.toNat - 'A'.toNat + 36) else none

/-- The crate name of a v0 crate root `C[s<base62>_]<length>[_]<name>` at position `p` of `cs`, and where it ends. -/
def crateRootAt (cs : Array Char) (p : Nat) : Option (String × Nat) := do
  guard (cs[p]? == some 'C')
  let mut i := p + 1
  if cs[i]? == some 's' then
    i := i + 1
    while (cs[i]?.bind b62).isSome do i := i + 1
    guard (cs[i]? == some '_')
    i := i + 1
  let mut n := 0
  let mut digits := 0
  while (cs[i]?.map Char.isDigit) == some true do
    n := 10 * n + (cs[i]!.toNat - '0'.toNat)
    i := i + 1
    digits := digits + 1
  guard (digits > 0 && n > 0)
  if cs[i]? == some '_' then i := i + 1
  guard (i + n ≤ cs.size)
  return (String.ofList (cs.extract i (i + n)).toList, i + n)

/-- A v0 symbol's instantiating crate, which its demangled name does not show: a crate root ending the symbol, or a
back reference `B<base62>_` ending it to a crate root (its position counted after `_R`); `""` otherwise. Two
instances of one generic function in two crates differ only there. -/
def instCrate (sym : String) : String := Id.run do
  let cs := sym.toList.toArray
  if cs.size < 3 then return ""
  -- A back reference at the end.
  if cs.back! == '_' then
    let mut j := cs.size - 1
    while j > 0 && (cs[j - 1]!.isAlphanum && cs[j - 1]! != 'B') do j := j - 1
    if j > 0 && cs[j - 1]! == 'B' && (List.range (cs.size - 1 - j)).all (fun k => (b62 cs[j + k]!).isSome) then
      let v := if j == cs.size - 1 then 0 else
        (List.range (cs.size - 1 - j)).foldl (fun acc k => 62 * acc + (b62 cs[j + k]!).getD 0) 0 + 1
      if let some (name, _) := crateRootAt cs (v + 2) then return name
  -- A crate root at the end.
  for q in (List.range cs.size).reverse do
    if let some (name, e) := crateRootAt cs q then
      if e == cs.size then return name
  return ""

/-- A Rust function's Lean name: `shortOf` and the hash of its demangled name without crate disambiguators and of its
instantiating crate; a C symbol's, `shortOf` alone. -/
def leanName (sym d : String) : String :=
  if sym.startsWith "_R" || sym.startsWith "_ZN" then
    s!"{shortOf d}_{hexDigits 8 (fnv64 s!"{keyOf d}@{instCrate sym}")}"
  else shortOf d

/-- A source location: the `.file` number, line and column of a `.loc` directive. -/
abbrev Loc := Nat × Nat × Nat

/-- The location a `.loc` directive's arguments give. -/
def locOf? (arg : String) : Option Loc :=
  match (arg.splitOn " ").filter (!·.isEmpty) with
  | f :: l :: c :: _ => do pure (← f.toNat?, ← l.toNat?, ← c.toNat?)
  | _ => none

/-- The lines of a function's text, local labels renamed (`.LBB<n>_` to `.L<Fn>_` by `rename`, a function's index to
its name): instructions, labels, and `.p2align` as Kraken's `.align`; each instruction with the location of the last
`.loc` before it, if it moved there. -/
def cleanLines (f : AsmFn) (rename : String → String) : Except String (Array (String × Option Loc)) := do
  let mut kept : Array (String × Option Loc) := #[]
  let mut pending : Option Loc := none
  for raw in f.lines do
    let l := (trimStr (stripComment "#" raw)).replace "\t" " "
    if l.isEmpty then continue
    if l.startsWith "." && labelOf? l == none then
      let (d, arg) := splitDirective l
      if d == ".p2align" then
        let some k := (trimStr (stripComment "," arg)).toNat? | throw s!"{f.name}: {l}"
        kept := kept.push (s!".align {2 ^ k}", none)
      else if d == ".loc" then
        let some loc := locOf? arg | throw s!"{f.name}: {l}"
        pending := some loc
      else if !(d.startsWith ".cfi_" || d == ".file") then
        throw s!"{f.name}: unexpected directive {l}"
      continue
    -- A call through the PLT is a call: the linker resolves the symbol, which `link_check.py` checks. A string
    -- instruction's operands, which rustc prints, are implicit in Kraken's (the same encoding).
    let l := (l.replace "@PLT" "").trimAscii.toString
    let words := (l.splitOn " ").filter (!·.isEmpty)
    let l := match words with
      | "rep" :: op :: _ :: _ => if op.startsWith "movs" || op.startsWith "stos" then s!"rep {op}" else l
      | _ => l
    if labelOf? l == none then
      kept := kept.push (l, pending)
      pending := none
    else kept := kept.push (l, none)
  let defined := kept.filterMap (labelOf? ·.1) |>.filter (·.startsWith ".L")
  let referenced := kept.filter (labelOf? ·.1 == none) |>.flatMap (localTokens ·.1)
  let mut drop : Std.HashSet String := {}
  for l in defined do
    if l.startsWith ".LBB" then pure ()
    else if l.startsWith ".Ltmp" || l.startsWith ".Lfunc_begin" then
      if referenced.contains l then throw s!"{f.name}: refers to {l}"
      drop := drop.insert l
    else throw s!"{f.name}: unexpected local label {l}"
  return (kept.filter fun (l, _) => match labelOf? l with
    | some lab => !drop.contains lab
    | none => true).map fun (l, loc) => (mapLocalTokens rename l, loc)

/-- A local label renamed: `.LBB<n>_<b>` as `.L<Fn>_<b>`, `.LCPI<n>_<k>` as `.LCPI.<Fn>.<k>` and `.LJTI<n>_<k>` as
`.LJTI.<Fn>.<k>`, `Fn` function `n`'s name; another local data label by `data`. -/
def renameWith (names : Std.HashMap Nat String) (data : Std.HashMap String String) (t : String) : String := Id.run do
  if let some t' := data[t]? then return t'
  for (pre, fmt) in [(".LBB", fun (f b : String) => s!".L{f}_{b}"), (".LCPI", fun f k => s!".LCPI.{f}.{k}"),
      (".LJTI", fun f k => s!".LJTI.{f}.{k}")] do
    if t.startsWith pre then
      match ((t.drop pre.length).toString).splitOn "_" with
      | [n, b] => if let some f := n.toNat? >>= names.get? then return fmt f b
      | _ => pure ()
  return t

/-- The local data labels other than constant pools and jump tables, named by their contents: the item's section kind,
alignment and directives, the local labels they name renamed first (recursively; a label inside a cycle keeps its
name), hashed; `.Lanon.<h>`, `.Lswitch.<h>`, or `.Ld.<h>`, and `.2`, `.3`, ... in the assembly's order when two
items' contents agree. -/
def dataNames (names : Std.HashMap Nat String) (data : Std.HashMap String DataItem) : Std.HashMap String String :=
  Id.run do
  let isNamed (l : String) := l.startsWith ".L" && !l.startsWith ".LCPI" && !l.startsWith ".LJTI" &&
    !l.startsWith ".LBB" && !l.startsWith ".Lsec_end"
  let labels := (data.toArray.filter (isNamed ·.1)).qsort (fun a b => a.2.pos < b.2.pos)
  let mut hashOf : Std.HashMap String String := {}
  -- Contents first, by repeated passes: an item whose named labels all have hashes gets one.
  let mut progress := true
  while progress do
    progress := false
    for (l, it) in labels do
      if hashOf.contains l then continue
      let refs := it.body.flatMap localTokens |>.filter fun t => isNamed t && data.contains t && t != l
      if refs.all hashOf.contains then
        let body := it.body.map (mapLocalTokens fun t => (hashOf[t]?).getD (renameWith names {} t))
        hashOf := hashOf.insert l (hexDigits 12 (fnv64 s!"{it.writable}|{it.align}|{"\n".intercalate body.toList}"))
        progress := true
  -- A cycle: hashed with the labels inside it unrenamed.
  for (l, it) in labels do
    unless hashOf.contains l do
      let body := it.body.map (mapLocalTokens fun t => (hashOf[t]?).getD (renameWith names {} t))
      hashOf := hashOf.insert l (hexDigits 12 (fnv64 s!"{it.writable}|{it.align}|{"\n".intercalate body.toList}"))
  let mut out : Std.HashMap String String := {}
  let mut used : Std.HashMap String Nat := {}
  for (l, _) in labels do
    let pre := if l.startsWith ".Lanon." then ".Lanon" else if l.startsWith ".Lswitch." then ".Lswitch" else ".Ld"
    let base := s!"{pre}.{hashOf.getD l ""}"
    let k := used.getD base 0
    used := used.insert base (k + 1)
    out := out.insert l (if k == 0 then base else s!"{base}.{k + 1}")
  return out

/-- An ingested function: its symbol, Lean name, demangled name and directives with their assembly and locations. -/
structure Fn where
  sym : String
  short : String
  demangled : String
  lines : Array String
  locs : Array (Option Loc)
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

/-- A file's SHA-256, by `sha256sum`. -/
def sha256 (path : String) : IO String := do
  let o ← IO.Process.output { cmd := "sha256sum", args := #[path] }
  unless o.exitCode == 0 do throw <| IO.userError s!"sha256sum {path}: {o.stderr}"
  let some h := (o.stdout.splitOn " ").head? | throw <| IO.userError s!"sha256sum {path}"
  return h

/-- A hexadecimal number, with or without `0x`. -/
def hex (t : String) : Option Nat :=
  let t := if t.startsWith "0x" then (t.drop 2).toString else t
  t.toList.foldlM (fun acc c =>
    if c.isDigit then some (16 * acc + (c.toNat - '0'.toNat))
    else if 'a' ≤ c && c ≤ 'f' then some (16 * acc + (c.toNat - 'a'.toNat + 10)) else none) 0

/-- The binary's data items' addresses: each `__fvd<label>` symbol (`build.sh`), by `nm`. -/
def dataAddrs (bin : String) : IO (Std.HashMap String Nat) := do
  let o ← IO.Process.output { cmd := "nm", args := #["--defined-only", bin] }
  unless o.exitCode == 0 do throw <| IO.userError s!"nm {bin}: {o.stderr}"
  let mut m : Std.HashMap String Nat := {}
  for l in o.stdout.splitOn "\n" do
    match (l.splitOn " ").filter (!·.isEmpty) with
    | [a, _, sym] =>
      if sym.startsWith "__fvd" then
        let some v := hex a | throw <| IO.userError s!"nm: {l}"
        m := m.insert (sym.drop 5).toString v
    | _ => pure ()
  return m

/-- The binary's thread-local symbols' offsets from the thread pointer, by `readelf`: a symbol's value is its offset
in the TLS segment, which ends at the thread pointer, the segment's size rounded up to its alignment (x86-64's TLS
variant II, as the linker resolves `sym@TPOFF`, which `link_check.py` checks at each use). -/
def tlsOffsets (bin : String) : IO (Std.HashMap String Int) := do
  let words (l : String) := ((l.replace "\t" " ").splitOn " ").filter (!·.isEmpty)
  let o ← IO.Process.output { cmd := "readelf", args := #["-lW", bin] }
  unless o.exitCode == 0 do throw <| IO.userError s!"readelf -l {bin}: {o.stderr}"
  let some seg := (o.stdout.splitOn "\n").find? (fun l => (words l).head? == some "TLS") | return {}
  let ws := (words seg).toArray
  let (some size, some align) := (hex ws[5]!, hex ws.back!) | throw <| IO.userError s!"readelf: {seg}"
  let top := (size + align - 1) / align * align
  let o ← IO.Process.output { cmd := "readelf", args := #["-sW", bin] }
  unless o.exitCode == 0 do throw <| IO.userError s!"readelf -s {bin}: {o.stderr}"
  let mut m : Std.HashMap String Int := {}
  for l in o.stdout.splitOn "\n" do
    match words l with
    | [_, v, _, "TLS", _, _, _, sym] =>
      let some v := hex v | throw <| IO.userError s!"readelf: {l}"
      if m.contains sym then throw <| IO.userError s!"{bin}: two thread-local symbols {sym}"
      m := m.insert sym ((v : Int) - top)
    | _ => pure ()
  return m

/-- The pinned hashes of `fv-binary.lock`, checked, or written with `record` (which copies the function list `fns` to
`fv-functions.tsv`). -/
def checkLock (asm bin fns : String) (record : Bool) : IO (String × String) := do
  let (ha, hb, hf) := (← sha256 asm, ← sha256 bin, ← sha256 fns)
  let lock := "fv-binary.lock"
  let record_ := "fv-functions.tsv"
  let lines := (← IO.FS.readFile lock).splitOn "\n"
  let get (k : String) : Option String :=
    (lines.find? (·.startsWith s!"{k} ")).map fun l => (l.drop (k.length + 1)).toString
  if record then
    let lines := lines.map fun l =>
      if l.startsWith "asm " then s!"asm {ha}" else if l.startsWith "binary " then s!"binary {hb}"
      else if l.startsWith "functions " then s!"functions {hf}" else l
    let lines := if get "functions" == none then
      (lines.reverse.dropWhile (·.isEmpty)).reverse ++ [s!"functions {hf}", ""] else lines
    IO.FS.writeFile lock ("\n".intercalate lines)
    IO.FS.writeFile record_ (← IO.FS.readFile fns)
  else
    unless get "asm" == some ha && get "binary" == some hb do
      throw <| IO.userError s!"{asm} ({ha}) or {bin} ({hb}) is not the one {lock} pins (`--record` to update it)"
    unless get "functions" == some hf && (← sha256 record_) == hf do
      throw <| IO.userError s!"{fns} ({hf}) or {record_} is not the list {lock} pins (`--record` to update it)"
  return (ha, hb)

/-- The source files the assembly's `.file <n> "<dir>" "<name>"` directives number, the repository's relative to it
(`build.sh` remaps it to `/leanvm`). -/
def sourceFiles (ls : Array String) : Std.HashMap Nat String := Id.run do
  let mut m := {}
  for l in ls do
    let (d, arg) := splitDirective l
    if d != ".file" then continue
    match (arg.splitOn " ").filter (!·.isEmpty) with
    | n :: rest =>
      let some n := n.toNat? | continue
      let strs := (" ".intercalate rest).splitOn "\"" |>.toArray
      -- `"dir" "name" [md5 ...]`: the quoted parts are at odd positions.
      let parts := (List.range strs.size).filterMap fun k => if k % 2 == 1 then strs[k]? else none
      let path := match parts with
        | [dir, name] => if name.startsWith "/" then name else s!"{dir}/{name}"
        | name :: _ => name
        | [] => ""
      m := m.insert n (if path.startsWith "/leanvm/" then (path.drop 8).toString else path)
    | [] => pure ()
  return m

/-- The most entries of one list literal in a `Loc` module. -/
def locChunk : Nat := 128

/-- A directive's size, an instruction counted one byte (`X86.usize`). -/
def usizeOf : Directive → Nat
  | .instr _ => 1
  | .label _ => 0
  | .byteArray a => a.size
  | .word n _ => n

def run (asm : String) (out : System.FilePath) (record : Bool) : IO Unit := do
  let bin := if asm.endsWith ".s" then (asm.dropEnd 2).toString else asm ++ ".bin"
  let fnsFile := ((System.FilePath.mk asm).parent.getD (System.FilePath.mk ".")) / "functions.tsv"
  let (asmHash, binHash) ← checkLock asm bin fnsFile.toString record
  let addrs ← dataAddrs bin
  let ls := ((← IO.FS.readFile asm).splitOn "\n").toArray
  let fns ← IO.ofExcept (functions ls)
  let byName : Std.HashMap String AsmFn := fns.foldl (fun m f => m.insert f.name f) {}
  let data ← IO.ofExcept (dataItems ls)
  let files := sourceFiles ls
  -- Lean names, each a function of the symbol's demangled name alone; two functions with one name are an error.
  let demangled ← demangle (fns.map (·.name))
  let mut shorts : Std.HashMap String String := {}
  let mut owner : Std.HashMap String String := {}
  for (f, d) in fns.zip demangled do
    let s := leanName f.name d
    if let some g := owner[s]? then
      throw <| IO.userError s!"{f.name} and {g} have one Lean name {s}"
    owner := owner.insert s f.name
    shorts := shorts.insert f.name s
  let byIndex : Std.HashMap Nat String := fns.foldl (fun m f => m.insert f.index (shorts.getD f.name "")) {}
  let dataName := dataNames byIndex data
  let rename := renameWith byIndex dataName
  -- A data item's label in the assembly, from its label in the program.
  let dataOrig : Std.HashMap String String := data.fold (fun m l _ => m.insert (rename l) l) {}
  let dem : Std.HashMap String String := (fns.zip demangled).foldl (fun m (f, d) => m.insert f.name d) {}
  -- Reachability from the entry.
  let mut todo := #["leanvm_fv_prove"]
  let mut parsed : Std.HashMap String Fn := {}
  let mut traps : Array String := #[]
  let mut dataRefs : Array String := #[]
  let mut failures : Array String := #[]
  let mut items : Array (DataItem × Array Datum) := #[]
  let mut tlsRefs : Array String := #[]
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
    if external.contains name then
      traps := traps.push name
      continue
    let some f := byName[name]? | throw <| IO.userError s!"no function {name}"
    let lines ← IO.ofExcept (cleanLines f rename)
    let (lines, locs) := (lines.map (·.1), lines.map (·.2))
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
        else if let some lo := dataOrig[l]? then
          unless dataRefs.contains lo do dataRefs := dataRefs.push lo
        else throw <| IO.userError s!"{name}: unknown label {l}"
      for l in referencedTpoffs d do
        unless tlsRefs.contains l do tlsRefs := tlsRefs.push l
    parsed := parsed.insert name
      { sym := name, short := shorts.getD name "", demangled := dem.getD name "", lines, locs, prog }
  unless failures.isEmpty do
    for f in failures do IO.eprintln f
    throw <| IO.userError s!"{failures.size} lines Kraken cannot parse"
  let core := fns.filterMap fun f => parsed[f.name]?
  -- The data in the binary's order (an empty item before one at its address), each item's size, and the bytes from
  -- its end to the next item.
  let sizeOf (ds : Array Datum) : Nat :=
    ds.foldl (fun n d => n + match d with | .bytes bs => bs.size | .word k _ => k) 0
  for (it, _) in items do
    unless addrs.contains it.label do throw <| IO.userError s!"{it.label}: no symbol __fvd{it.label} in {bin}"
  items := items.qsort fun a b =>
    let (x, y) := (addrs.getD a.1.label 0, addrs.getD b.1.label 0)
    x < y || (x == y && sizeOf a.2 < sizeOf b.2)
  -- The items' labels in the assembly (for their addresses) and in the program.
  let labs := items.map (·.1.label)
  let nlabs := labs.map rename
  let mut gaps : Array Nat := #[]
  for h : k in [0:items.size] do
    let e := addrs.getD labs[k]! 0 + sizeOf items[k].2
    let next := if k + 1 < items.size then addrs.getD labs[k + 1]! 0 else e
    if next < e then throw <| IO.userError s!"{labs[k]!} overlaps {labs[k + 1]!} in {bin}"
    gaps := gaps.push (next - e)
  -- Thread-local symbols: their offsets in the binary.
  let tls ← if tlsRefs.isEmpty then pure {} else tlsOffsets bin
  let mut tpoffs : Array (String × Int) := #[]
  for l in tlsRefs.qsort (· < ·) do
    let some v := tls[l]? | throw <| IO.userError s!"{l}: not a thread-local symbol of {bin}"
    tpoffs := tpoffs.push (l, v)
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
        s!"(List.sum_lengths_take_succ (List.getElem?_of_drop (a := b{b - 1}) b{b - 1}_drop) " ++
          s!"b{b - 1}_sum).trans b{b - 1}_end"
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
    -- Its source locations, in a module of their own.
    let mut locFiles : Array String := #[]
    let mut locs : Array String := #[]
    let mut last : Option (String × Nat × Nat) := none
    for h : k in [0:f.locs.size] do
      let some (n, line, col) := f.locs[k] | continue
      let path := files.getD n s!"?{n}"
      if last == some (path, line, col) then continue
      last := some (path, line, col)
      let mut fi := locFiles.size
      match locFiles.idxOf? path with
      | some j => fi := j
      | none => locFiles := locFiles.push path
      locs := locs.push s!"({k}, {fi}, {line}, {col})"
    let nChunks := (locs.size + locChunk - 1) / locChunk
    let mut locSrc := ""
    for j in [0:nChunks] do
      locSrc := locSrc ++ s!"def locs{j} : List (Nat × Nat × Nat × Nat) :=\n  [" ++
        ",\n   ".intercalate (locs.extract (j * locChunk) ((j + 1) * locChunk)).toList ++ "]\n\n"
    let locMod := s!"X86.Code.F.{f.short}"
    writeFile out s!"X86/Code/Loc/{f.short}.lean" <|
      header (s!"The source locations of `{f.demangled}`'s directives (`{locMod}.code`), written by `lake exe ingest` " ++
        "from rustc's `.loc` directives: data beside the code, not part of it.") [] ++
      s!"namespace {locMod}\n\n@[expose] public section\n\n" ++
      s!"/-- The source files `locs` names, by index. -/\ndef locFiles : List String :=\n  [" ++
        ",\n   ".intercalate (locFiles.toList.map (·.quote)) ++ "]\n\n" ++ locSrc ++
      "/-- `(k, file, line, column)`: from directive `k` of `code` on, the location is `locFiles[file]`'s line and " ++
        "column, until the next entry. -/\n" ++
      s!"def locs : List (Nat × Nat × Nat × Nat) := List.flatten [{", ".intercalate ((List.range nChunks).map (s!"locs{·}"))}]\n\n" ++
      s!"end\n\nend {locMod}\n"
    fnMods := fnMods.push f.short
  -- Data.
  let mut dataSrc := ""
  let mut dataPieces : Array String := #[]
  let mut dataLens : Array Nat := #[]
  for h : k in [0:items.size] do
    let (item, ds) := items[k]
    let mut dirs : Array (String × String) :=
      #[(s!"@Kraken.Directive.label Instr ConstExpr {(rename item.label).quote}", s!"{rename item.label}:")]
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
          let src := mapLocalTokens rename src
          let p ← try Kraken.X64.Parser.parse src catch e => throw <| IO.userError s!"{item.label}: {src}: {e}"
          let [dir] := p | throw <| IO.userError s!"{item.label}: {src}"
          dirs := dirs.push (← IO.ofExcept (directiveSrc env dir), src)
    dataLens := dataLens.push dirs.size
    let doc := s!"/-- `{rename item.label}` (`{item.label}` in the assembly). -/\n"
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
  let padDefs := String.join (gaps.toList.zipIdx.map fun (n, k) => if n == 0 then "" else
    s!"/-- The {n} bytes after `{nlabs[k]!}` in the binary, as zeros. -/\n" ++
      s!"def pad{k} : List Directive := [@Kraken.Directive.byteArray Instr ConstExpr ⟨Array.replicate {n} 0⟩]\n\n")
  let hashDefs := s!"/-- The SHA-256 of the assembly the program is read from (`fv-binary.lock`). -/\n" ++
    s!"def asmSha256 : String := {asmHash.quote}\n\n/-- The SHA-256 of the binary linked from it. -/\n" ++
    s!"def binarySha256 : String := {binHash.quote}\n\n"
  let tlsSrc := ", ".intercalate (tpoffs.toList.map fun (l, v) => s!"({l.quote}, ({v} : Int64))")
  let tlsDefs := "/-- The thread-local symbols' offsets from the thread pointer in the binary (`sym@TPOFF`). -/\n" ++
    s!"def tlsOffsets : List (String × Int64) := [{tlsSrc}]\n\n" ++
    "/-- A thread-local symbol's offset from the thread pointer in the binary, any other label's 0. -/\n" ++
    "def tpoffs (l : String) : Int64 := ((tlsOffsets.find? (·.1 == l)).map (·.2)).getD 0\n\n"
  let fnPieces := fnMods.map fun s => s!"⟨\".text.\" ++ X86.Code.F.{s}.sym, true, 4, X86.Code.F.{s}.code⟩"
  let trapPieces := (traps.toList.zipIdx.filter fun (t, _) => !external.contains t).map fun (t, k) =>
    s!"⟨{(".text." ++ t).quote}, true, 4, trap{k}⟩"
  -- The program's pieces: their terms, lengths and labels (with their indices in the piece).
  let mut parts : Array (String × Nat × Array (String × Nat)) := #[]
  for h : q in [0:core.size] do
    let f := core[q]
    let labs := (f.prog.zipIdx.filterMap fun (d, j) => match d with | .label l => some (l, j) | _ => none)
    parts := parts.push (s!"X86.Code.F.{fnMods[q]!}.code", f.prog.size, labs)
  -- Each piece's size, an instruction counted one byte, and its proof (`X86.usizes`).
  let mut sizes : Array (Nat × String) := core.map fun f => (f.prog.foldl (· + usizeOf ·) 0, "by decide +kernel")
  for h : k in [0:traps.size] do
    parts := parts.push (s!"trap{k}", 2, #[(traps[k], 0)])
    sizes := sizes.push (2, "by decide +kernel")
  let mut dataPart : Array Nat := #[]
  for h : k in [0:items.size] do
    let (item, ds) := items[k]
    dataPart := dataPart.push parts.size
    parts := parts.push (s!"X86.Code.Data.d{k}", dataLens[k]!, #[(rename item.label, 0)])
    let pf := match computed.find? (item.label.endsWith ·.1) with
      | some (_, term) => s!"(usizes_computed _ _).trans {term}_size"
      | none => "by decide +kernel"
    sizes := sizes.push (sizeOf ds, pf)
    if gaps[k]! > 0 then
      parts := parts.push (s!"pad{k}", 1, #[])
      sizes := sizes.push (gaps[k]!, s!"usizes_pad {gaps[k]!}")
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
      "C library's functions are traps in `prog`, undefined in `pieces`; `prog`'s data in the binary's order, the " ++
      "bytes between two items zeros (`pad<k>`), so that every item can sit at its address in the binary.")
      ("Kraken.X64.Syntax" :: "X86.Code.Data" :: (fnMods.map (s!"X86.Code.F.{·}")).toList) ++
    s!"namespace X86.Code\n\n@[expose] public section\n\n{hashDefs}{tlsDefs}{trapDefs}{padDefs}{suffixes}" ++
    "/-- The program. -/\n" ++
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
      s!"(List.sum_lengths_take_succ (List.getElem?_of_drop (a := {parts[q - 1]!.1}) p{q - 1}_drop) " ++
        s!"p{q - 1}_sum).trans p{q - 1}_end"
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
    s!"/-- The index of the first data piece: the data pieces are `ps{core.size + traps.size}`. -/\n" ++
    s!"abbrev dataIdx : Nat := {core.size + traps.size}\n\n" ++
    s!"/-- Where the data pieces start. -/\nabbrev dataOffset : Nat := p{core.size + traps.size}Offset\n\n" ++
    s!"/-- The data pieces. -/\nabbrev dataPieces : List (List Directive) := ps{core.size + traps.size}\n\n" ++
    s!"theorem data_drop : ps0.drop dataIdx = dataPieces := p{core.size + traps.size}_drop\n\n" ++
    s!"theorem data_sum : ((ps0.take dataIdx).map List.length).sum = dataOffset := p{core.size + traps.size}_sum\n\n" ++
    "end\n\nend X86.Code\n"
  -- Each trap's placement, by its label, so that proofs do not name a piece's index.
  let mut trapsPlaced := ""
  for h : k in [0:traps.size] do
    let q := core.size + k
    trapsPlaced := trapsPlaced ++ s!"/-- Where `{traps[k]}`'s trap sits in the program. -/\n" ++
      s!"abbrev Trap.{traps[k]}.offset : Nat := p{q}Offset\n\n" ++
      s!"/-- `{traps[k]}`'s trap is placed where it sits. -/\n" ++
      s!"theorem Trap.{traps[k]}.placed [Host] (h : Host.prog = prog) :\n" ++
      s!"    Placed [.label {traps[k].quote}, .byteArray (ByteArray.mk #[15, 11])] Trap.{traps[k]}.offset :=\n" ++
      s!"  Placed.of_labelsAt (by rw [h]; exact labels_ok) (by rw [h]; exact p{q}_in)\n\n"
  writeFile out "X86/Code/Traps.lean" <|
    header "Where each trap sits in the program, by its label, written by `lake exe ingest`." ["X86.Code.Placed"] ++
    s!"namespace X86.Code\n\n@[expose] public section\n\n{trapsPlaced}end\n\nend X86.Code\n"
  -- The image (the read-only items) and the writable statics: each item's key, label, directives, address in the
  -- binary and alignment, a balanced tree.
  let aligns := items.map fun x => DataItem.align x.1
  let keyedOf (w : Bool) : Array (Nat × Nat) := Id.run do
    let mut acc := #[]
    for h : k in [0:items.size] do
      if items[k].1.writable == w then
        acc := acc.push (nlabs[k]!.toUTF8.data.foldl (fun acc b => acc * 256 + b.toNat) 0, k)
    return acc.qsort fun a b => a.1 < b.1
  let dsorted := keyedOf false
  let wsorted := keyedOf true
  -- Each writable static's directives by its demangled name, so that proofs name no item index.
  let wdem ← demangle (wsorted.map fun (_, k) => labs[k]!)
  let staticDefs := String.join ((wsorted.toList.zip wdem.toList).map fun ((_, k), d) =>
    s!"/-- `{nlabs[k]!}`'s directives. -/\nabbrev Static.{shortOf d} : List Directive := X86.Code.Data.d{k}\n\n")
  let rec dtree (ks : Array (Nat × Nat)) (lo hi : Nat) (fuel : Nat) : String :=
    match fuel with
    | 0 => ".leaf"
    | fuel + 1 =>
      if lo ≥ hi then ".leaf" else
        let mid := (lo + hi) / 2
        let (key, k) := ks[mid]!
        s!"(.node {dtree ks lo mid fuel} {key} {nlabs[k]!.quote} X86.Code.Data.d{k} {addrs.getD labs[k]! 0} " ++
          s!"{aligns[k]!} {dtree ks (mid + 1) hi fuel})"
  writeFile out "X86/Code/Image.lean" <|
    header ("The program's data as loaded, written by `lake exe ingest`: each item's label, directives, address in " ++
      "the binary and alignment (`X86.DataTree`), and `ImageLoaded`.") ["X86.Code.Data", "X86.Spec.Image"] ++
    s!"namespace X86.Code

open X86

@[expose] public section

" ++
    s!"/-- The read-only data items (not compiled: only the kernel reads it). -/
" ++
    s!"noncomputable def image : DataTree :=
  {dtree dsorted 0 dsorted.size 64}

" ++
    "/-- The writable statics (`.data`, `.bss`), with their initial directives: not in the image, since the program " ++
    "writes them (the pool's) or its caller does (the thread count). -/
" ++
    s!"noncomputable def statics : DataTree :=
  {dtree wsorted 0 wsorted.size 64}

" ++
    "/-- Every data item of the program at its label: the loaded image. It is read-only: a function's write that " ++
    "misses it keeps it (`X86.Loaded.of_sameOutside`). -/
" ++
    "def ImageLoaded [Host] (m : MachineData) : Prop := Loaded image m.dmem

" ++
    "/-- Every item's address in the binary is aligned as its `.p2align` asks. -/
" ++
    "theorem image_aligned : image.aligned = true := by decide +kernel

" ++
    "theorem statics_aligned : statics.aligned = true := by decide +kernel

" ++ staticDefs ++ "
end

end X86.Code
"
  -- A host with every data item at its address in the binary: instructions a byte each, the first data item at its
  -- address; the pieces' sizes in that layout, piece after piece.
  let first := core.size + traps.size
  let mut cum : Array Nat := #[0]
  for (n, _) in sizes do cum := cum.push (cum.back! + n)
  let ub := "((unitLayout 0).apply prog).sizeBefore"
  let mut hx := ""
  for h : q in [0:parts.size] do
    hx := hx ++ s!"theorem s{q} : usizes {parts[q].1} = {sizes[q]!.1} := {sizes[q]!.2}\n\n"
  hx := hx ++ s!"theorem u0 : {ub} p0Offset = 0 := by simp [Kraken.Executable.sizeBefore]\n\n"
  for h : q in [0:parts.size] do
    let next := if q + 1 < parts.size then s!"p{q + 1}Offset" else s!"{off}"
    hx := hx ++ s!"theorem u{q + 1} : {ub} {next} = {cum[q + 1]!} := by\n" ++
      s!"  have h := sizeBefore_span (unitLayout 0) p{q}_in fun d _ k => unit_size 0 d k\n" ++
      s!"  rw [p{q}_end, u{q}, s{q}] at h\n  exact h\n\n"
  let a0 := addrs.getD labs[0]! 0
  hx := hx ++ s!"/-- The first data item's address in the binary. -/\nabbrev dataBase : Nat := {a0}\n\n" ++
    s!"/-- The code's and the traps' bytes in the unit layout. -/\nabbrev codeBytes : Nat := {cum[first]!}\n\n" ++
    "/-- The data pieces' bytes in the unit layout. -/\n" ++
    s!"abbrev dataBytes : Nat := {cum[parts.size]! - cum[first]!}\n\n" ++
    s!"/-- The unit layout's size before the data pieces. -/\n" ++
    s!"theorem u_data : {ub} dataOffset = codeBytes := u{first}\n\n" ++
    s!"/-- The unit layout's size of the whole program. -/\n" ++
    s!"theorem u_end : {ub} {off} = codeBytes + dataBytes := u{parts.size}\n\n"
  hx := hx ++ s!"theorem prog_length : prog.length = {off} := by decide +kernel\n\n" ++
    s!"theorem unit_lt : {ub} prog.length < 2 ^ 64 := by\n  rw [prog_length, u{parts.size}]\n  decide\n\n" ++
    "/-- Instructions of a byte each, the first data item at its address in the binary, the thread-local symbols at " ++
    "their offsets in the binary. -/\n" ++
    s!"@[instance_reducible] noncomputable def host0 : Host := unitHost prog p{first}Offset (Int64.ofNat {a0}) " ++
      "unit_lt tpoffs\n\n/-- `host0`'s thread-local symbols are the binary's. -/\n" ++
      "theorem host0_tpoff : host0.tpoff = tpoffs := rfl\n\nsection\n\nattribute [local instance] host0\n\n"
  for h : k in [0:items.size] do
    let q := dataPart[k]!
    let rws := if q == first then s!"u{q}" else s!"u{q}, u{first}"
    hx := hx ++
      s!"theorem at{k} : Labels.label {nlabs[k]!.quote} = Int64.ofNat {addrs.getD labs[k]! 0} :=\n" ++
      s!"  (label_of_labelsAt labels_ok p{q}_in rfl).trans ((unitHost_addrOf _).trans (by\n" ++
      s!"    rw [{rws}]\n    exact ofNat_sub_add (by decide)))\n\n"
  -- Each trap's label in `host0`, by its unit-layout offsets: distinct traps' labels differ by `decide`.
  for h : k in [0:traps.size] do
    let q := core.size + k
    hx := hx ++
      s!"/-- `{traps[k]}`'s label in `host0`. -/\n" ++
      s!"theorem Trap.{traps[k]}.addr : Labels.label {traps[k].quote} = " ++
      s!"Int64.ofNat {a0} - Int64.ofNat {cum[first]!} + Int64.ofNat {cum[q]!} :=\n" ++
      s!"  (label_of_labelsAt labels_ok p{q}_in rfl).trans ((unitHost_addrOf _).trans (by rw [u{q}, u{first}]))\n\n"
  let rec ptree (ks : Array (Nat × Nat)) (lo hi : Nat) (fuel : Nat) : String :=
    match fuel with
    | 0 => "True.intro"
    | fuel + 1 =>
      if lo ≥ hi then "True.intro" else
        let mid := (lo + hi) / 2
        s!"(And.intro {ptree ks lo mid fuel} (And.intro at{ks[mid]!.2} {ptree ks (mid + 1) hi fuel}))"
  hx := hx ++ s!"theorem host0_atBinary : image.AtBinary :=\n  {ptree dsorted 0 dsorted.size 64}\n\n" ++
    s!"theorem host0_staticsAtBinary : statics.AtBinary :=\n  {ptree wsorted 0 wsorted.size 64}\n\nend\n\n" ++
    "/-- **A host has every data item at its address in the binary**, so that the items' alignments (and every " ++
    "other fact of the binary's data addresses) hold together (`image_aligned`, `X86.DataTree.AtBinary.aligned`). " ++
    "-/\ntheorem host_exists : ∃ H : Host, H.prog = prog ∧ (letI := H; image.AtBinary) :=\n" ++
    "  ⟨host0, rfl, host0_atBinary⟩\n\n"
  writeFile out "X86/Code/HostExists.lean" <|
    header ("A host with every data item at its address in the binary, written by `lake exe ingest`: instructions " ++
      "a byte each (`X86.unitHost`), the pieces' sizes in that layout piece after piece (`s<q>`, `u<q>`).")
      ["X86.Code.Placed", "X86.Code.Image"] ++
    s!"namespace X86.Code\n\nopen X86\n\n@[expose] public section\n\n{hx}end\n\nend X86.Code\n"
  IO.println
    s!"{core.size} functions, {traps.size} traps, {items.size} data items ({gaps.foldl (· + ·) 0} bytes between)"

public def main (args : List String) : IO UInt32 := do
  let record := args.contains "--record"
  match args.filter (· != "--record") with
  | [asm] => run asm "." record *> pure 0
  | [asm, out] => run asm out record *> pure 0
  | _ => IO.eprintln "usage: ingest [--record] ASM [OUT]" *> pure 2
