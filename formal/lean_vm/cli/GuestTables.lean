import LeanVM.Guest.Compiled.Input
import LeanVM.Compiler.Complete.Count
import LeanVM.Guest.CoreRef
import LeanVM.Guest.Data.Names
import LeanVM.Guest.Data.Functions
import LeanVM.Guest.PlaceCode

/-!
# `guest-tables`: the back end's tables of the guest

Places the guest (the back end's input as `guest-traced` makes it, `GuestInput.input`) natively and
writes, by compiled function index `j` (`j = i + 1` for entry `i` of the input, `0` for
`__jump_tables`):

* `LeanVM/Guest/Deployed/Data.lean`: the frame sizes (`placeProgram`'s `frameSize`; `main`'s
  without the jump tables), `mainCells` (`main`'s frame size, where the jump tables start),
  `jtSlots` (the jump tables' slots, `guestSlots.size`), the path maxima
  (`Complete.ofCnt (Complete.pmaxP keyed pf)`), the function whose `match`es count their arms
  separately (`armFn`, `main_loop2`'s index), its arms (`Complete.armsP true`) and the most a path
  through its body passes of them (`armMax`);
* with `--decoder`, the decoder's tables: `LeanVM/Guest/DecoderTables/GuestTables.lean`, each
  function's entry pc (`Data.functions`), number of arguments and of return words, and self cell (past
  the arguments for a registered loop helper, `0` else), literals of the decoder program; and `LeanVM/Guest/Deployed/Places.lean`
  with `Deployed/Places/Rows{k}.lean`, each function's place codes, one per value index
  (`PlaceCode.codeOf`), the specification the decoder's frame reads are checked against.

`lake exe guest-tables [--decoder] [--check]` writes them, or with `--check` writes nothing and
fails when a file differs.
-/

open LeanVM.Guest LeanVM.Core LeanVM.Compiler LeanVM.Guest.Compiled LeanVM.Guest.Compiled.GuestInput

namespace GuestTables

def outPath : System.FilePath := "LeanVM/Guest/Deployed/Data.lean"

/-- The function whose `match`es count their arms separately. -/
def armedId : FnId := fn_idx% «main_loop2»

/-- Entry `tf`'s place codes, one per value of its core function (`V.n k` for `k` below their
number, `Fn.numbering`), `0` for a value of no place. Fails on a place no code holds. -/
def placeRow (tf : TracedFn) (pf : Placed) : Except String (List Nat) :=
  (List.range tf.core.numbering.2.size).mapM fun k =>
    match codeOf pf.locs[V.n k]? with
    | some c => pure c
    | none => throw s!"{pf.fn.name}: value {k}'s place has no code"

/-- The most a path through `ss` passes of the separately counted arms `acs`, at opcode `k`
(`Deployed.costMaxW`). -/
partial def armMaxW (acs : List (Nat × List (List Nat))) (k : Nat) : List Stmt → Nat
  | [] => 0
  | .ite _ z n :: ss => max (armMaxW acs k z) (armMaxW acs k n) + armMaxW acs k ss
  | .match_ x arms :: ss =>
    let key := match acs.find? (·.1 == x.idx) with
      | some (_, cs) => cs.foldr (fun l m => max (l.getD k 0) m) 0
      | none => 0
    key + arms.foldr (fun a m => max (armMaxW acs k a) m) 0 + armMaxW acs k ss
  | _ :: ss => armMaxW acs k ss

/-- The back end's tables, by compiled function index. -/
structure Out where
  frameSizes : List Nat
  mainCells : Nat
  jtSlots : Nat
  pmax : List (List Nat)
  armFn : Nat
  armMax : List Nat
  arms : List (List (Nat × List (List Nat)))
  args : List Nat
  rets : List Nat
  /-- Each function's self cell: `2 + ` its number of arguments for a registered loop helper, `0` else. -/
  selfCells : List Nat
  /-- The place codes, `0` for a value of no place. -/
  places : List (List Nat)

def tablesOf (P : List TracedFn) : Except String Out := do
  let (pls, tables) ← placeProgram P
  unless pls.length == P.length do throw "not every function placed"
  let loops := loopTable P
  let armed := (P.zipIdx.filter (·.1.core.id == armedId)).map (·.2 + 1)
  let armFn := armed.headD 0
  let pairs := P.zip pls
  let arms := (List.range (pairs.length + 1)).map fun j =>
    if j == armFn && j != 0 then
      match pairs[j - 1]? with
      | some (tf, pf) => Complete.armsP true tf pf
      | none => []
    else []
  let armRow := arms.getD armFn []
  let armMax := if armFn == 0 then List.replicate 6 0 else
    (List.range 6).map fun k => armMaxW armRow k ((P.getD (armFn - 1) default).core.body)
  let places ← pairs.mapM fun (tf, pf) => placeRow tf pf
  return {
    frameSizes := 0 :: pls.map (·.fn.frameSize)
    mainCells := ((pls.head?).map (·.fn.frameSize)).getD 0
    jtSlots := tables.len
    pmax := [] :: pairs.zipIdx.map fun ((_, pf), i) =>
      Complete.ofCnt (Complete.pmaxP (i + 1 == armFn) pf)
    armFn, armMax
    arms := arms.take (if armFn == 0 then 0 else armFn + 1)
    args := 0 :: P.map (·.core.params.length)
    rets := 0 :: P.map (·.rets)
    selfCells := 0 :: P.map fun tf =>
      if (loops[tf.core.id]?).any (·.registered) then 2 + tf.core.params.length else 0
    places := [] :: places }

/-! ## The module -/

def listText (l : List String) : String := "[" ++ ", ".intercalate l ++ "]"

def natsText (l : List Nat) : String := listText (l.map toString)

def dataText (o : Out) : String :=
  let armDefs := String.join ((o.arms.getD o.armFn []).zipIdx.map fun ((_, cs), k) =>
    s!"/-- Function {o.armFn}'s counted `match` {k}: its arms' counts. -/\ndef arms{o.armFn}_{k} : List (List Nat) :=\n  (" ++
      " ::\n    ".intercalate (cs.map natsText) ++ " :: [])\n\n")
  let armRow (r : List (Nat × List (List Nat))) (j : Nat) : String :=
    listText (r.zipIdx.map fun ((x, _), k) => s!"({x}, arms{j}_{k})")
  "/-\n  LeanVM.Guest.Deployed.Data\n\n  Generated by `lake exe guest-tables` (lean_vm/cli/GuestTables.lean); do not edit.\n" ++
  "  The back end's tables of the guest, by compiled function index.\n-/\n\nmodule\n\n" ++
  "/-!\nThe guest placed by the back end (`placeProgram guestTraced`), by compiled function index `j`:\n" ++
  "function `j` is entry `j - 1` of the back end's input, `0` is `__jump_tables`, which has no frame\n" ++
  "of its own (it runs in `main`'s).\n-/\n\n" ++
  "namespace LeanVM.Guest.Deployed.Data\n\nset_option maxRecDepth 100000\n\n@[expose] public section\n\n" ++
  "/-- Frame sizes by compiled function index: the back end's frame size of each function, `main`'s\n" ++
  "without the jump tables. -/\n" ++
  s!"def frameSizes : List Nat := {natsText o.frameSizes}\n\n" ++
  "/-- `main`'s cells, below the jump tables' slots. -/\n" ++
  s!"abbrev mainCells : Nat := {o.mainCells}\n\n" ++
  "/-- The jump tables' slots (`guestSlots.size`). -/\n" ++
  s!"abbrev jtSlots : Nat := {o.jtSlots}\n\n" ++
  "/-- The most instructions of each opcode (in the order of `Opcode`) a path through each function's\n" ++
  "body runs, its callees apart, by compiled function index (`Complete.pmaxP`), the arms of\n" ++
  "`armFn`'s `match`es counted apart. -/\n" ++
  "def pmax : List (List Nat) := [\n  " ++ ",\n  ".intercalate (o.pmax.map natsText) ++ "]\n\n" ++
  "/-- The function whose `match`es count their arms separately (`0`: none). -/\n" ++
  s!"def armFn : Nat := {o.armFn}\n\n" ++
  "/-- The most a path through its body passes of those arms, per opcode, in the order of `Opcode`. -/\n" ++
  s!"def armMax : List Nat := {natsText o.armMax}\n\n" ++
  armDefs ++
  "/-- The per-arm counts, by function (`Complete.armsP`): function `j`'s entry is a list of\n" ++
  "`(x, costs)`, the `match` on value `x` with arm `k` at most `costs[k]` instructions of each opcode\n" ++
  "from its segment to the join, the callees' apart. -/\n" ++
  "def arms : List (List (Nat × List (List Nat))) := " ++
  (if o.arms.isEmpty then "[]" else
    "[\n  " ++ ",\n  ".intercalate (o.arms.zipIdx.map fun (r, j) => armRow r j) ++ "]") ++
  "\n\nend\nend LeanVM.Guest.Deployed.Data\n"

/-- A long definition of data is split once its text is longer than this. -/
def maxDef : Nat := 24000

/-- A module of rows is closed once longer than this. -/
def maxFile : Nat := 400000

/-- A list literal, as a chain of `::` when long (the elaborator's depth). -/
def natList (l : List Nat) : String :=
  if l.length < 32 then natsText l else "(" ++ " :: ".intercalate (l.map toString) ++ " :: [])"

/-- `def name : List Nat`, in parts `name_c{i}` once longer than `maxDef`. -/
def natDefs (doc name : String) (l : List Nat) : String := Id.run do
  let mut parts : Array (List Nat) := #[]
  let mut cur : Array Nat := #[]
  let mut size := 0
  for x in l do
    let w := (toString x).length + 4
    if size + w > maxDef && !cur.isEmpty then
      parts := parts.push cur.toList
      cur := #[]
      size := 0
    cur := cur.push x
    size := size + w
  parts := parts.push cur.toList
  if parts.size == 1 then
    return s!"/-- {doc} -/\ndef {name} : List Nat := {natList l}\n\n"
  let names := (List.range parts.size).map (s!"{name}_c{·}")
  return String.join ((parts.toList.zip names).map fun (p, n) =>
      s!"/-- Part of `{name}`. -/\ndef {n} : List Nat := {natList p}\n\n") ++
    s!"/-- {doc} -/\ndef {name} : List Nat :=\n  List.flatten {listText names}\n\n"

def genHeader (mod what : String) : String :=
  s!"/-\n  {mod}\n\n  Generated by `lake exe guest-tables --decoder` (lean_vm/cli/GuestTables.lean); do not edit.\n  {what}\n-/\n\nmodule\n\n"

/-- `LeanVM/Guest/DecoderTables/GuestTables.lean`: the decoder's literal tables. -/
def tablesText (entries : List Nat) (o : Out) : String :=
  let arr (name doc : String) (l : List Nat) : String :=
    natDefs doc s!"{name}List" l ++
      s!"/-- {doc} An array (reducible: the compiler's literal rule reads its list). -/\n" ++
      s!"abbrev {name} : Array Nat := {name}List.toArray\n\n"
  genHeader "LeanVM.Guest.DecoderTables.GuestTables" "The guest decoder's literal tables." ++
  "/-!\n# The guest decoder's tables\n\n" ++
  s!"For each of the guest's {entries.length} compiled functions `j`: its entry pc, its number of arguments and of\n" ++
  "return words, and its self cell (a registered loop helper's frame holds its own pointer past its\n" ++
  "arguments, `0` for another function). Literals of the decoder\n" ++
  "program (`Rule.literalNats`); `GuestTablesCheck.lean` proves the entries and the argument counts\n" ++
  "`(fnOf j).entryPc` and `(coreOf j).params.length`, `Guest/Compiled/DecoderTables.lean` the return\n" ++
  "counts and the self cells the back end's input's.\n-/\n\n" ++
  "namespace LeanVM.Guest.DecoderTables\n\nset_option maxRecDepth 100000\n\n@[expose] public section\n\n" ++
  arr "guestEntries" "Each function's entry pc (`(fnOf j).entryPc`)." entries ++
  arr "guestArgCounts" "Each function's number of arguments (`(coreOf j).params.length`)." o.args ++
  arr "guestRetCounts" "Each function's number of return words (the back end's input's)." o.rets ++
  arr "guestSelfCells" "Each function's self cell: past its arguments for a registered loop helper, `0` else (the back end's input's)." o.selfCells ++
  "end\n\nend LeanVM.Guest.DecoderTables\n"

/-- The modules of the place codes, by path: `Deployed/Places/Rows{k}.lean` each `rows{k}`, a run
of rows (a `data%` literal), and `Deployed/Places.lean` their concatenation `rows`. -/
def placesFiles (o : Out) : List (String × String) := Id.run do
  let rowsHead (k : Nat) : String :=
    genHeader s!"LeanVM.Guest.Deployed.Places.Rows{k}" "Some of the guest's functions' place codes." ++
    "public meta import LeanVM.Compiler.DataLit\nmeta import LeanVM.Guest.DataLit\n\n" ++
    "namespace LeanVM.Guest.Deployed.Places\n\nset_option maxRecDepth 100000\n\n@[expose] public section\n\n"
  let rowsTail := "end\n\nend LeanVM.Guest.Deployed.Places\n"
  let mut files : Array (String × String) := #[]
  let mut items : Array String := #[]
  let mut size := 0
  let mut first := 0
  for (r, j) in o.places.zipIdx do
    let item := natsText r
    items := items.push item
    size := size + item.length
    if size > maxFile || j + 1 == o.places.length then
      let k := files.size
      files := files.push (s!"Places/Rows{k}.lean", rowsHead k ++
        s!"/-- Functions {first} to {j}'s place codes. -/\ndata_lit rows{k} : List (List Nat) :=\n  data% [" ++
        ",\n   ".intercalate items.toList ++ "]\n\n" ++ rowsTail)
      items := #[]
      size := 0
      first := j + 1
  let n := files.size
  let imports := String.join ((List.range n).map (s!"public import LeanVM.Guest.Deployed.Places.Rows{·}\n"))
  files := files.push ("Places.lean",
    genHeader "LeanVM.Guest.Deployed.Places" "The guest's functions' place codes." ++ imports ++
    "public meta import LeanVM.Compiler.DataLit\n" ++
    "\n/-!\nThe guest placed by the back end (`placeProgram guestTraced`), by compiled function index `j`:\n" ++
    "row `j` holds function `j`'s place codes (`PlaceCode.codeOf`), one per value index, `0` for a value\n" ++
    "of no place; row `0` (`__jump_tables`) is empty. `Cpl.placesOk` checks them against the placement.\n-/\n\n" ++
    "namespace LeanVM.Guest.Deployed.Places\n\n@[expose] public section\n\n" ++
    "/-- Each function's place codes, by compiled function index. -/\ndata_lit rows : List (List Nat) :=\n  " ++
    " ++ ".intercalate ((List.range n).map (s!"rows{·}")) ++ "\n\nend\n\nend LeanVM.Guest.Deployed.Places\n")
  return files.toList

def placesDir : System.FilePath := "LeanVM/Guest/Deployed"

def guestTablesPath : System.FilePath := "LeanVM/Guest/DecoderTables/GuestTables.lean"

/-- Write or check the decoder's files, the stale `Places/Rows{k}.lean` removed. -/
def decoderFiles (o : Out) (check : Bool) : IO Bool := do
  let entries := Data.functions.map (·.entryPc)
  let files := (guestTablesPath, tablesText entries o) :: (placesFiles o).map fun (p, t) => (placesDir / p, t)
  let rowsDir := placesDir / "Places"
  let existing ← if ← rowsDir.isDir then
      pure <| (← rowsDir.readDir).toList.filterMap fun e =>
        if e.fileName.endsWith ".lean" then some (rowsDir / e.fileName) else none
    else pure []
  let mut ok := true
  for (path, text) in files do
    let old ← if ← path.pathExists then IO.FS.readFile path else pure ""
    if old != text then
      if check then
        IO.eprintln s!"{path} is stale: run lake exe guest-tables --decoder"
        ok := false
      else
        if let some d := path.parent then IO.FS.createDirAll d
        IO.FS.writeFile path text
  for p in existing.filter fun p => !files.any (·.1 == p) do
    if check then
      IO.eprintln s!"{p} is not generated"
      ok := false
    else IO.FS.removeFile p
  return ok

end GuestTables

open GuestTables in
def main (args : List String) : IO UInt32 := do
  let P ← input
  let o ← IO.ofExcept (tablesOf P)
  match args with
  | ["--decoder"] | ["--decoder", "--check"] =>
      let ok ← decoderFiles o (args.contains "--check")
      IO.println s!"the decoder's tables: {o.places.length} functions, {(o.places.map (·.length)).sum} place codes, {(o.selfCells.filter (· != 0)).length} registered helpers"
      return if ok then 0 else 1
  | [] | ["--check"] =>
      let text := dataText o
      if args.contains "--check" then
        if !(← outPath.pathExists) || (← IO.FS.readFile outPath) != text then
          IO.eprintln s!"{outPath} is stale: run lake exe guest-tables"
          return 1
      else
        if let some d := outPath.parent then IO.FS.createDirAll d
        IO.FS.writeFile outPath text
      IO.println s!"{outPath}: {o.frameSizes.length} functions, main's cells {o.mainCells}, {o.jtSlots} slots, arms of function {o.armFn}"
      return 0
  | _ =>
      IO.eprintln "usage: guest-tables [--decoder] [--check]"
      return 2
