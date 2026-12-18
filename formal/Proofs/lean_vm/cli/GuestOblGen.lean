import LeanVMTests.Guest.CoreDataCheck
import LeanVM.Compiler.Sound.Obl.Check

/-!
# `guest-oblgen`: the guest's data of the soundness obligations

The back end's obligations at the guest (`Guest/Compiled/Obl/`) are proved by hand over a few tables of
guest functions and by kernel evaluation over runs of them. This writes, from the guest's core
program (`Data.coreFunctions`, read from the `.olean`s of `LeanVM.Guest.CoreData`) and its
functions' compiler and stable names (`Data/NameStrings.lean`: function `j`, of id `j + 1`, is named
`N.«s»` where `I.«s» = j`), what of that depends on the guest's numbering:

* `Obl/GuestXTab.lean`: the `ext` families, `mainTab` (the `opening_queries` specializations, their
  shapes and loop helpers from B1's `openingQueriesLoops`, each body checked to call its loop),
  `loopTab` (those loop helpers), `lqTab` (the `level_queries` specializations, the specialization
  each calls and the statement of the call), `osTab` (`open_stacked__L{m}` and their sites: each
  top-level dispatch into `level_queries` with the last dispatch into `level_positions` before it,
  the last `match` on the same selector before that, and each arm's squeeze count, the `g^S` that
  arm copies into `level_positions`' argument `9`);
* in `Obl/GuestX.lean` the list `xTab`, and in `Obl/GuestTab.lean` the lists `guestXIdx` (the
  families' indices) and `vsIdx` (`verify_sub`): each declaration replaced whole, up to the blank
  line after it, the rest of the file untouched;
* `Obl/Eval/E{kk}.lean`: the analysis over runs of functions, the runs starting at the functions
  `anchors` names by stable name;
* `Obl/Eval/XMain.lean`, `XLoop0/1`, `XLq`, `XOs0/1`: the families' checks over runs of entries;
* `Obl/Eval/Misc.lean`: `verify_sub`'s analysis with its facts and the count of functions;
* `Obl/Eval/All.lean`: the runs assembled (`guest_chk_all`, `mainTab_ok`, `loopTab_ok`,
  `lqTab_ok`, `osTab_ok`).

The hand-written facts are about functions the generator is told the stable names of (`handFacts`,
`postNames`, every key of `guestTab`, read from `GuestTab.lean`): a name the guest no longer has
fails here, naming the fact, as does a function of `tabFamilies` with no entry in `guestTab`.
A run's anchor the guest no longer has merges its run into the one before, and is reported.

`lake exe guest-oblgen --check` writes nothing and fails when a file differs, or when `Eval/` holds
a file not written here. Run under `lake env` (as `lake exe` does) after the core data and
`B1.Opening.QueriesLoops` are built (`scripts/regen-guest.sh`, step `backend`).
-/

open Lean LeanVM.Core
open LeanVMTests.Guest.CoreData (R list fn nat str app bad unfold)
open LeanVM.Compiler.Obl (lowBits log2Exact)

namespace GuestOblGen

def oblDir : System.FilePath := "LeanVM/Guest/Compiled/Obl"
def evalDir : System.FilePath := oblDir / "Eval"

/-- The hand-written facts' functions, by stable name, with what each fact is. -/
def handFacts : List (String × String) := [
  ("verify_sub", "`vsIdx`, `vsFacts` (GuestTab), `evalVs`, `vs_fn`, `vs_xpre` (Eval/Misc), GuestB1"),
  ("verify_bus_gkr", "`lookTab` (Lookup), `guestXIdx`"),
  ("exponent_tables", "`guestTab_xpost` (Eval/Misc), `ExpPost` (Guest)"),
  ("main_loop2", "`guestTab.pows`, its range checks' bound"),
  ("list_split", "`postIds` (Eval/Misc)"),
  ("log2_ceil_in_the_exponent__L0_L34", "`postIds` (Eval/Misc)")]

/-- The functions with a postcondition in `guestTab` (`Eval/Misc.postIds`), by stable name. -/
def postNames : List String := ["list_split", "log2_ceil_in_the_exponent__L0_L34"]

/-- The families of which every function has an entry in `guestTab` (by its name). -/
def tabFamilies : List String := ["level_positions__L", "open_stacked__L"]

/-- The runs of `Eval/E{kk}`, module by module, by the stable name of each run's first function:
the costly functions alone (`sp_wots`, `main_loop2`), the others in runs of a few seconds. -/
def anchors : List (List String) := [
  ["main", "exponent_tables", "g_power_of_word", "verify_tables", "verify_keccak",
    "ring_switch_target"],
  ["sp_wots"],
  ["verify_sig_lean_sphincs", "statement_digest"],
  ["main_loop2"],
  ["main_loop3", "eq_prefix_run_rev__L7", "rs_eq_rows__L3", "rs_eq_rows__L7", "padding_weight__L22"],
  ["plus_one_run__L32", "block_selector__L28", "index_mle__L28", "keccak_layer__L0",
    "squeeze_point_from__L28"],
  ["child_claim_list_any_loop0", "child_claim_list_last__L13", "child_claim_list_mono_last__L9",
    "da_factors__L6_L7_L128", "level_residual_slow__L44_L8_L2_L55"],
  ["gkr_layer__L3_L0", "decode_query_windows__L14_L2", "level_residual__L6_L4_L2_loop0",
    "level_residual__L16_L6_L3_loop0", "level_residual__L13_L4_L2_loop0"],
  ["decode_query_windows__L20_L8", "level_residual__L19_L6_L3_loop1",
    "level_residual__L21_L6_L3_loop0", "level_residual__L18_L4_L2_loop0",
    "level_residual_sum__L21_L8_L3_L66", "gkr_layer__L0_L1_loop0",
    "level_residual_sum__L17_L4_L4_L36_loop0"]]

/-- `XMain`'s entries per run, `XLoop0/1`'s, `XLq`'s runs, `XOs0/1`'s entries per run. -/
def mainRun : Nat := 10
def loopRun : Nat := 8
def lqRuns : Nat := 4
def osRun : Nat := 1

/-! ## Reading the guest -/

/-- B1's `OqShape`: its four numbers (`base`, `folds`, `leafCells`, `pd`), the specialization's name's. -/
structure Shape where
  ps : List Nat
  deriving BEq

/-- `e` with its outer `let`s and `have`s substituted (a long list literal elaborates to them). -/
partial def zeta : Expr → Expr
  | .letE _ _ v b _ => zeta (b.instantiate1 v)
  | .mdata _ e => zeta e
  | e => e

/-- A list literal, through the `let`s of its elaboration. -/
partial def zlist {α : Type} (f : Expr → R α) (e : Expr) : R (List α) := do
  let e := zeta (← unfold (zeta e))
  match e.getAppFnArgs with
  | (``List.nil, #[_]) => return []
  | (``List.cons, #[_, h, t]) => return (← f (zeta h)) :: (← zlist f t)
  | _ => bad "a list" e

def shape (e : Expr) : R Shape := do
  match ← app e with
  | (`LeanVM.Guest.B1.OqShape.mk, args) =>
      if args.size != 4 then bad "an OqShape" e
      else return ⟨← args.toList.mapM (nat ∘ zeta)⟩
  | _ => bad "an OqShape" e

/-- An entry of `openingQueriesLoops`: the specialization's id, its loop helper's, its shape (the id of its
`opening_first` left out). -/
def loopEntry (e : Expr) : R (FnId × FnId × Shape) := do
  match ← app e with
  | (``Prod.mk, #[_, _, a, b]) =>
    match ← app (zeta b) with
    | (``Prod.mk, #[_, _, l, c]) =>
      match ← app (zeta c) with
      | (``Prod.mk, #[_, _, _, s]) => return (← nat (zeta a), ← nat (zeta l), ← shape (zeta s))
      | _ => bad "a pair" c
    | _ => bad "a pair" b
  | _ => bad "a pair" e

/-- The guest as the generator reads it. -/
structure Guest where
  fns : Array Fn
  /-- Each function's compiler name, by index. -/
  names : Array String
  /-- Each function's stable name, by index. -/
  stable : Array String
  /-- B1's specializations of `opening_queries`: name, loop helper, shape. -/
  loops : List (String × String × Shape)

def defValue (env : Environment) (n : Name) : Except String Expr :=
  match env.find? n with
  | some (.defnInfo d) => .ok d.value
  | _ => .error s!"no definition {n}"

/-- The guest, from the environment of `CoreData` and `B1.Opening.QueriesLoops`. -/
def readGuest (env : Environment) : Except String Guest := do
  let fns ← (list fn (← defValue env `LeanVM.Guest.Data.coreFunctions)).run env
  let count ← (nat (← defValue env `LeanVM.Guest.Data.coreCount)).run env
  unless fns.length == count do throw s!"coreCount {count}, but {fns.length} core functions"
  let some mi := env.getModuleIdx? `LeanVM.Guest.Data.NameStrings | throw "no module Data.NameStrings"
  let some md := env.header.moduleData[mi.toNat]? | throw "no data of Data.NameStrings"
  let iNs := `LeanVM.Guest.Data.I
  let mut slots : Array (Option (String × String)) := Array.replicate count none
  for n in md.constNames do
    if n.getPrefix == iNs then
      if let .str _ s := n then
        let j ← (nat (← defValue env n)).run env
        unless j < count && slots[j]!.isNone do throw s!"Data.I.«{s}» := {j}: not a free index"
        let nm ← (str (← defValue env (`LeanVM.Guest.Data.N ++ .str .anonymous s))).run env
        slots := slots.set! j (some (s, nm))
  for (f, j) in fns.zipIdx do
    unless f.id == j + 1 do throw s!"function {j} has the id {f.id}, not {j + 1}"
  let named ← slots.mapIdxM fun j s? => match s? with
    | some s => pure s
    | none => throw s!"function {j} has no stable name"
  let loops ← (zlist loopEntry (← defValue env `LeanVM.Guest.B1.openingQueriesLoops)).run env
  let names := named.map (·.2)
  let nameOf (f : FnId) : String := names.getD (f - 1) ""
  return ⟨fns.toArray, names, named.map (·.1), loops.map fun (a, l, s) => (nameOf a, nameOf l, s)⟩

/-- The compiler's name of the function of id `f` (index `f - 1`). -/
def Guest.nameOf (G : Guest) (f : FnId) : String := G.names.getD (f - 1) ""


/-! ## The families -/

/-- The functions a block calls, every branch and arm. -/
partial def calls : List Stmt → List FnId
  | [] => []
  | s :: ss =>
    let here := match s with
      | .call f _ _ => [f]
      | .callIf _ f _ => [f]
      | .dispatch _ fs _ _ => fs
      | .ite _ z e => calls z ++ calls e
      | .match_ _ arms => arms.flatMap calls
      | .atom _ | .ret _ => []
    here ++ calls ss

/-- The numbers of a specialization's name `{pre}__L{a}_L{b}…`. -/
def nums (pre name : String) : Option (List Nat) :=
  if name.startsWith (pre ++ "__L") then
    ((name.drop (pre.length + 3)).toString.splitOn "_L").mapM String.toNat?
  else none

/-- A shape's path depth and `base`, the walk's keys. -/
def pdBase (s : Shape) : String := s!"{s.ps.getD 3 0} {s.ps.getD 0 0}"

def pShape (s : Shape) : String := s!"⟨{", ".intercalate (s.ps.map toString)}⟩"

structure Main where
  idx : Nat
  name : String
  shape : Shape
  loop : String
  loopIdx : Nat

structure Lq where
  idx : Nat
  name : String
  main : String
  /-- The statement calling `main`. -/
  site : Nat
  /-- `XSpec.lq`'s numbers: `n odd base d cd`. -/
  spec : String

/-- An `open_stacked` site: the dispatch into `level_queries`, the one into `level_positions`, the
rate's `match`, each arm's squeeze count. -/
abbrev OsSite := Nat × Nat × Nat × List Nat

structure Tables where
  mains : List Main
  loops : List Main
  lqs : List Lq
  os : List (Nat × String × List OsSite)
  vs : Nat
  xIdx : List Nat

def sortBy {α : Type} (f : α → Nat) (l : List α) : List α := l.mergeSort fun a b => f a ≤ f b

/-- The squeeze count arm `arm` copies into `sv`: `S` with the constant `g^S`. -/
def armSqueezes (arm : List Stmt) (sv : V) : Option Nat :=
  arm.findSome? fun
    | .atom (.copy a c) =>
      if a == sv then
        arm.findSome? fun
          | .atom (.const d x) => if d == c then (lowBits x).bind log2Exact else none
          | _ => none
      else none
    | _ => none

def tables (G : Guest) : Except String Tables := do
  let idxOf : Std.HashMap String Nat := G.names.foldl (init := {}) fun m n => m.insert n m.size
  let stableIdx : Std.HashMap String Nat :=
    (List.range G.stable.size).foldl (init := {}) fun m j => m.insert G.stable[j]! j
  let byStable (s : String) : Except String Nat := match stableIdx[s]? with
    | some j => .ok j
    | none => .error s!"no core function of stable name {s}"
  let named (pre : String) : List (Nat × String × Fn) :=
    (List.range G.fns.size).filterMap fun j =>
      if G.names[j]!.startsWith (pre ++ "__L") then some (j, G.names[j]!, G.fns[j]!) else none
  let entryOf (name : String) : Except String (String × Shape) := do
    let some (l, s) := G.loops.lookup name | throw s!"{name} has no entry in openingQueriesLoops"
    unless nums "opening_queries" name == some s.ps do throw s!"{name}'s shape {pShape s}"
    return (l, s)
  let mains ← (named "opening_queries").mapM fun (j, name, f) => do
    let (l, s) ← entryOf name
    let some li := idxOf[l]? | throw s!"{name}'s loop helper {l} is not a core function"
    unless (calls f.body).contains (li + 1) do throw s!"{name} does not call its loop helper {l}"
    return { idx := j, name, shape := s, loop := l, loopIdx := li : Main }
  unless mains.length == G.loops.length do
    throw s!"{mains.length} opening_queries specializations, {G.loops.length} in openingQueriesLoops"
  let loops := sortBy (·.loopIdx) mains
  unless (loops.map (·.loopIdx)).eraseDups.length == loops.length do
    throw "two opening_queries specializations share a loop helper"
  let lqs : List Lq ← (named "level_queries").mapM fun (j, name, f) => do
    let isCall : Stmt → Bool
      | .call g _ _ => (G.nameOf g).startsWith "opening_queries__L"
      | _ => false
    match (List.range f.body.length).filter (fun i => isCall (f.body.getD i (.ret []))) with
    | [i] =>
      let m := match f.body.getD i (.ret []) with
        | .call g _ _ => G.nameOf g
        | _ => ""
      let some ns := nums "level_queries" name | throw s!"{name}: not a specialization"
      let (q, base, d, cd) := (ns.getD 0 0, ns.getD 1 0, ns.getD 4 0, ns.getD 5 0)
      let (n, odd) := if base == 1 then (q / 2, q % 2) else (q, 0)
      let (_, s) ← entryOf m
      unless s.ps.getD 3 0 == d - cd && s.ps.getD 0 0 == base do
        throw s!"{name} calls {m}, not of its path depth and base"
      let spec := s!"{n} {odd} {base} {d} {cd}"
      return ({ idx := j, name, main := m, site := i, spec } : Lq)
    | is => throw s!"{name} calls opening_queries at {is.length} statements, not one"
  let os : List (Nat × String × List OsSite) ← (named "open_stacked").mapM fun (j, name, f) => do
    let callsInto (pre : String) : Stmt → Bool
      | .dispatch _ fs _ _ => !fs.isEmpty && fs.all fun g => (G.nameOf g).startsWith pre
      | _ => false
    let body := f.body.toArray
    let mut sites : List OsSite := []
    for i in List.range body.size do
      let .dispatch x fsQ _ _ := body[i]! | continue
      unless callsInto "level_queries__L" body[i]! do continue
      let some k := (List.range i).reverse.find? fun k => callsInto "level_positions__L" body[k]!
        | throw s!"{name}: the level_queries dispatch at {i} has no level_positions dispatch before it"
      let .dispatch _ _ argsP _ := body[k]! | throw s!"{name}: statement {k}"
      let isMatch : Stmt → Bool
        | .match_ y _ => y == x
        | _ => false
      let some m := (List.range k).reverse.find? fun m => isMatch body[m]!
        | throw s!"{name}: the level_positions dispatch at {k} has no match on its selector before it"
      let .match_ _ arms := body[m]! | throw s!"{name}: statement {m}"
      let sv := argsP.getD 9 default
      let Ss ← (List.range fsQ.length).mapM fun r =>
        match armSqueezes (arms.getD r []) sv with
        | some S => pure S
        | none => throw s!"{name}: arm {r} of the match at {m} sets no squeeze count"
      sites := sites ++ [(i, k, m, Ss)]
    if sites.isEmpty then throw s!"{name}: no level_queries dispatch"
    return (j, name, sites)
  let vs ← byStable "verify_sub"
  let look ← byStable "verify_bus_gkr"
  if mains.isEmpty || lqs.isEmpty || os.isEmpty then throw "a family of ext functions is empty"
  let xIdx := (look :: os.map (·.1) ++ lqs.map (·.idx) ++ mains.map (·.idx) ++
    loops.map (·.loopIdx)).mergeSort
  unless xIdx.eraseDups.length == xIdx.length do throw "a function is in two ext families"
  return { mains, loops, lqs, os, vs, xIdx }

/-! ## The text -/

def header (m what : String) : String :=
  s!"/-\n  LeanVM.Guest.Compiled.Obl.{m}\n\n  {what}\n-/\n\nmodule\n\n"

def opening : String :=
  "\nnamespace LeanVM.Guest.Compiled.Obl\n\nopen LeanVM.Compiler LeanVM.Compiler.Obl LeanVM.Guest\n\n@[expose] public section\n"

def closing : String := "\nend\nend LeanVM.Guest.Compiled.Obl\n"

/-- A list literal's items, four deep, the last closing it. -/
def items (xs : List String) : String :=
  String.join ((xs.zipIdx).map fun (x, i) =>
    s!"    {x}{if i + 1 == xs.length then "]" else ","}\n")

def guestXTab (T : Tables) : String :=
  header "GuestXTab" "The guest's functions the analysis checks with `ext` sites, by family, with their shapes." ++
  "public import LeanVM.Guest.B1.Opening.QueriesT

/-!
# The `ext` sites' functions

By index in `coreProgram` and name: the `opening_queries` specializations with their template's
shape (B1's `OqShape`, the name's numbers and the folding's `vs`) and loop helper, the loop helpers
with their shape, the `level_queries` specializations with the specialization they call and the
statement calling it, and `open_stacked__L0` to `__L10` with their sites (`level_queries`'
dispatch, `level_positions`' before it, the rate's `match` before that, each arm's squeeze count).
The checks (`mainOk`, `loopOk`, `lqOk`, `osOk`) decide each entry.
-/

namespace LeanVM.Guest.Compiled.Obl

open LeanVM.Guest.B1

@[expose] public section

/-- The `opening_queries` specializations: index, name, shape, loop helper. -/
def mainTab : List (Nat × String × OqShape × String) := [
" ++ items (T.mains.map fun m => s!"({m.idx}, {m.name.quote}, {pShape m.shape}, {m.loop.quote})") ++ "
/-- The loop helpers: index, name, shape. -/
def loopTab : List (Nat × String × OqShape) := [
" ++ items (T.loops.map fun m => s!"({m.loopIdx}, {m.loop.quote}, {pShape m.shape})") ++ "
/-- The `level_queries` specializations: index, name, the specialization it calls, the call's
statement. -/
def lqTab : List (Nat × String × String × Nat) := [
" ++ items (T.lqs.map fun l => s!"({l.idx}, {l.name.quote}, {l.main.quote}, {l.site})") ++ "
/-- `open_stacked__L0` to `__L10`: index, the sites. -/
def osTab : List (Nat × List (Nat × Nat × Nat × List Nat)) := [
" ++ items (T.os.map fun (j, _, ps) =>
    s!"({j}, [{", ".intercalate (ps.map fun (i, k, m, Ss) =>
      s!"({i}, {k}, {m}, [{", ".intercalate (Ss.map toString)}])")}])") ++ closing

/-- `xTab`, the declaration in `GuestX.lean`. -/
def xTabDecl (T : Tables) : String :=
  "def xTab : List (String × XSpec) := [\n" ++ items (
    T.mains.map (fun m => s!"({m.name.quote}, .main {pdBase m.shape})") ++
    T.loops.map (fun m => s!"({m.loop.quote}, .loop {pdBase m.shape})") ++
    T.lqs.map fun l => s!"({l.name.quote}, .lq {l.spec})")

/-- Numbers as a list literal, broken at 100 columns. -/
def wrapNats (xs : List Nat) : String := Id.run do
  let toks := (xs.zipIdx).map fun (x, i) => s!"{x}{if i + 1 == xs.length then "]" else ","}"
  let mut lines : Array String := #[]
  let mut cur := "  ["
  for t in toks do
    if cur == "  [" then cur := cur ++ t
    else if cur.length + 1 + t.length > 100 then
      lines := lines.push cur
      cur := "  " ++ t
    else cur := cur ++ " " ++ t
  lines := lines.push cur
  return "\n".intercalate lines.toList ++ "\n"

/-- `guestXIdx` and `vsIdx`, the declarations in `GuestTab.lean`. -/
def guestXIdxDecl (T : Tables) : String := "def guestXIdx : List Nat :=\n" ++ wrapNats T.xIdx
def vsIdxDecl (T : Tables) : String := s!"def vsIdx : Nat := {T.vs}\n"

/-- A run: its first entry and its length. -/
abbrev Run := Nat × Nat

def eModule (k a b : Nat) (runs : List Run) : String :=
  let m := s!"E{if k < 10 then "0" else ""}{k}"
  header s!"Eval.{m}" s!"The analysis accepts the guest's functions {a} to {b}, by kernel evaluation." ++
  "public import LeanVM.Guest.Data.Core
public import LeanVM.Guest.Compiled.Obl.GuestTab
" ++ opening ++ String.join (runs.map fun (s, n) => s!"
/-- **The analysis accepts functions `{s}` to `{s + n - 1}`** of the guest's core program, but those it
skips (`guestSkip`). -/
theorem evalE_{s} : (List.range' {s} {n}).all (fun j =>
    guestSkip j || chkFn guestTab (Data.coreFunctions.getD j default)) = true := by
  decide +kernel
") ++ closing

/-- A family's check over runs of its table. -/
structure Fam where
  tab : String
  thm : String
  check : String

def mainFam : Fam := ⟨"mainTab", "evalMain", "mainOk e.1 e.2.1 e.2.2.1 e.2.2.2"⟩
def loopFam : Fam := ⟨"loopTab", "evalLoop", "loopOk e.1 e.2.1 e.2.2"⟩
def lqFam : Fam := ⟨"lqTab", "evalLq", "lqOk e.1 e.2.1 e.2.2.1 e.2.2.2"⟩
def osFam : Fam := ⟨"osTab", "evalOs", "osOk e.1 e.2"⟩

def xModule (m what imp : String) (F : Fam) (runs : List Run) : String :=
  header s!"Eval.{m}" what ++ s!"public import LeanVM.Guest.Compiled.Obl.{imp}
public import LeanVM.Guest.Compiled.Obl.GuestXTab
" ++ opening ++ String.join (runs.map fun (s, n) => s!"
/-- **Entries `{s}` to `{s + n - 1}` of `{F.tab}` pass their check.** -/
theorem {F.thm}_{s} : (({F.tab}.drop {s}).take {n}).all (fun e => {F.check}) = true := by
  decide +kernel
") ++ closing

/-- `[a, b)` in runs of `r`. -/
def runsOf (a b r : Nat) : List Run :=
  (List.range ((b - a + r - 1) / r)).map fun i => (a + i * r, min r (b - a - i * r))

def misc (count : Nat) (vsParams : String) : String :=
  header "Eval.Misc" "The guest's facts the composition reads off the data: `verify_sub` with B1's facts, the
  table's postconditions and relations, the skipped functions' names." ++
  "public import LeanVM.Guest.Data.Core
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.Compiled.Obl.GuestTab
public import LeanVM.Compiler.Sound.Obl.CheckSound

namespace LeanVM.Guest.Compiled.Obl

open LeanVM.Compiler LeanVM.Compiler.Obl LeanVM.Parameters LeanVM.Guest LeanVM.Core

@[expose] public section

/-- **The analysis accepts `verify_sub`** with B1's facts (`vsFacts`). -/
theorem evalVs : chkFnF guestTab vsFacts (Data.coreFunctions.getD vsIdx default) = true := by
  decide +kernel

/-- `verify_sub`'s index (its stable name's) and parameters. -/
theorem vs_fn : vsIdx = Data.I.«verify_sub» ∧
    (Data.coreFunctions.getD vsIdx default).params = " ++ vsParams ++ " := by
  decide +kernel

/-- `verify_sub` takes the exponent table as argument `4`. -/
theorem vs_xpre : (guestTab.sig (vsIdx + 1)).xpre = [(4, 0)] := by decide +kernel

/-- The guest's core program has `" ++ toString count ++ "` functions. -/
theorem core_length : Data.coreFunctions.length = " ++ toString count ++ " := by decide +kernel

/-- Only `exponent_tables` has an `xpost`: its return is in relation `0`. -/
theorem guestTab_xpost : ∀ p ∈ guestTab.sigs, p.2.xpost ≠ [] →
    p.1 = Data.I.«exponent_tables» + 1 ∧ p.2.xpost = [(0, 0)] := by
  decide +kernel

/-- The functions with a postcondition, by id. -/
def postIds : List FnId := [" ++ ", ".intercalate (postNames.map fun n => s!"Data.I.«{n}» + 1") ++ "]

/-- Only `postIds` have a postcondition. -/
theorem guestTab_post : ∀ p ∈ guestTab.sigs, p.2.post ≠ [] → p.1 ∈ postIds := by
  decide +kernel

/-- The functions the analysis skips have no postcondition. -/
theorem skip_names : ((vsIdx :: guestXIdx).all fun j =>
    !postIds.contains (Data.coreFunctions.getD j default).id) = true := by
  decide +kernel
" ++ closing

/-- `l` assembled from runs, as `Guest.lean` takes it. -/
def tabOk (F : Fam) (stmt : String) (runs : List Run) (len : Nat) : String :=
  s!"theorem {F.tab}_ok : ∀ e ∈ {F.tab}, {stmt} = true := by
  have h : ({F.tab}.drop {len}).all (fun e => {F.check}) = true := all_end (by decide)
" ++ String.join (runs.reverse.map fun (s, n) =>
    s!"  have h := all_step {F.thm}_{s} (rfl : {s} + {n} = {s + n}) h\n") ++
  "  rw [List.drop_zero] at h\n  exact List.all_eq_true.mp h\n"

def chkAll (count : Nat) (runs : List Run) : String := Id.run do
  let rs := runs.reverse
  let (s0, n0) := rs.head!
  let mut out := s!"/-- **The analysis accepts every guest function it does not skip**, assembled. -/
theorem guest_chk_all : (List.range' 0 {count}).all (fun j =>
    guestSkip j || chkFn guestTab (Data.coreFunctions.getD j default)) = true := by
  have h := evalE_{s0}\n"
  let mut acc := n0
  for (s, n) in rs.tail do
    out := out ++ s!"  have h := range_step evalE_{s} (rfl : {s} + {n} = {s + n}) h (rfl : {n} + {acc} = {n + acc})\n"
    acc := n + acc
  return out ++ "  exact h\n"

def allModule (mods : List String) (count : Nat) (eRuns : List Run) (T : Tables)
    (mainRuns loopRuns lqRuns' osRuns : List Run) : String :=
  "/-
  LeanVM.Guest.Compiled.Obl.Eval.All

  Generated by `lake exe guest-oblgen` (Proofs/lean_vm/cli/GuestOblGen.lean); do not edit.
  The evaluations of `Eval/` put together: the analysis over every guest function it does not skip,
  and each `ext` family's check over its whole table.
-/

module

public import LeanVM.Compiler.Sound.Obl.Steps
" ++ String.join (mods.map fun m => s!"public import LeanVM.Guest.Compiled.Obl.Eval.{m}\n") ++
  opening ++ "\n" ++ chkAll count eRuns ++ "\n" ++
  tabOk mainFam mainFam.check mainRuns T.mains.length ++ "\n" ++
  tabOk loopFam loopFam.check loopRuns T.loops.length ++
  "\nset_option maxRecDepth 4000 in\n" ++
  tabOk lqFam lqFam.check lqRuns' T.lqs.length ++ "\n" ++
  tabOk osFam osFam.check osRuns T.os.length ++ closing

/-- Declaration `decl` replaced in `text`: its lines from the one starting with `start` to the
blank line after it. -/
def replaceDecl (file : String) (text start decl : String) : Except String String := do
  let ls := text.splitOn "\n"
  match (List.range ls.length).filter (fun i => (ls.getD i "").startsWith start) with
  | [i] =>
    let j := ((List.range ls.length).find? fun j => i < j && ls.getD j "" == "").getD ls.length
    let declLines := decl.splitOn "\n"
    let declLines := if declLines.getLast? == some "" then declLines.dropLast else declLines
    return "\n".intercalate (ls.take i ++ declLines ++ ls.drop j)
  | is => throw s!"{file}: {is.length} lines start with `{start}`, not one"

/-- The keys of `guestTab` in `GuestTab.lean`: names, and stable names under `name%`. -/
def guestTabKeys (text : String) : List String × List String := Id.run do
  let ls := text.splitOn "\n"
  let some i := ls.findIdx? (·.startsWith "def guestTab : Tab where") | return ([], [])
  let block := (ls.drop i).takeWhile (!·.startsWith "  pows :=")
  let mut names := []
  let mut stables := []
  for l in block do
    match l.splitOn "(\"" with
    | _ :: rest :: _ => names := names ++ [(rest.splitOn "\"").headD ""]
    | _ => match l.splitOn "(name% «" with
      | _ :: rest :: _ => stables := stables ++ [(rest.splitOn "»").headD ""]
      | _ => pure ()
  return (names, stables)

/-! ## Main -/

set_option compiler.extract_closed false in
def run (check : Bool) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `LeanVM.Guest.CoreData },
    { module := `LeanVM.Guest.B1.Opening.QueriesLoops }] {} 0 (loadExts := false)
  let G ← IO.ofExcept (readGuest env)
  let count := G.fns.size
  let stableSet : Std.HashSet String := G.stable.foldl (init := {}) (·.insert ·)
  let nameSet : Std.HashSet String := G.names.foldl (init := {}) (·.insert ·)
  -- the hand-written facts' functions, `guestTab`'s keys among them
  let mut missing : Array String := #[]
  for (s, what) in handFacts do
    unless stableSet.contains s do missing := missing.push s!"no core function {s}: {what}"
  let tabPath := oblDir / "GuestTab.lean"
  let tabText ← IO.FS.readFile tabPath
  let (keys, stableKeys) := guestTabKeys tabText
  if keys.isEmpty then missing := missing.push s!"{tabPath}: no `guestTab`"
  for k in keys do
    unless nameSet.contains k do
      missing := missing.push s!"no core function {k}: its entry of `guestTab`"
  for k in stableKeys do
    unless stableSet.contains k do
      missing := missing.push s!"no core function of stable name {k}: its entry of `guestTab`"
  for k in postNames do
    unless stableSet.contains k do
      missing := missing.push s!"no core function {k}: `postIds` (Eval/Misc)"
  for pre in tabFamilies do
    for n in G.names do
      if n.startsWith pre && !keys.contains n then
        missing := missing.push s!"{n}: no entry in `guestTab`, as every `{pre}…` has"
  unless missing.isEmpty do
    for m in missing do IO.eprintln s!"guest-oblgen: {m}"
    return 1
  let T ← IO.ofExcept (tables G)
  -- the runs of `Eval/E{kk}`
  let stableIdx : Std.HashMap String Nat :=
    (List.range G.stable.size).foldl (init := {}) fun m j => m.insert G.stable[j]! j
  let mut mods : List (List Nat) := []
  for ms in anchors do
    let mut starts := []
    for a in ms do
      match stableIdx[a]? with
      | some j => starts := starts ++ [j]
      | none =>
        IO.eprintln s!"guest-oblgen: anchor {a} is gone: its run is merged into the one before"
    unless starts.isEmpty do mods := mods ++ [starts]
  let flat := mods.flatten
  unless flat.head? == some 0 && (flat.zip flat.tail).all (fun (a, b) => a < b) &&
      flat.getLast! < count do
    IO.eprintln s!"guest-oblgen: the anchors are not in the guest's order from `main`: {flat}"
    return 1
  let ends := flat.tail ++ [count]
  let eRuns : List Run := (flat.zip ends).map fun (a, b) => (a, b - a)
  let mut files : Array (System.FilePath × String) := #[]
  let mut k := 0
  let mut eNames := []
  for ms in mods do
    let runs := eRuns.filter fun r => ms.contains r.1
    let (a, _) := runs.head!
    let (s, n) := runs.getLast!
    let m := s!"E{if k < 10 then "0" else ""}{k}"
    files := files.push (evalDir / s!"{m}.lean", eModule k a (s + n - 1) runs)
    eNames := eNames ++ [m]
    k := k + 1
  -- the families
  let nM := T.mains.length
  let nL := T.loops.length
  let hL := (nL + 1) / 2
  let nQ := T.lqs.length
  let nO := T.os.length
  let hO := (nO + 1) / 2
  let mainRuns := runsOf 0 nM mainRun
  let loopRuns0 := runsOf 0 hL loopRun
  let loopRuns1 := runsOf hL nL loopRun
  let lqRuns' := runsOf 0 nQ ((nQ + lqRuns - 1) / lqRuns)
  let osRuns0 := runsOf 0 hO osRun
  let osRuns1 := runsOf hO nO osRun
  let osName (i : Nat) : String := (T.os.getD i (0, "", [])).2.1
  let osRange (a b : Nat) : String :=
    s!"`{osName a}` to `{(osName b).drop "open_stacked".length}` pass `osOk`, by kernel evaluation."
  files := files ++ #[
    (evalDir / "XMain.lean", xModule "XMain"
      "The `opening_queries` specializations pass `mainOk`, by kernel evaluation." "Walk" mainFam
      mainRuns),
    (evalDir / "XLoop0.lean", xModule "XLoop0"
      "The loop helpers of `opening_queries` pass `loopOk` (first half), by kernel evaluation." "Walk"
      loopFam loopRuns0),
    (evalDir / "XLoop1.lean", xModule "XLoop1"
      "The loop helpers of `opening_queries` pass `loopOk` (second half), by kernel evaluation." "Walk"
      loopFam loopRuns1),
    (evalDir / "XLq.lean", xModule "XLq"
      "The `level_queries` specializations pass `lqOk`, by kernel evaluation." "Lq" lqFam lqRuns'),
    (evalDir / "XOs0.lean", xModule "XOs0" (osRange 0 (hO - 1)) "Os" osFam osRuns0),
    (evalDir / "XOs1.lean", xModule "XOs1" (osRange hO (nO - 1)) "Os" osFam osRuns1)]
  let vsFn := G.fns[T.vs]!
  unless vsFn.params.all fun v => v == V.n v.idx do
    IO.eprintln "guest-oblgen: verify_sub's parameters are not `.n i`"
    return 1
  let vsParams := s!"[{", ".intercalate (vsFn.params.map fun v => s!".n {v.idx}")}]"
  files := files.push (evalDir / "Misc.lean", misc count vsParams)
  let allMods := eNames ++ ["Misc", "XMain", "XLoop0", "XLoop1", "XLq", "XOs0", "XOs1"]
  files := files.push (evalDir / "All.lean",
    allModule allMods count eRuns T mainRuns (loopRuns0 ++ loopRuns1) lqRuns' (osRuns0 ++ osRuns1))
  files := files.push (oblDir / "GuestXTab.lean", guestXTab T)
  let xPath := oblDir / "GuestX.lean"
  let xText ← IO.FS.readFile xPath
  files := files.push (xPath,
    ← IO.ofExcept (replaceDecl xPath.toString xText "def xTab :" (xTabDecl T)))
  let tab ← IO.ofExcept (replaceDecl tabPath.toString tabText "def guestXIdx :" (guestXIdxDecl T))
  files := files.push (tabPath,
    ← IO.ofExcept (replaceDecl tabPath.toString tab "def vsIdx :" (vsIdxDecl T)))
  -- write or compare; `Eval/` holds the files written here only
  let written := files.map (·.1)
  let mut stale : Array String := #[]
  for (p, t) in files do
    let old ← if ← p.pathExists then IO.FS.readFile p else pure ""
    if old != t then
      stale := stale.push s!"{if check then "stale" else "wrote"} {p}"
      unless check do
        if let some d := p.parent then IO.FS.createDirAll d
        IO.FS.writeFile p t
  if ← evalDir.pathExists then
    for e in ← evalDir.readDir do
      if e.path.extension == some "lean" && !written.contains e.path then
        stale := stale.push s!"{if check then "not written here" else "removed"} {e.path}"
        unless check do IO.FS.removeFile e.path
  IO.println s!"guest-oblgen: {count} functions, {eRuns.length} runs in {eNames.length} modules, \
    {T.xIdx.length} ext functions ({nM} opening_queries, {nL} loop helpers, {nQ} level_queries, \
    {nO} open_stacked)"
  for s in stale do IO.println s!"guest-oblgen: {s}"
  if stale.isEmpty then IO.println "guest-oblgen: every file is current"
  return if check && !stale.isEmpty then 1 else 0

end GuestOblGen

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => GuestOblGen.run false
  | ["--check"] => GuestOblGen.run true
  | _ =>
    IO.eprintln "usage: lake exe guest-oblgen [--check]"
    return 2
