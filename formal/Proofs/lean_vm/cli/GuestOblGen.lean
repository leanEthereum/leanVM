import LeanVM.Generated
import LeanVMTests.Guest.CoreDataCheck
import LeanVM.Compiler.Sound.Obl.Check

/-!
# `guest-oblgen`: the guest's data of the soundness obligations

The back end's obligations at the guest (`Guest/Compiled/Obl/`) are proved by hand over a few tables of
guest functions and by kernel evaluation over runs of them. This writes, from the guest's core
program (`Data.coreFunctions`, read from the `.olean`s of `LeanVM.Guest.CoreData`) and its
functions' compiler and stable names (`Data/NameStrings.lean`: function `j`, of id `j + 1`, is named
`N.«s»` where `I.«s» = j`), what of that depends on the guest's numbering:

* `Obl/GuestXTab.lean`: the `ext` families, by index: `walkTab` (the functions of the walk,
  `opening_queries`' specializations and loop helpers and `opening_first`, with their calls of
  `ext` functions), `walkITab` (those with such a call in a branch, `opening_queries` at level 0:
  the branch and the calls of each piece), `lqTab` (the `level_queries` specializations and their
  calls of `opening_queries`), `osTab` (`open_stacked__L{m}` and their sites: each top-level
  dispatch into `level_queries` with the last dispatch into `level_positions` before it, the last
  `match` on the same selector before that, and each arm's squeeze count, the `g^S` that arm copies
  into `level_positions`' argument `4`);
* in `Obl/GuestX.lean` the list `xTab` (each `ext` function's table bounds and `XSpec`, from its
  name: `opening_queries__L{base}_…_L{pd}` `.qw pd 3 7`, its loop helper `.qw pd 3 4`,
  `opening_first__L…_L{pd}` `.qw pd 3 6`, `level_queries__L{q}_L{base}_…_L{d}_L{cd}_…`
  `.lq (d - cd) 3 (q - 1)`; at level `0` the bound `zerosCap` on the `zeros` each passes on), and in
  `Obl/GuestTab.lean` the lists `guestXIdx` (the families' indices) and `vsIdx` (`verify_sub`):
  each declaration replaced whole, up to the blank line after it, the rest of the file untouched;
* `Obl/Eval/E{kk}.lean`: the analysis over runs of functions, the runs starting at the functions
  `anchors` names by stable name;
* `Obl/Eval/XWalk0/1`, `XWalkI`, `XLq`, `XOs0/1`: the families' checks over runs of entries;
* `Obl/Eval/Misc.lean`: `verify_sub`'s analysis with its facts and the count of functions;
* `Obl/Eval/All.lean`: the runs assembled (`guest_chk_all`, `walkTab_ok`, `walkITab_ok`,
  `lqTab_ok`, `osTab_ok`).

The hand-written facts are about functions the generator is told the stable names of (`handFacts`,
`postNames`, every key of `guestTab`, `fn_idx% «s»` in `GuestTab.lean`): a name the guest no longer
has fails here, naming the fact, as does a function of `tabFamilies` with no entry in `guestTab`.
A run's anchor the guest no longer has merges its run into the one before, and is reported.

`lake exe guest-oblgen --check` writes nothing and fails when a file differs, or when `Eval/` holds
a file not written here. Run under `lake env` (as `lake exe` does) after the core data is built
(`scripts/regen-guest.sh`, step `backend`).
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
  ("main_loop2", "`guestTab.pows` (`g^255`), its range checks' bound"),
  ("main_loop3", "`guestTab.pows` (`g^127`), its range checks' bound"),
  ("main_loop5", "`guestTab`'s entry, the exponent table its argument `5`"),
  ("list_split", "`postIds` (Eval/Misc)"),
  ("log2_ceil_in_the_exponent__L0_L34", "`postIds` (Eval/Misc)")]

/-- The functions with a postcondition in `guestTab` (`Eval/Misc.postIds`), by stable name. -/
def postNames : List String := ["list_split", "log2_ceil_in_the_exponent__L0_L34"]

/-- The families of which every function has an entry in `guestTab` (by its name). -/
def tabFamilies : List String := ["open_stacked__L"]

/-- The runs of `Eval/E{kk}`, module by module, by the stable name of each run's first function:
the costly function alone (`main_loop2`), the others in runs of a few seconds. -/
def anchors : List (List String) := [
  ["main", "exponent_tables", "g_power_of_word", "verify_tables", "verify_keccak",
    "ring_switch_target"],
  ["statement_digest"],
  ["main_loop2"],
  ["main_loop3", "eq_prefix_run_rev__L7", "rs_eq_rows__L3", "rs_eq_rows__L7", "padding_weight__L22"],
  ["plus_one_run__L32", "block_selector__L28", "index_mle__L28", "keccak_layer__L0",
    "squeeze_point_from__L28"],
  ["child_claim_list_any_loop0", "child_claim_list_last__L13", "child_claim_list_mono_last__L9",
    "da_factors__L6_L7_L128"],
  ["gkr_layer__L3_L0", "decode_query_windows__L14_L2"],
  ["decode_query_windows__L20_L8", "gkr_layer__L0_L1_loop0"]]

/-- `XWalk0/1`'s entries per run, `XWalkI`'s, `XLq`'s runs, `XOs0/1`'s entries per run. -/
def walkRun : Nat := 4
def walkIRun : Nat := 1
def lqRuns : Nat := 4
def osRun : Nat := 1

/-! ## Reading the guest -/

/-- The guest as the generator reads it. -/
structure Guest where
  fns : Array Fn
  /-- Each function's compiler name, by index. -/
  names : Array String
  /-- Each function's stable name, by index. -/
  stable : Array String

def defValue (env : Environment) (n : Name) : Except String Expr :=
  match env.find? n with
  | some (.defnInfo d) => .ok d.value
  | _ => .error s!"no definition {n}"

/-- The guest, from the environment of `CoreData`. -/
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
  return ⟨fns.toArray, named.map (·.2), named.map (·.1)⟩

/-- The compiler's name of the function of id `f` (index `f - 1`). -/
def Guest.nameOf (G : Guest) (f : FnId) : String := G.names.getD (f - 1) ""

/-! ## The families -/

/-- The functions a statement calls, at the top level (a branch's and an arm's not). -/
def topCalls : Stmt → List FnId
  | .call f _ _ => [f]
  | .callIf _ f _ => [f]
  | .dispatch _ fs _ _ => fs
  | _ => []

/-- The numbers of a specialization's name `{pre}__L{a}_L{b}…`. -/
def nums (pre name : String) : Option (List Nat) :=
  if name.startsWith (pre ++ "__L") then
    ((name.drop (pre.length + 3)).toString.splitOn "_L").mapM String.toNat?
  else none

/-- `ZERO_LANES_CAP`, the arms of the level-0 rows' dispatch on `zeros`: the bound the level-0
walks' functions ask of the `zeros` they pass on. -/
def zerosCap : Nat := 32

/-- An `ext` function: its index, stable name, table bounds and `XSpec`. -/
structure XEnt where
  idx : Nat
  stable : String
  pre : List (Nat × Nat)
  spec : String

/-- An `open_stacked` site: the dispatch into `level_queries`, the one into `level_positions`, the
rate's `match`, each arm's squeeze count. -/
abbrev OsSite := Nat × Nat × Nat × List Nat

/-- A function with `ext` calls in a branch: the branch's statement and the `ext` calls of the
statements before it, of its two arms, and of the statements after it. -/
abbrev WalkI := Nat × List Nat × List Nat × List Nat × List Nat

structure Tables where
  xs : List XEnt
  walks : List (Nat × List Nat)
  walkIs : List (Nat × WalkI)
  lqs : List (Nat × List Nat)
  os : List (Nat × List OsSite)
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
  let stableIdx : Std.HashMap String Nat :=
    (List.range G.stable.size).foldl (init := {}) fun m j => m.insert G.stable[j]! j
  let byStable (s : String) : Except String Nat := match stableIdx[s]? with
    | some j => .ok j
    | none => .error s!"no core function of stable name {s}"
  let family (pre : String) : List (Nat × String × List Nat) :=
    (List.range G.fns.size).filterMap fun j =>
      (nums pre G.stable[j]!).map fun ns => (j, G.stable[j]!, ns)
  -- the `ext` functions and their relations
  let mut xs : List XEnt := []
  for (j, s, ns) in family "opening_queries" do
    let [base, _, _, pd] := ns | throw s!"{s}: not a specialization of four numbers"
    let lvl0 := if base == 1 then [(8, zerosCap)] else []
    xs := xs ++ [⟨j, s, lvl0, s!".qw {pd} 3 7"⟩]
    match (G.fns[j]!.body.filterMap fun | .callIf _ f _ => some f | _ => none) with
    | [l] =>
      let li := l - 1
      unless li < G.fns.size do throw s!"{s}'s loop helper {l} is not a core function"
      xs := xs ++ [⟨li, G.stable[li]!, if base == 1 then [(5, zerosCap)] else [], s!".qw {pd} 3 4"⟩]
    | ls => throw s!"{s} has {ls.length} loop calls, not one"
  for (j, s, ns) in family "opening_first" do
    let [_, _, pd] := ns | throw s!"{s}: not a specialization of three numbers"
    xs := xs ++ [⟨j, s, [(7, zerosCap)], s!".qw {pd} 3 6"⟩]
  for (j, s, ns) in family "level_queries" do
    let q :: base :: _ :: _ :: d :: cd :: _ := ns | throw s!"{s}: not a specialization"
    unless 0 < q && cd ≤ d do throw s!"{s}: no queries, or a cap deeper than the tree"
    xs := xs ++ [⟨j, s, if base == 1 then [(4, zerosCap)] else [], s!".lq {d - cd} 3 {q - 1}"⟩]
  xs := sortBy (·.idx) xs
  unless (xs.map (·.idx)).eraseDups.length == xs.length do throw "a function has two `ext` entries"
  let xIds : Std.HashSet FnId := xs.foldl (init := {}) fun m e => m.insert (e.idx + 1)
  let isX (st : Stmt) : Bool := (topCalls st).any xIds.contains
  let sitesOf (ss : List Stmt) : List Nat := (List.range ss.length).filter fun i => isX ss[i]!
  -- the functions of the walk, flat or with `ext` calls in a branch
  let mut walks : List (Nat × List Nat) := []
  let mut walkIs : List (Nat × WalkI) := []
  for e in xs do
    unless e.spec.startsWith ".qw" do continue
    let body := G.fns[e.idx]!.body
    let branchy := (List.range body.length).filter fun i => match body[i]! with
      | .ite _ z n => (z ++ n).any isX
      | _ => false
    match branchy with
    | [] => walks := walks ++ [(e.idx, sitesOf body)]
    | [k] =>
      let .ite _ z n := body[k]! | throw s!"{e.stable}: statement {k}"
      walkIs := walkIs ++ [(e.idx, k, sitesOf (body.take k), sitesOf z, sitesOf n,
        sitesOf (body.drop (k + 1)))]
    | ks => throw s!"{e.stable}: `ext` calls in {ks.length} branches, not one"
  let lqs : List (Nat × List Nat) ← (xs.filter (·.spec.startsWith ".lq")).mapM fun e => do
    let ss := sitesOf G.fns[e.idx]!.body
    if ss.isEmpty then throw s!"{e.stable} calls no opening_queries"
    return (e.idx, ss)
  let os : List (Nat × List OsSite) ← (family "open_stacked").mapM fun (j, name, _) => do
    let callsInto (pre : String) : Stmt → Bool
      | .dispatch _ fs _ _ => !fs.isEmpty && fs.all fun g => (G.nameOf g).startsWith pre
      | _ => false
    let body := G.fns[j]!.body.toArray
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
      let sv := argsP.getD 4 default
      let Ss ← (List.range fsQ.length).mapM fun r =>
        match armSqueezes (arms.getD r []) sv with
        | some S => pure S
        | none => throw s!"{name}: arm {r} of the match at {m} sets no squeeze count"
      sites := sites ++ [(i, k, m, Ss)]
    if sites.isEmpty then throw s!"{name}: no level_queries dispatch"
    return (j, sites)
  let vs ← byStable "verify_sub"
  let look ← byStable "verify_bus_gkr"
  if walks.isEmpty || walkIs.isEmpty || lqs.isEmpty || os.isEmpty then
    throw "a family of ext functions is empty"
  let xIdx := (look :: os.map (·.1) ++ xs.map (·.idx)).mergeSort
  unless xIdx.eraseDups.length == xIdx.length do throw "a function is in two ext families"
  return { xs, walks, walkIs, lqs, os, vs, xIdx }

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

/-- A list literal's items, four deep, the last closing it, each followed by a comment. -/
def itemsC (xs : List (String × String)) : String :=
  String.join ((xs.zipIdx).map fun ((x, c), i) =>
    s!"    {x}{if i + 1 == xs.length then "]" else ","} -- {c}\n")

def natList (xs : List Nat) : String := s!"[{", ".intercalate (xs.map toString)}]"

def guestXTab (G : Guest) (T : Tables) : String :=
  let nm (j : Nat) : String := G.stable.getD j ""
  header "GuestXTab" "The guest's functions the analysis checks with `ext` sites, by family." ++
  "public import LeanVM.Core

/-!
# The `ext` sites' functions

By index in `coreProgram`, the stable name in a comment: the functions of the walk with their
calls of `ext` functions (`walkTab`), those with such a call in a branch with the branch and the
calls of each piece (`walkITab`), the `level_queries` specializations with their calls of
`opening_queries` (`lqTab`), and `open_stacked__L0` to `__L10` with their sites (`level_queries`'
dispatch, `level_positions`' before it, the rate's `match` before that, each arm's squeeze count).
The checks (`qwOk`, `qwIOk`, `lqOk`, `osOk`) decide each entry.
-/

namespace LeanVM.Guest.Compiled.Obl

@[expose] public section

/-- The functions of the walk: index, the statements calling `ext` functions. -/
def walkTab : List (Nat × List Nat) := [
" ++ itemsC (T.walks.map fun (j, ss) => (s!"({j}, {natList ss})", nm j)) ++ "
/-- The functions of the walk with `ext` calls in a branch: index, the branch's statement, the
calls of the statements before it, of its two arms, of the statements after it. -/
def walkITab : List (Nat × Nat × List Nat × List Nat × List Nat × List Nat) := [
" ++ itemsC (T.walkIs.map fun (j, k, a, z, n, b) =>
    (s!"({j}, {k}, {natList a}, {natList z}, {natList n}, {natList b})", nm j)) ++ "
/-- The `level_queries` specializations: index, the statements calling `opening_queries`. -/
def lqTab : List (Nat × List Nat) := [
" ++ itemsC (T.lqs.map fun (j, ss) => (s!"({j}, {natList ss})", nm j)) ++ "
/-- `open_stacked__L0` to `__L10`: index, the sites. -/
def osTab : List (Nat × List (Nat × Nat × Nat × List Nat)) := [
" ++ itemsC (T.os.map fun (j, ps) =>
    (s!"({j}, [{", ".intercalate (ps.map fun (i, k, m, Ss) => s!"({i}, {k}, {m}, {natList Ss})")}])",
      nm j)) ++ closing

/-- `xTab`, the declaration in `GuestX.lean`. -/
def xTabDecl (T : Tables) : String :=
  "def xTab : List (FnId × List (Nat × Nat) × XSpec) := [\n" ++ items (
    T.xs.map fun e =>
      s!"(fn_idx% «{e.stable}», [{", ".intercalate (e.pre.map fun (a, b) => s!"({a}, {b})")}], {e.spec})")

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

def walkFam : Fam := ⟨"walkTab", "evalWalk", "qwOk e.1 e.2"⟩
def walkIFam : Fam := ⟨"walkITab", "evalWalkI", "qwIOk e.1 e.2.1 e.2.2"⟩
def lqFam : Fam := ⟨"lqTab", "evalLq", "lqOk e.1 e.2"⟩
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

/-- `verify_sub`'s index (its stable name's), id and parameters. -/
theorem vs_fn : vsIdx = Data.I.«verify_sub» ∧ (Data.coreFunctions.getD vsIdx default).id = vsIdx + 1 ∧
    (Data.coreFunctions.getD vsIdx default).params = " ++ vsParams ++ " := by
  decide +kernel

/-- `verify_sub` takes the exponent table as argument `4`. -/
theorem vs_xpre : (guestTab.sig (vsIdx + 1)).xpre = [(4, 0)] := by decide +kernel

/-- The guest's core program has `" ++ toString count ++ "` functions. -/
theorem core_length : Data.coreFunctions.length = " ++ toString count ++ " := by decide +kernel

/-- Only `exponent_tables` has an `xpost`: its return is in relation `0`. -/
theorem guestTab_xpost : ∀ p ∈ guestTab.sigs, p.2.xpost ≠ [] →
    p.1 = fn_idx% «exponent_tables» ∧ p.2.xpost = [(0, 0)] := by
  decide +kernel

/-- The functions with a postcondition, by id. -/
def postIds : List FnId := [" ++ ", ".intercalate (postNames.map fun n => s!"fn_idx% «{n}»") ++ "]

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
    (walkRuns walkIRuns lqRuns' osRuns : List Run) : String :=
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
  tabOk walkFam walkFam.check walkRuns T.walks.length ++ "\n" ++
  tabOk walkIFam walkIFam.check walkIRuns T.walkIs.length ++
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

/-- The keys of `guestTab` in `GuestTab.lean`: stable names, under `fn_idx%`. -/
def guestTabKeys (text : String) : List String := Id.run do
  let ls := text.splitOn "\n"
  let some i := ls.findIdx? (·.startsWith "def guestTab : Tab where") | return []
  let block := (ls.drop i).takeWhile (!·.startsWith "  pows :=")
  let mut stables := []
  for l in block do
    match l.splitOn "(fn_idx% «" with
    | _ :: rest :: _ => stables := stables ++ [(rest.splitOn "»").headD ""]
    | _ => pure ()
  return stables

/-! ## Main -/

set_option compiler.extract_closed false in
def run (check : Bool) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `LeanVM.Guest.CoreData }] {} 0 (loadExts := false)
  let G ← IO.ofExcept (readGuest env)
  let count := G.fns.size
  let stableSet : Std.HashSet String := G.stable.foldl (init := {}) (·.insert ·)
  -- the hand-written facts' functions, `guestTab`'s keys among them
  let mut missing : Array String := #[]
  for (s, what) in handFacts do
    unless stableSet.contains s do missing := missing.push s!"no core function {s}: {what}"
  let tabPath := oblDir / "GuestTab.lean"
  let tabText ← IO.FS.readFile tabPath
  let keys := guestTabKeys tabText
  if keys.isEmpty then missing := missing.push s!"{tabPath}: no `guestTab`"
  for k in keys do
    unless stableSet.contains k do
      missing := missing.push s!"no core function of stable name {k}: its entry of `guestTab`"
  for k in postNames do
    unless stableSet.contains k do
      missing := missing.push s!"no core function {k}: `postIds` (Eval/Misc)"
  for pre in tabFamilies do
    for n in G.stable do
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
  let nW := T.walks.length
  let hW := (nW + 1) / 2
  let nI := T.walkIs.length
  let nQ := T.lqs.length
  let nO := T.os.length
  let hO := (nO + 1) / 2
  let walkRuns0 := runsOf 0 hW walkRun
  let walkRuns1 := runsOf hW nW walkRun
  let walkIRuns := runsOf 0 nI walkIRun
  let lqRuns' := runsOf 0 nQ ((nQ + lqRuns - 1) / lqRuns)
  let osRuns0 := runsOf 0 hO osRun
  let osRuns1 := runsOf hO nO osRun
  let osName (i : Nat) : String := G.stable.getD (T.os.getD i (0, [])).1 ""
  let osRange (a b : Nat) : String :=
    s!"`{osName a}` to `{(osName b).drop "open_stacked".length}` pass `osOk`, by kernel evaluation."
  files := files ++ #[
    (evalDir / "XWalk0.lean", xModule "XWalk0"
      "The functions of the walk pass `qwOk` (first half), by kernel evaluation." "Walk" walkFam
      walkRuns0),
    (evalDir / "XWalk1.lean", xModule "XWalk1"
      "The functions of the walk pass `qwOk` (second half), by kernel evaluation." "Walk" walkFam
      walkRuns1),
    (evalDir / "XWalkI.lean", xModule "XWalkI"
      "The functions of the walk with `ext` calls in a branch pass `qwIOk`, by kernel evaluation."
      "Walk" walkIFam walkIRuns),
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
  let allMods := eNames ++ ["Misc", "XWalk0", "XWalk1", "XWalkI", "XLq", "XOs0", "XOs1"]
  files := files.push (evalDir / "All.lean",
    allModule allMods count eRuns T (walkRuns0 ++ walkRuns1) walkIRuns lqRuns' (osRuns0 ++ osRuns1))
  files := (files.push (oblDir / "GuestXTab.lean", guestXTab G T)).map fun (p, t) => (p, LeanVM.Generated.mark t)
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
    {T.xIdx.length} ext functions ({nW + nI} of the walk, {nI} with calls in a branch, \
    {nQ} level_queries, {nO} open_stacked)"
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
