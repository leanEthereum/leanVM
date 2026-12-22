import LeanVM.Guest.Program
import LeanVM.Dsl.Program
import LeanVM.Cli.Functions
import LeanVM.Cli.Names
import LeanVM.Compiler.Invariants
import LeanVM.Compiler.Lines
import LeanVM.Compiler.Moded
import LeanVM.Compiler.LoopCheck
import LeanVM.Core.Interp
import LeanVMTests.Programs.Basic
import LeanVMTests.Programs.Vm
import LeanVMTests.Programs.Chain
import LeanVMTests.Programs.Snippets
import LeanVMTests.Programs.Fixes

/-!
# `guest-backend`: the guest compiled by the Lean back end

Run from `formal/Proofs/lean_vm`.

* `lake exe guest-backend check` elaborates the guest (`Dsl.Program.assemble` of its program list), compiles it with `Compiler.compileTraced`
  and compares the result with the statement's program (`Cli.guestFunctions`, the function table over
  `Spec/Data/`'s blocks, at `Data.logSize`): the compiled functions against it, value for value
  (`Assembled.toFunctions`, named as the front end names them, `Cli.fnNames`), and every slot of the program,
  the padding included (`instructionAtPc`). It fails on any difference and names the first. It
  also evaluates the back end's invariants (`Compiler.invariants`).
* `lake exe guest-backend functions [N]` is the comparison with every function resolved at the
  statement's layout, so that each function is compared on its own: the count of identical
  functions and instructions when the programs differ, and the first `N` that differ.
* `lake exe guest-backend export programs DIR [--check]` writes the compiler's test programs
  (`LeanVMTests.Programs.Basic`), the verifiers' fixture program at each of its step counts
  (`Programs.Chain`), the programs of the VM's and the prover's tests (`Programs.Vm`) and those of
  main's front-end fixes (`Programs.Fixes`), each in
  the line format of `crates/isa/src/text.rs`, source lines included (`Compiler.Lines`), as
  `DIR/<name>.txt`, with its public input and witness streams as `DIR/<name>.inputs`: what the Rust
  tests and the benchmark load (`crates/zkdsl/tests/compiled/`). `export snippets DIR [--check]`
  writes the aggregation tests' snippets (`LeanVMTests.Programs.Snippets`: a `main` over the
  guest's functions).
  The guest itself is written by `lake exe guest-artifact` (`cli/GuestArtifact.lean`).
* `lake exe guest-backend time` prints the time of each pass on the guest.
* `lake exe guest-backend moded` runs the modedness check (`Compiler.modedB`) and the jump tables'
  check (`Compiler.tablesB`) on every function of the guest, naming those that fail them, with the
  time; `loops` the loop-shape check (`Compiler.Complete.loopFnB`, `loopB`) likewise.
* `lake exe guest-backend core NAME` prints a function's core IR, and `show NAME` its code beside
  the statement's.
-/

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Compiler LeanVM.Cli

namespace GuestBackend

/-! ## The statement's bytecode -/

/-- The statement's program (`Cli.guestFunctions`): its functions `(name, entry, length)`, each
function's instructions, and its log size. -/
structure Reference where
  fns : Array (String × Nat × Nat)
  code : Array OffsetInstruction
  logSize : Nat

/-- The statement's functions, one after another. -/
def reference : Reference :=
  { fns := (guestFunctions.map fun f => (f.name, f.entryPc, f.instructionCount)).toArray,
    code := guestFunctions.foldl (init := #[]) fun acc f =>
      acc ++ ((List.range f.instructionCount).map f.instructionAt).toArray,
    logSize := Data.logSize }

/-! ## The comparison -/

set_option compiler.extract_closed false in
/-- The guest's elaborated functions with their source lines (`Dsl.Program.assemble`), elaborated
when called, not when the program starts. -/
def guestElab (_ : Unit) : Except String (List LeanVM.Dsl.Elab) :=
  LeanVM.Dsl.Program.assemble LeanVM.Guest.Program.program

/-- The guest's traced functions with their constant parameters, as `compileTraced` lowers them. -/
def guestCore : IO (List TracedFn) :=
  match guestElab () with
  | .ok P => pure (withConstTable (P.map (·.1)))
  | .error e => throw (IO.userError s!"the guest does not elaborate: {e}")

def orThrow {α : Type} : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError e)

/-- The guest compiled, each function resolved at the statement's layout. -/
def atReference (ref : Reference) (P : List TracedFn) : IO Assembled := do
  let (fns, slots) ← orThrow (lowerProgram P)
  let (fns, _) := withTables fns slots
  let size := 2 ^ ref.logSize
  let names := fnNames P
  let refEntry : Std.HashMap String Nat := ref.fns.foldl (init := {}) fun m (name, e, _) => m.insert name e
  let entry : FMap Nat := fns.foldl (init := {}) fun m f => m.insert f.id (refEntry.getD (names f.id) 0)
  let frame : FMap Nat := fns.foldl (init := {}) fun m f => m.insert f.id f.frameSize
  let tablesBase := match (ref.code[0]? : Option OffsetInstruction) with
    | some (.set o _ _ _) => o
    | _ => 0
  let l : Layout := { entry, frame, tablesBase, sentinel := size - 1, gpow := gpowTable size }
  return assembleAt l size fns

/-- Compare `ours` with the statement's program function by function, ours named by `names`; the number of
identical functions and the differing ones `(name, our length, its length, first differing offset)`. -/
def compareFns (ref : Reference) (names : FnId → String) (ours : Assembled) :
    Nat × Nat × Array (String × Nat × Nat × Nat) := Id.run do
  let mut same := 0
  let mut sameIns := 0
  let mut bad := #[]
  for i in List.range (max ref.fns.size ours.fns.size) do
    let (rn, re, rl) := ref.fns.getD i ("-", 0, 0)
    let (on, oe, ol) := match ours.fns[i]? with
      | some (f, e, l) => (names f, e, l)
      | none => ("-", 0, 0)
    let n := min rl ol
    let mut first := n
    let mut eq := 0
    for k in List.range n do
      if ref.code[re + k]? == ours.code[oe + k]? then eq := eq + 1
      else if first == n then first := k
    sameIns := sameIns + eq
    if rn == on && rl == ol && first == n then same := same + 1
    else bad := bad.push (if rn == on then rn else s!"{on}/{rn}", ol, rl, first)
  return (same, sameIns, bad)

def report (ref : Reference) (names : FnId → String) (ours : Assembled) (limit : Nat) : IO Bool := do
  let (same, sameIns, bad) := compareFns ref names ours
  IO.println s!"functions: {same} of {ref.fns.size} identical ({ours.fns.size} compiled)"
  IO.println s!"instructions: {sameIns} of {ref.code.size} equal at their offset ({ours.code.size} compiled)"
  for (name, ol, rl, first) in bad.toList.take limit do
    IO.println s!"  {name}: {ol} instructions for {rl}, first difference at offset {first}"
  if bad.size > limit then IO.println s!"  … and {bad.size - limit} more"
  return bad.isEmpty && ours.code.size == ref.code.size && ours.size == 2 ^ ref.logSize

/-- The checks that need no reference: the back end's invariants. -/
def selfChecks (name : String) (traced : List TracedFn) : IO Bool := do
  let checks ← orThrow (invariants (withConstTable traced))
  for (what, ok) in checks do
    unless ok do IO.println s!"{name}: FAILED: {what}"
  return checks.all (·.2)

/-- Whether the compiled functions are the statement's, value for value: names (ours by `names`), entries,
lengths and chunks. -/
def sameFunctions (names : FnId → String) (ours : Assembled) : Bool :=
  let fs := (ours.fns.toList.map (·.1)).zip ours.toFunctions
  fs.length == guestFunctions.length && (fs.zip guestFunctions).all fun ((id, a), b) =>
    names id == b.name && a.entryPc == b.entryPc && a.instructionCount == b.instructionCount &&
      a.chunks == b.chunks

/-- The first slot at which the statement's program and the compiled one differ, the padding included. -/
def firstDifference (ours : Assembled) : Option Nat :=
  (List.range (2 ^ Data.logSize)).find? fun pc =>
    instructionAtPc guestFunctions pc != ours.code.getD pc .padding

def check : IO UInt32 := do
  let ref := reference
  let P ← orThrow (guestElab ())
  let sound ← selfChecks "guest" (P.map (·.1))
  if sound then IO.println "the back end's invariants hold"
  let ours ← orThrow (compileTraced (P.map (·.1)))
  let names := fnNames (P.map (·.1))
  let same ← report ref names ours 20
  let sized := ours.size == 2 ^ Data.logSize && ours.code.size == Data.codeLen && sameFunctions names ours
  match firstDifference ours with
  | none =>
      if same && sized then
        IO.println s!"identical: the statement's functions value for value, and the {2 ^ Data.logSize} slots \
          of its program, {ours.code.size} instructions in {ours.fns.size} functions and the padding"
        return if sound then 0 else 1
      else
        IO.println "the slots agree, the function tables or the sizes do not"
        return 1
  | some pc =>
      IO.println s!"first difference at pc {pc}: {showOp (ours.code.getD pc .padding)} for \
        {showOp (instructionAtPc guestFunctions pc)}"
      return 1

def functions (args : List String) : IO UInt32 := do
  let limit := match args with
    | [n] => n.toNat!
    | _ => 40
  let P ← guestCore
  let ours ← atReference reference P
  let ok ← report reference (fnNames P) ours limit
  return if ok then 0 else 1

/-- A function's code beside the statement's, up to its thirtieth difference. -/
def «show» (name : String) : IO UInt32 := do
  let P ← guestCore
  let ref := reference
  let ours ← atReference ref P
  let some (_, re, rl) := ref.fns.find? (·.1 == name) | return 0
  let names := fnNames P
  let some (_, oe, ol) := ours.fns.find? (names ·.1 == name) | return 0
  IO.println s!"-- {ol} instructions for {rl}"
  let mut shown := 0
  for k in List.range (max rl ol) do
    let a := if k < ol then (ours.code[oe + k]?.map showOp).getD "-" else "-"
    let b := if k < rl then (ref.code[re + k]?.map showOp).getD "-" else "-"
    if a != b then shown := shown + 1
    if shown ≤ 30 then
      IO.println s!"{k}: {a}{if a == b then "" else s!"    <<<< {b}"}"
  return 0

/-- A function's core IR. -/
def core (name : String) : IO UInt32 := do
  let P ← guestCore
  let some f := P.find? (·.name == name) | do IO.eprintln s!"no function {name}"; return 1
  IO.println (Interp.showFn f.core)
  return 0

/-- Compile each program and write it to `DIR/<name>.txt`, and for those marked its public input and
streams to `DIR/<name>.inputs` (`LeanVMTests.Programs.inputsText`), or with `checkOnly` fail when a
file differs; `what` names the command that writes them. -/
def exportAll (what : String) (programs : List (LeanVMTests.Programs.TestProgram × Bool))
    (dir : String) (checkOnly : Bool) : IO UInt32 := do
  let mut failed := false
  for (t, inputs) in programs do
    match t.elab with
    | .error e =>
        IO.eprintln s!"{t.name}: {e}"
        failed := true
    | .ok fns =>
        unless ← selfChecks t.name (fns.map (·.1)) do failed := true
        match Lines.compileLines fns with
        | .error e =>
            IO.eprintln s!"{t.name}: {e}"
            failed := true
        | .ok (c, lines) =>
            let files := (s!"{dir}/{t.name}.txt", render c (fnNames (fns.map (·.1))) ++ renderLines lines) ::
              if inputs then [(s!"{dir}/{t.name}.inputs", LeanVMTests.Programs.inputsText t)] else []
            for (path, text) in files do
              if checkOnly then
                let current ← if ← System.FilePath.pathExists path then IO.FS.readFile path else pure ""
                if current != text then
                  IO.eprintln s!"{path} is stale: run `lake exe guest-backend export {what} {dir}`"
                  failed := true
              else
                IO.FS.createDirAll dir
                IO.FS.writeFile path text
            unless checkOnly do
              IO.println s!"{t.name}: {c.code.size} instructions, size {c.size}, main frame {c.mainFrame}"
  return if failed then 1 else 0

/-- The test programs, with the inputs they declare, the verifiers' fixture program at each of its step counts, and
the programs of the VM's and the prover's tests, whose tests give their inputs. -/
def testPrograms : List (LeanVMTests.Programs.TestProgram × Bool) :=
  LeanVMTests.Programs.Basic.all.map (·, true) ++
    (LeanVMTests.Programs.Chain.all ++ LeanVMTests.Programs.Vm.all ++
      LeanVMTests.Programs.Fixes.all).map (·, false)

def time : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let P ← guestCore
  let t1 ← IO.monoMsNow
  IO.println s!"elaborate: {t1 - t0} ms, {P.length} functions"
  let (pfns, tables) ← orThrow (placeProgram P)
  let t2 ← IO.monoMsNow
  IO.println s!"place: {t2 - t1} ms, {tables.len} jump table slots"
  let (lowered, fills) := pfns.foldl (init := (#[], #[])) fun (ls, fills) pf =>
    let (l, f) := emitFn pf.fn
    (ls.push l, fills ++ f)
  let n := lowered.foldl (fun n (l : Lowered) => n + l.code.size) 0
  let t3 ← IO.monoMsNow
  IO.println s!"emit: {t3 - t2} ms, {n} instructions"
  let a := assemble lowered.toList (tableSlots tables.len fills tables.entries)
  let t4 ← IO.monoMsNow
  IO.println s!"assemble: {t4 - t3} ms, {a.code.size} instructions, size {a.size}, {a.hints.size} hinted pcs"
  IO.println s!"total: {t4 - t0} ms"
  return 0

/-- The modedness check (`Compiler.modedB`, a clause of `ModedFacts`) on every function of the
guest as placed, with the hints the back end gives it: the functions that fail it, and its time beside placement's; then
the jump tables' check (`Compiler.tablesB`, a clause of `ModedFacts` too) at the lowered program's slots. -/
def moded : IO UInt32 := do
  let P ← guestCore
  let t0 ← IO.monoMsNow
  let (pfns, _) ← orThrow (placeProgram P)
  let t1 ← IO.monoMsNow
  let fns ← orThrow (hoistFns (sigTable P) (pfns.map (·.fn)))
  let bad := (P.zip (pfns.zip fns)).filterMap fun (tf, pf, l) => if modedB tf pf l.hintsAt then none else some tf.name
  let t2 ← IO.monoMsNow
  IO.println s!"moded: {P.length - bad.length} of {P.length} functions pass, in {t2 - t1} ms (placement: {t1 - t0} ms)"
  for b in bad do IO.println s!"not moded: {b}"
  let (_, slots) ← orThrow (lowerProgram P)
  let badT := (P.zip pfns).filterMap fun (tf, pf) =>
    if tablesB slots pf.fn.body then none else some tf.name
  IO.println s!"tables: {P.length - badT.length} of {P.length} functions read their jump tables within the {slots.size} slots, a dispatch's slots its callees' entries"
  for b in badT do IO.println s!"table not in the slots: {b}"
  return (if bad.isEmpty && badT.isEmpty then 0 else 1)

/-- The loop-shape check (`Compiler.Complete.loopB`, a clause of `ModedFacts`) on every function of
the guest as placed: the functions that fail it, and its time. -/
def loops : IO UInt32 := do
  let P ← guestCore
  let (pfns, _) ← orThrow (placeProgram P)
  let lps := loopTable P
  let t0 ← IO.monoMsNow
  let bad := (P.zip pfns).filterMap fun (tf, pf) =>
    if Complete.loopB lps tf pf then none else some tf.name
  let t1 ← IO.monoMsNow
  IO.println s!"loops: {P.length - bad.length} of {P.length} functions pass, in {t1 - t0} ms"
  for b in bad do IO.println s!"loop shape fails: {b}"
  return (if bad.isEmpty then 0 else 1)

mutual
/-- Whether a statement has a `match` or a `dispatch`, at any depth. -/
def hasSel : Stmt → Bool
  | .ite _ z n => hasSelList z || hasSelList n
  | .match_ .. => true
  | .dispatch .. => true
  | _ => false

def hasSelList : List Stmt → Bool
  | [] => false
  | s :: ss => hasSel s || hasSelList ss
end

/-- What `fn_sound` asks of the guest's functions beside the check of their placement. Every function needs that check
(`Compiled.Cpl.GuestChecks`): no theorem says that placement is right. Those with a `match` or a `dispatch` also have
a selector obligation. -/
def coverage : IO UInt32 := do
  let P ← guestCore
  let chained := P.filter fun tf => tf.trace.any fun e => match e with
    | .chain => true
    | _ => false
  let sel := P.filter fun tf => hasSelList tf.core.body
  IO.println s!"functions: {P.length}, each sound by the kernel's check of its placement (fn_sound; main by program_sound)"
  IO.println s!"with a chain of matches: {chained.length}"
  IO.println s!"  {chained.map (·.name)}"
  IO.println s!"with a match or a dispatch (a selector obligation): {sel.length}"
  IO.println s!"with neither (fn_sound_plain, no obligation but the callees'): {P.length - sel.length}"
  return 0

end GuestBackend

def main (args : List String) : IO UInt32 := do
  match args with
  | ["check"] => GuestBackend.check
  | "functions" :: rest => GuestBackend.functions rest
  | ["show", name] => GuestBackend.show name
  | ["core", name] => GuestBackend.core name
  | ["export", "programs", dir] => GuestBackend.exportAll "programs" GuestBackend.testPrograms dir false
  | ["export", "programs", dir, "--check"] => GuestBackend.exportAll "programs" GuestBackend.testPrograms dir true
  | ["export", "snippets", dir] =>
      GuestBackend.exportAll "snippets" (LeanVMTests.Programs.Snippets.all.map (·, false)) dir false
  | ["export", "snippets", dir, "--check"] =>
      GuestBackend.exportAll "snippets" (LeanVMTests.Programs.Snippets.all.map (·, false)) dir true
  | ["time"] => GuestBackend.time
  | ["moded"] => GuestBackend.moded
  | ["loops"] => GuestBackend.loops
  | ["coverage"] => GuestBackend.coverage
  | _ =>
      IO.eprintln "usage: guest-backend check | functions [N] | show NAME | core NAME | export programs|snippets DIR [--check] | time | moded | loops | coverage"
      return 2
