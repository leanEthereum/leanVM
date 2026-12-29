import Lean

/-!
# The jump tables the proofs state

`lake env lean --run cli/DumpJumpTables.lean`, from `Proofs/lean_prover_asm` after building the modules of `roots`:
the relative jump tables (`.long target - table`) that the proofs state as hypotheses, for
`Bridge/rustc_prover/ingest/rodata-closure.py --tables` (`rodata.sh` joins this output to `dump-tables`'). The
program imports `roots` with their private parts and reads the declarations; it links no code of them, so it needs
their `.olean` files only.

One line per table: `@jt`, the hypothesis, the table's label, the number of targets and the targets in order,
space-separated, tab-separated. The tables:

* every `RelJtAt _ _ jt targets` with closed `jt` and `targets` in the type or the value of a declaration of the
  scanned modules (`relJtSites`);
* every `JumpTab _ _ jt n target` and `JumpAt _ _ jt target` (38 entries) with closed `jt`, `n` and `target` there
  (`jumpTabSites`), its targets `target 0` to `target (n - 1)`: the setups' (`Statement/Runtime/Setup.lean`);
* every entry of `Image.jumps` in the image lists of the end theorems (`imageJumps`);
* `HintsJtAt` (`hintsJtLabel`, `hintsJtTargets`), `ProgramNew.JumpTablesOk` (each of `ProgramNew.jumpTables`) and
  `JTEntryAt` (`fixupsJT`, `fixupsArm` up to its first empty label);
* `DecodeOp.TableAt` and `JumpTableAt`, which state their targets as directive indices of the function's code
  (`armAt`, `jumpTargets`): each target is the label of that directive of the ingested `code`, else
  `?directive<i>`, which the check rejects.

Then one line `@jtlabel`, the label and a declaration that names it, for every string literal `.LJTI…` in the type
or the value of a declaration of the scanned modules (`jtLabels`): the check fails on such a label that no `@jt`
line states. The scanned modules are the statement's (`Bridge.ProverAsm`) and the proofs' (`ProverX64V3Clmul`,
`ProverAsm`) that `roots` import, not the ingested code; a theorem's proof is not scanned. The values are computed by
reduction (`whnf`), not by running code.
-/

open Lean Meta

/-- The modules whose declarations state the jump tables, with all they import, and the ingested code whose labels
`JumpTableAt`'s directive indices name (`Shim/Contracts.lean` does not import it). -/
def roots : Array Name :=
  #[`ProverX64V3Clmul.Shim.Contracts, `ProverX64V3Clmul.Shim.Start.Callees, `ProverAsm.Runtime.FinishSite,
    `Bridge.ProverAsm.Statement.Runtime, `Bridge.ProverX64V3Clmul.Code.Prove.LeanvmProverProve,
    `ProverAsm.Contract.Prove.ImageLists]

/-- The modules the scans read: the statement's and the proofs', not the ingested code. -/
def scannedModule (m : Name) : Bool :=
  m.getRoot == `ProverX64V3Clmul || m.getRoot == `ProverAsm || (`Bridge.ProverAsm).isPrefixOf m

/-- The subterms of `e` that satisfy `p`, each distinct subterm visited once. -/
partial def subterms (p : Expr → Bool) (e : Expr) : StateM (Std.HashSet Expr × Array Expr) Unit := do
  if (← get).1.contains e then return
  modify fun s ↦ (s.1.insert e, if p e then s.2.push e else s.2)
  match e with
  | .app f x => subterms p f; subterms p x
  | .lam _ t b _ | .forallE _ t b _ => subterms p t; subterms p b
  | .letE _ t v b _ => subterms p t; subterms p v; subterms p b
  | .mdata _ b | .proj _ _ b => subterms p b
  | _ => pure ()

/-- Each scanned declaration's name with each subterm of its type and, for a definition, of its value that
satisfies `p`, by name. -/
def scan (env : Environment) (p : Expr → Bool) : Array (Name × Expr) := Id.run do
  let mods := env.header.moduleNames
  let mut out := #[]
  for (n, ci) in env.constants.map₁.toList do
    let some i := env.getModuleIdxFor? n | continue
    unless scannedModule mods[i.toNat]! do continue
    let es := match ci with
      | .defnInfo d => #[ci.type, d.value]
      | _ => #[ci.type]
    for e in es do
      let ((), (_, hits)) := (subterms p e).run ({}, #[])
      for h in hits do out := out.push (n, h)
  return out.qsort fun a b ↦ a.1.toString < b.1.toString

/-- The elements of a list that reduces to a literal. -/
partial def listElems (e : Expr) : MetaM (List Expr) := do
  let e ← whnf e
  if e.isAppOfArity ``List.cons 3 then return e.appFn!.appArg! :: (← listElems e.appArg!)
  if e.isAppOfArity ``List.nil 1 then return []
  throwError "not a list: {e}"

def str (e : Expr) : MetaM String := do
  match ← whnf e with
  | .lit (.strVal s) => return s
  | e => throwError "not a string: {e}"

/-- A numeral: a literal, `OfNat.ofNat _ n _`, or a definition whose value is one. Read off the terms, not by
`whnf`, which an environment imported without its extensions does not take through instances. -/
partial def nat (e : Expr) : MetaM Nat := do
  match e with
  | .lit (.natVal n) => return n
  | .const n _ =>
    let some (.defnInfo d) := (← getEnv).find? n | throwError "not a number: {e}"
    nat d.value
  | _ =>
    if e.isAppOfArity ``OfNat.ofNat 3 then nat e.appFn!.appArg! else throwError "not a number: {e}"

def strs (e : Expr) : MetaM (List String) := do (← listElems e).mapM str

/-- One reduction step of `e` for the readers below: `whnfCore` (beta, a matcher on literals, a projection), else
the head constant's definition unfolded once. `whnf` does not do: it runs a `List.getD` into `Option.rec` over
`getElem?` and stops there. -/
def step? (e : Expr) : MetaM (Option Expr) := do
  let e' ← whnfCore e
  if e' != e then return some e'
  unfoldDefinition? e

/-- The elements of a list: a literal (`List.cons`, `List.nil`), or one a step makes so. `List.append`, `List.map` and
`List.range` are read by their equations: a step does not unfold their recursion. -/
partial def listE (e : Expr) : MetaM (List Expr) := do
  let e := e.headBeta
  if e.isAppOfArity ``List.cons 3 then return e.appFn!.appArg! :: (← listE e.appArg!)
  if e.isAppOfArity ``List.nil 1 then return []
  if e.isAppOfArity ``List.append 3 then return (← listE e.appFn!.appArg!) ++ (← listE e.appArg!)
  if e.isAppOfArity ``List.map 4 then
    let f := e.appFn!.appArg!
    return (← listE e.appArg!).map fun x ↦ (mkApp f x).headBeta
  if e.isAppOfArity ``List.range 1 then return (List.range (← nat e.appArg!)).map mkRawNatLit
  match ← step? e with
  | some e' => listE e'
  | none => throwError "not a list: {e}"

/-- A numeral: one `nat` reads, or one a step makes so. -/
partial def natW (e : Expr) : MetaM Nat := do
  let e := e.headBeta
  let r ← try (some <$> nat e) catch _ => pure none
  if let some n := r then return n
  match ← step? e with
  | some e' => natW e'
  | none => throwError "not a number: {e}"

/-- The truth of an equation of numerals, or of an `∨` of such. -/
partial def propE (e : Expr) : MetaM Bool := do
  if e.isAppOfArity ``Eq 3 then return (← natW e.appFn!.appArg!) == (← natW e.appArg!)
  if e.isAppOfArity ``Or 2 then return (← propE e.appFn!.appArg!) || (← propE e.appArg!)
  throwError "not an equation of numerals: {e}"

/-- A string: a literal, an `if` on numerals, `List.getD` of a literal list at a numeral, or one a step makes so. -/
partial def strE (e : Expr) : MetaM String := do
  let e := e.headBeta
  if let .lit (.strVal s) := e then return s
  if e.isAppOfArity ``ite 5 then
    let a := e.getAppArgs
    return ← strE (if ← propE a[1]! then a[3]! else a[4]!)
  if e.isAppOfArity ``List.getD 4 then
    let a := e.getAppArgs
    return ← strE ((← listE a[1]!).getD (← natW a[2]!) a[3]!)
  match ← step? e with
  | some e' => strE e'
  | none => throwError "not a string: {e}"

/-- The labels of the ingested function `ns`'s `code` by directive index, from the ingest's kernel-checked facts
`code[o]? = some (.label l)` (one per label, `RustcIngest/Core.lean`). -/
def codeLabels (env : Environment) (ns : Name) : MetaM (Std.HashMap Nat String) := do
  let code := ns ++ `code
  let mut out := {}
  for (n, ci) in env.constants.map₁.toList do
    unless ns.isPrefixOf n do continue
    let .thmInfo _ := ci | continue
    let t := ci.type
    unless t.isAppOfArity ``Eq 3 do continue
    let lhs := t.appFn!.appArg!
    let rhs := t.appArg!
    unless rhs.isAppOfArity ``Option.some 2 && rhs.appArg!.isAppOfArity `Kraken.Directive.label 3 do continue
    let args := lhs.getAppArgs
    unless lhs.getAppFn.isConstOf ``GetElem?.getElem? && args.size == 7 && args[5]!.isConstOf code do continue
    out := out.insert (← nat args[6]!) (← str rhs.appArg!.appArg!)
  return out

/-- The label of directive `i` in `labels`, else `?directive<i>`. -/
def labelAt (labels : Std.HashMap Nat String) (i : Nat) : String := labels.getD i s!"?directive{i}"

def jtLine (src : Name) (jt : String) (targets : List String) : String :=
  s!"@jt\t{src}\t{jt}\t{targets.length}\t{" ".intercalate targets}"

/-- No variable is free in `e`: a lemma about any table (its label or targets a bound variable) states none. -/
def closed (e : Expr) : Bool := !e.hasLooseBVars && !e.hasFVar && !e.hasMVar

/-- The distinct closed tables and targets of the `RelJtAt` the scanned declarations state. -/
def relJtSites (env : Environment) : MetaM (Array String) := do
  let mut seen : Std.HashSet (String × List String) := {}
  let mut out := #[]
  for (n, e) in scan env (·.isAppOfArity `ProverX64V3Clmul.Shim.RelJtAt 4) do
    let args := e.getAppArgs
    unless closed args[2]! && closed args[3]! do continue
    let t := (← str args[2]!, ← strs args[3]!)
    if seen.contains t then continue
    seen := seen.insert t
    out := out.push (jtLine n t.1 t.2)
  return out

/-- The functions of std whose tables `TopoImage` states and that the ingest does not print, so `prover-names.txt` does
not name them, each with its number `n` in the pinned assembly (`.Lfunc_begin<n>` after its symbol): `std::fs::exists` and
`<Component as PartialEq>::eq`. The check rejects a number that is not the table's own. -/
def unprinted : List (String × Nat) := [("FsExists", 1108), ("PathComponentEq", 977)]

/-- A block's label as the check reads it: `.L<Name>_<k>` of a function of `unprinted` is the assembly's `.LBB<n>_<k>`. -/
def asmLabel (l : String) : String :=
  match unprinted.find? fun (f, _) ↦ l.startsWith s!".L{f}_" with
  | some (f, n) => s!".LBB{n}_{l.drop (f.length + 3)}"
  | none => l

/-- The distinct closed tables and targets of the `JumpTab` and `JumpAt` the scanned declarations state. -/
def jumpTabSites (env : Environment) : MetaM (Array String) := do
  let tab := `ProverAsm.Runtime.JumpTab
  let at38 := `ProverAsm.Runtime.JumpAt
  for n in [tab, at38] do
    unless env.contains n do throwError "no {n}"
  let mut seen : Std.HashSet (String × List String) := {}
  let mut out := #[]
  for (n, e) in scan env (fun e ↦ e.isAppOfArity tab 5 || e.isAppOfArity at38 4) do
    let args := e.getAppArgs
    unless (args.extract 2 args.size).all closed do continue
    -- `JumpAt d t target` is `JumpTab d t 38 target`: its size is read off that definition
    let args ← if args.size == 5 then pure args else do
      let some e ← unfoldDefinition? e | throwError "JumpAt does not unfold"
      unless e.isAppOfArity tab 5 do throwError "JumpAt is not a JumpTab: {e}"
      pure e.getAppArgs
    let targets ← (List.range (← natW args[3]!)).mapM fun i ↦ asmLabel <$> strE (mkApp args[4]! (mkNatLit i))
    let t := (← strE args[2]!, targets)
    if seen.contains t then continue
    seen := seen.insert t
    out := out.push (jtLine n t.1 t.2)
  return out

/-- The image lists: `proveImage` and `executeImage` are sums of these. -/
def imageLists : List Name :=
  [`startImage, `setupImage, `runImage, `proveOnly].map (`ProverAsm.Contract.Prove.EntryImage ++ ·)

/-- A pair: a literal, or one a step makes so. -/
partial def pairE (e : Expr) : MetaM (Expr × Expr) := do
  let e := e.headBeta
  if e.isAppOfArity ``Prod.mk 4 then return (e.appFn!.appArg!, e.appArg!)
  match ← step? e with
  | some e' => pairE e'
  | none => throwError "not a pair: {e}"

/-- The jump tables of the image lists: each entry of `Image.jumps`, with its targets in order. -/
def imageJumps (env : Environment) : MetaM (Array String) := do
  let field := `ProverAsm.Contract.Prove.EntryImage.Image.jumps
  let mut out := #[]
  for n in imageLists do
    for c in [field, n] do
      unless env.contains c do throwError "no {c}"
    for p in ← listE (mkApp (mkConst field) (mkConst n)) do
      let (jt, targets) ← pairE p
      out := out.push (jtLine n (← strE jt) (← (← listE targets).mapM fun t ↦ asmLabel <$> strE t))
  return out

/-- Each `.LJTI…` string literal of the scanned declarations, with the first declaration naming it. -/
def jtLabels (env : Environment) : Array String := Id.run do
  let mut seen : Std.HashSet String := {}
  let mut out := #[]
  for (n, e) in scan env (fun | .lit (.strVal s) => s.startsWith ".LJTI" | _ => false) do
    let .lit (.strVal s) := e | continue
    if seen.contains s then continue
    seen := seen.insert s
    out := out.push s!"@jtlabel\t{s}\t{n}"
  return out

def dump (env : Environment) : MetaM (Array String) := withTransparency .all do
  let c (n : Name) : Expr := mkConst n
  let mut out := (← relJtSites env) ++ (← jumpTabSites env) ++ (← imageJumps env)
  out := out.push (jtLine `ProverX64V3Clmul.Shim.HintsJtAt (← str (c `ProverX64V3Clmul.Shim.hintsJtLabel))
    (← strs (c `ProverX64V3Clmul.Shim.hintsJtTargets)))
  for t in ← listElems (c `ProverX64V3Clmul.Shim.ProgramNew.jumpTables) do
    let t ← whnf t
    unless t.isAppOfArity ``Prod.mk 4 do throwError "not a pair: {t}"
    out := out.push (jtLine `ProverX64V3Clmul.Shim.ProgramNew.JumpTablesOk (← str t.appFn!.appArg!)
      (← strs t.appArg!))
  -- `fixupsArm i` is `[…].getD i ""`: its list, read off its definition
  let some (.defnInfo arm) := env.find? `ProverAsm.Runtime.fixupsArm | throwError "no fixupsArm"
  let arms ← lambdaTelescope arm.value fun _ b ↦ do
    unless b.isAppOfArity ``List.getD 4 do throwError "fixupsArm is not a List.getD: {b}"
    strs b.appFn!.appFn!.appArg!
  out := out.push (jtLine `ProverAsm.Runtime.JTEntryAt (← str (c `ProverAsm.Runtime.fixupsJT)) arms)
  let idx (n : Name) : MetaM (List Nat) := do (← listElems (c n)).mapM nat
  let opLabels ← codeLabels env `ProverX64V3Clmul.Prove.LeanvmProverPinDecodeOp
  out := out.push (jtLine `ProverX64V3Clmul.Shim.DecodeOp.TableAt (← str (c `ProverX64V3Clmul.Shim.DecodeOp.tableLabel))
    ((← idx `ProverX64V3Clmul.Shim.DecodeOp.armAt).map (labelAt opLabels)))
  let proveLabels ← codeLabels env `ProverX64V3Clmul.Prove.LeanvmProverProve
  out := out.push (jtLine `ProverX64V3Clmul.Shim.JumpTableAt (← str (c `ProverX64V3Clmul.Shim.jumpTableLabel))
    ((← idx `ProverX64V3Clmul.Shim.jumpTargets).map (labelAt proveLabels)))
  return out ++ jtLabels env

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules (roots.map ({ module := ·, importAll := true })) {} (loadExts := false)
  let ctx : Core.Context :=
    { fileName := "DumpJumpTables", fileMap := default, maxHeartbeats := 0, maxRecDepth := 100000 }
  let (lines, _) ← ((dump env).run' {} {}).toIO ctx { env }
  for l in lines do IO.println l
  return 0
