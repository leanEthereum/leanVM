import Lean

/-!
# The meaning of `stack_offsets_x64`'s copy of the statement's `stackOffsets`

Run by `spec-copy-check.sh`, which gives each mode its search path, beside the toolchain's own. Each mode reads
compiled modules, not text: equal text in two files can elaborate to different terms.

* `same PATH` imports `Statement.Keccak` and `Statement.Verifier.Layout` (the statement's) and
  `StackOffsetsX64.StackOffsetsSpec` (the copy's), each with its private part. It guarantees:
  - the kernel declarations of `LeanVM.bitLength`, `LeanVM.log2Ceil` and `LeanVM.Protocol.Verifier.stackOffsets`,
    and of every declaration they reach outside `Init` and `Std` (the auxiliary declarations named under them), are
    those of the copy, of the same kind with the same universe parameters, type and value, with each name under one
    of the three mapped to the copy's; anything else they reach (a shadow of a core name, a local instance) fails, and
    both sides load `Init` and `Std` from the one toolchain;
  - the copy's module declares nothing beyond what its three definitions reach;
  - in the statement modules it loads, only `busLayout` and `placementsOf` (`statementUsers`) and their auxiliary
    declarations name the statement's `stackOffsets`, both do, and each of their uses passes the result straight to
    a core declaration or to a `match` that names only core ones (`crookedUses`), so a wrapper that a local macro
    puts in place of their use fails. What their bodies then do with it, and the statement modules it does not
    load (`LeanVmGuestProver`, which needs the generated data), are the statement review's.
* `refers PATH MODULE THEOREM...` imports `MODULE` and follows, from the types of the theorems, the constants named by
  every type, the value of every definition and the constructors of every inductive type, not the proofs. It
  guarantees:
  - the constants it reaches with a name part `stackOffsets`, `log2Ceil` or `bitLength` are the copy's three and
    their auxiliary declarations, declared in the copy's module, the copy's `stackOffsets` among them;
  - `StackOffsetsX64.BodySorted.SortedReturned`, which states the result, is reached; its value names, beside the
    declarations of `Init`, `Std` and Kraken, only the copy's `stackOffsets` and `sortedReturnedNames`; and each of
    its uses of the copy's `stackOffsets` is `Prod.fst` or `Prod.snd` of it applied to a bound variable, the log size
    cast to `Int` by the core cast and the offsets given to `WordsAt` (`readsResult`);
  - every loaded module under `StackOffsetsX64` imports only `Init`, Kraken and modules under `StackOffsetsX64`, and
    registers no macro, elaborator, syntax category, parser or token but the tactic macros of `tacticMacroKinds` and
    the tokens of their patterns: a module that redefined how `stackOffsets s` elaborates, through a macro, a term
    elaborator or new syntax, fails, and a local macro in `BodySorted`, which no module records, shows in
    `SortedReturned`'s value.
  The definitions `SortedReturned` names (`WordsAt`, `Unchanged`, `alignUp8`, `sortStackBytes`) are the proof's, and
  their meaning is the reader's.
-/

open Lean

private def statementStackOffsets : Name := `LeanVM.Protocol.Verifier.stackOffsets

private def copyStackOffsets : Name := `StackOffsetsX64.StackOffsetsSpec.stackOffsets

private def copyModule : Name := `StackOffsetsX64.StackOffsetsSpec

private def statementRoots : List Name := [`LeanVM.bitLength, `LeanVM.log2Ceil, statementStackOffsets]

private def copyRoots : List Name :=
  [`StackOffsetsX64.StackOffsetsSpec.bitLength, `StackOffsetsX64.StackOffsetsSpec.log2Ceil, copyStackOffsets]

/-- The statement's declarations that name its `stackOffsets`, in the modules that `same` loads: `busLayout` and
`placementsOf`, which lay out the bus and the committed columns. -/
private def statementUsers : List Name :=
  [`LeanVM.Protocol.Verifier.busLayout, `LeanVM.Protocol.Verifier.placementsOf]

/-- The declarations of this package that `SortedReturned`'s value names beside the copy's `stackOffsets`. -/
private def sortedReturnedNames : List Name :=
  [`StackOffsetsX64.Allocator.alignUp8, `StackOffsetsX64.BodySorted.sortStackBytes,
    `StackOffsetsX64.WordArrays.Unchanged, `StackOffsetsX64.WordArrays.WordsAt]

/-- The syntax kinds of the tactic macros that `MachineSteps` exports, the only macros and parsers that a module under
`StackOffsetsX64` may register for the modules after it: each adds a tactic under a keyword of its own. -/
private def tacticMacroKinds : List Name :=
  [`StackOffsetsX64.MachineSteps.tacticAddress_bound, `StackOffsetsX64.MachineSteps.tacticRow_step__,
    `StackOffsetsX64.MachineSteps.tacticBody_step__, `StackOffsetsX64.MachineSteps.tacticMem_present_,
    `StackOffsetsX64.MachineSteps.tacticMem_load_, `StackOffsetsX64.MachineSteps.tacticKeep_loads]

/-- The tokens that the tactic macros' patterns register, all of them tokens of Lean's own syntax. -/
private def patternTokens : List String := ["$", "_", "(", ")", ":"]

/-- The module that declares `c`, if any. -/
private def moduleOf (env : Environment) (c : Name) : Option Name :=
  (env.getModuleIdxFor? c).map (env.header.moduleNames[·.toNat]!)

/-- Whether `c` lies in a module under one of `roots`. -/
private def declaredUnder (env : Environment) (roots : List Name) (c : Name) : Bool :=
  (moduleOf env c).any fun m => roots.any (·.isPrefixOf m)

/-- Whether `c` lies in a module of `Init` or `Std`. -/
private def inCore (env : Environment) (c : Name) : Bool :=
  declaredUnder env [`Init, `Std] c

/-- Whether `c` is an auxiliary declaration that Lean generates for `owner`: its `match`, a proof, an equation. -/
private def auxiliaryOf (owner c : Name) : Bool :=
  match c with
  | .str p s => p == owner && ["match_", "_proof_", "eq_", "_unary", "_binary", "_sunfold"].any (s.startsWith ·)
  | _ => false

/-- The root among `roots` that `c` is, or that `c` is named under. -/
private def rootOf (roots : List Name) (c : Name) : Option Name :=
  roots.find? (·.isPrefixOf c)

/-- `c` with its root among `source` replaced by the root at the same position in `target`. -/
private def mapName (source target : List Name) (c : Name) : Name :=
  match (source.zip target).find? (·.1.isPrefixOf c) with
  | some (a, b) => c.replacePrefix a b
  | none => c

/-- The constants that the declaration `c` names: its type, its value if it has one, the constructors of an inductive
type; the proof of a theorem only when `proofs` holds. -/
private def namedBy (env : Environment) (proofs : Bool) (c : Name) : Array Name :=
  match env.find? c with
  | none => #[]
  | some ci =>
    let values := match ci with
      | .defnInfo v => [v.value]
      | .opaqueInfo v => [v.value]
      | .thmInfo v => if proofs then [v.value] else []
      | _ => []
    let ctors := match ci with
      | .inductInfo v => v.ctors.toArray
      | _ => #[]
    ((ci.type :: values).foldl (fun acc e => acc ++ e.getUsedConstants) #[]) ++ ctors

/-- The declarations reached from `roots` through `namedBy`, without entering those for which `stop` holds, and the
names they reach that the environment does not hold. -/
private def reach (env : Environment) (roots : List Name) (proofs : Bool) (stop : Name → Bool) :
    NameSet × NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut missing : NameSet := {}
  let mut todo := roots.toArray
  while 0 < todo.size do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c || stop c then continue
    if env.contains c then
      seen := seen.insert c
      todo := todo ++ namedBy env proofs c
    else
      missing := missing.insert c
  return (seen, missing)

/-- Each application of the constant `f` in `e` (or `f` alone), with the application that holds it as an argument, if
any. -/
private partial def uses (f : Name) (e : Expr) (parent : Option Expr := none) : Array (Expr × Option Expr) :=
  match e with
  | .app .. =>
    let head := e.getAppFn
    let here := if head.isConstOf f then #[(e, parent)] else #[]
    let inHead := if head.isConst then #[] else uses f head
    e.getAppArgs.foldl (fun acc a => acc ++ uses f a (some e)) (here ++ inHead)
  | .const n _ => if n == f then #[(e, parent)] else #[]
  | .lam _ t b _ | .forallE _ t b _ => uses f t ++ uses f b
  | .letE _ t v b _ => uses f t ++ uses f v ++ uses f b
  | .mdata _ b => uses f b parent
  | .proj _ _ b => uses f b (some e)
  | _ => #[]

/-- The fields of a declaration that the comparison reads: its kind, universe parameters, type, value and, for a
definition, its safety. -/
private def shape (ci : ConstantInfo) : String × List Name × Expr × Option Expr × String :=
  let kind := match ci with
    | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem" | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quot" | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  let safety := match ci with
    | .defnInfo v => toString (repr v.safety)
    | _ => ""
  (kind, ci.levelParams, ci.type, ci.value? (allowOpaque := true), safety)

/-- The uses of the statement's `stackOffsets` in the value of `user` that do not apply it to one argument and pass
the result straight to a core declaration or to a `match` (`match_1`, ..., which Lean shares between declarations
with the same patterns) that names only core declarations, each by the declaration it is passed to, if any. -/
private def crookedUses (env : Environment) (user : Name) : Array Name :=
  let value := ((env.find? user).bind (·.value? (allowOpaque := true))).getD (.sort .zero)
  (uses statementStackOffsets value).filterMap fun (e, parent) =>
    let head := (parent.map (·.getAppFn.constName)).getD .anonymous
    let isMatch := match head with | .str _ s => s.startsWith "match_" | _ => false
    let straight := e.getAppNumArgs == 1 && parent.isSome &&
      (inCore env head || (isMatch && (namedBy env true head).all (inCore env)))
    if straight then none else some head

/-- Whether each use of the copy's `stackOffsets` in `value` is `Prod.fst` or `Prod.snd` of it applied to a bound
variable, with the log size cast to `Int` by `instNatCastInt` and the offsets given to `WordsAt`. -/
private def readsResult (value : Expr) : Bool :=
  let projected (p : Expr) := p.getAppNumArgs == 3 &&
    p.getArg! 0 == mkApp (mkConst ``List [.zero]) (mkConst ``Nat) && p.getArg! 1 == mkConst ``Nat
  let read (field : Name) (accepts : Expr → Bool) :=
    (uses field value).all fun (p, parent) =>
      !(p.getAppNumArgs == 3 && (p.getArg! 2).getAppFn.isConstOf copyStackOffsets) || parent.any accepts
  (uses copyStackOffsets value).all (fun (e, parent) =>
      e.getAppNumArgs == 1 && (e.getArg! 0).isBVar &&
        parent.any fun p => (p.getAppFn.isConstOf ``Prod.fst || p.getAppFn.isConstOf ``Prod.snd) && projected p) &&
    read ``Prod.snd (fun p => p.getAppFn.isConstOf ``Nat.cast && p.getAppNumArgs == 3 &&
      p.getArg! 0 == mkConst ``Int && p.getArg! 1 == mkConst ``instNatCastInt) &&
    read ``Prod.fst (fun p => p.getAppFn.isConstOf `StackOffsetsX64.WordArrays.WordsAt)

private def importAll (path : List System.FilePath) (modules : Array Name) : IO Environment := do
  initSearchPath (← findSysroot) path
  importModules (modules.map fun m => ({ module := m, importAll := true } : Import)) {} (loadExts := false)

/-- The `same` mode's failures (module docstring). -/
private def same (env : Environment) : List String := Id.run do
  let stop := inCore env
  let (stmt, stmtMissing) := reach env statementRoots true stop
  let (copy, copyMissing) := reach env copyRoots true stop
  let mut errors : List String := []
  for c in stmtMissing.toList ++ copyMissing.toList do
    errors := errors ++ [s!"`{c}` is named but not declared"]
  for c in stmt.toList do
    if (rootOf statementRoots c).isNone then
      errors := errors ++ [s!"the statement's definitions reach `{c}`, outside them and outside `Init` and `Std`"]
  for c in copy.toList do
    if (rootOf copyRoots c).isNone then
      errors := errors ++ [s!"the copy's definitions reach `{c}`, outside them and outside `Init` and `Std`"]
  let mapped := stmt.toList.map (mapName statementRoots copyRoots)
  for c in copy.toList do
    if !mapped.contains c then
      errors := errors ++ [s!"the copy declares `{c}`, which the statement's definitions do not match"]
  for c in stmt.toList do
    if (rootOf statementRoots c).isNone then continue
    let d := mapName statementRoots copyRoots c
    let some a := env.find? c | continue
    let some b := env.find? d
      | errors := errors ++ [s!"the copy has no `{d}` for the statement's `{c}`"]; continue
    let rename (e : Expr) := e.replace fun
      | .const n us => some (.const (mapName statementRoots copyRoots n) us)
      | _ => none
    let (kind, levels, type, value, safety) := shape a
    if (kind, levels, rename type, value.map rename, safety) != shape b then
      errors := errors ++ [s!"`{d}` differs from the statement's `{c}` as a kernel declaration"]
  for (c, _) in env.constants.map₁.toList do
    if moduleOf env c == some copyModule && !copy.contains c then
      errors := errors ++ [s!"the copy's module declares `{c}`, which its definitions do not reach"]
    if declaredUnder env [`Statement] c && !stmt.contains c && (namedBy env true c).contains statementStackOffsets &&
        !statementUsers.any (fun u => c == u || auxiliaryOf u c) then
      errors := errors ++ [s!"`{c}` names the statement's `stackOffsets`, beside `busLayout` and `placementsOf`"]
  for c in statementUsers do
    if !(namedBy env true c).contains statementStackOffsets then
      errors := errors ++ [s!"`{c}` does not name the statement's `stackOffsets`"]
    for head in crookedUses env c do
      errors := errors ++ [s!"`{c}` passes the result of the statement's `stackOffsets` to `{head}`, which is neither \
        core nor a `match`"]
  return errors

/-- The entry of a global or scoped registration. -/
private def entryOf {α : Type} : ScopedEnvExtension.Entry α → α
  | .global e => e
  | .«scoped» _ e => e

/-- The macros, elaborators and parsers that the modules under `StackOffsetsX64` register beyond the tactic macros of
`tacticMacroKinds`, and their imports outside `Init`, Kraken and `StackOffsetsX64`. -/
private def registrations (env : Environment) : List String := Id.run do
  let mut errors : List String := []
  for h : i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    if !(`StackOffsetsX64).isPrefixOf m then continue
    for im in env.header.moduleData[i]!.imports do
      if ![`Init, `Kraken, `StackOffsetsX64].any (·.isPrefixOf im.module) then
        errors := errors ++ [s!"`{m}` imports `{im.module}`"]
    let entries {γ : Type} (keyed : KeyedDeclsAttribute γ) : List KeyedDeclsAttribute.OLeanEntry :=
      (keyed.ext.ext.getModuleEntries env i).toList.map entryOf
    for e in entries Elab.macroAttribute do
      if !tacticMacroKinds.contains e.key then
        errors := errors ++ [s!"`{m}` registers the macro `{e.declName}` for `{e.key}`"]
    for (kind, e) in [("term", entries Elab.Term.termElabAttribute),
        ("command", entries Elab.Command.commandElabAttribute), ("tactic", entries Elab.Tactic.tacticElabAttribute)] do
      for e in e do
        errors := errors ++ [s!"`{m}` registers the {kind} elaborator `{e.declName}` for `{e.key}`"]
    for e in Parser.parserExtension.ext.getModuleEntries env i do
      match entryOf e with
      | .token t =>
        if !patternTokens.contains t then errors := errors ++ [s!"`{m}` registers the token `{t}`"]
      | .kind _ => pure ()
      | .category c _ _ => errors := errors ++ [s!"`{m}` registers the syntax category `{c}`"]
      | .parser c d _ =>
        if c != `tactic || !tacticMacroKinds.contains d then
          errors := errors ++ [s!"`{m}` registers the parser `{d}` in `{c}`"]
  return errors

/-- The `refers` mode's failures (module docstring). -/
private def refers (env : Environment) (theorems : List Name) : List String := Id.run do
  let names := ["stackOffsets", "log2Ceil", "bitLength"]
  let (seen, missing) := reach env theorems false fun _ => false
  let mut errors : List String := missing.toList.map fun c => s!"`{c}` is named but not declared"
  for c in seen.toList do
    if c.components.any (fun part => names.contains part.toString) && (rootOf copyRoots c).isNone then
      errors := errors ++ [s!"the end theorems reach `{c}`, which is not the copy's"]
    if (rootOf copyRoots c).isSome && moduleOf env c != some copyModule then
      errors := errors ++ [s!"the end theorems reach `{c}`, declared outside `{copyModule}`"]
  if !seen.contains copyStackOffsets then
    errors := errors ++ [s!"the end theorems do not reach `{copyStackOffsets}`"]
  let sortedReturned := `StackOffsetsX64.BodySorted.SortedReturned
  match seen.contains sortedReturned, (env.find? sortedReturned).bind (·.value? (allowOpaque := true)) with
  | true, some value =>
    for c in value.getUsedConstants do
      if !(declaredUnder env [`Init, `Std, `Kraken] c || c == copyStackOffsets || sortedReturnedNames.contains c) then
        errors := errors ++ [s!"`{sortedReturned}` names `{c}`, beside the copy's `stackOffsets`"]
    if !value.getUsedConstants.contains copyStackOffsets then
      errors := errors ++ [s!"`{sortedReturned}` does not name the copy's `stackOffsets`"]
    else if !readsResult value then
      errors := errors ++ [s!"`{sortedReturned}` does not read the copy's result by `Prod.fst` and `Prod.snd` alone"]
  | _, _ => errors := errors ++ [s!"the end theorems do not reach the definition `{sortedReturned}`"]
  return errors ++ registrations env

/-- Runs `same` or `refers` and prints their failures; exits 1 on a failure and 2 on a usage error. -/
def main (args : List String) : IO UInt32 := do
  let usage := "usage: lean --run SpecCopyCheck.lean same PATH | refers PATH MODULE THEOREM..."
  let (errors, what) ← match args with
    | ["same", path] =>
      let env ← importAll (System.SearchPath.parse path) #[`Statement.Keccak, `Statement.Verifier.Layout, copyModule]
      pure (same env, "the copy's definitions are the statement's kernel declarations")
    | "refers" :: path :: module :: theorems@(_ :: _) =>
      let env ← importAll (System.SearchPath.parse path) #[module.toName]
      pure (refers env (theorems.map String.toName), "the end theorems refer to the copy's definitions")
    | _ => IO.eprintln usage; return 2
  for e in errors do IO.eprintln s!"error: {e}"
  if errors.isEmpty then IO.println what
  return if errors.isEmpty then 0 else 1
