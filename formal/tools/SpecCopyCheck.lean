import Lean

/-!
# The meaning of `stack_offsets_x64`'s copy of the statement's `stackOffsets`

Run by `spec-copy-check.sh`, which gives each mode its search path, beside the toolchain's own.

* `same PATH`: imports `Statement.Keccak` and `Statement.Verifier.Layout` (the statement's) and
  `StackOffsetsX64.StackOffsetsSpec` (the copy's), each with its private part, and compares the kernel declarations
  of `LeanVM.bitLength`, `LeanVM.log2Ceil` and `LeanVM.Protocol.Verifier.stackOffsets` with those of the copy, with
  each name under one of the three mapped to the copy's. From each side's three, it follows the constants that
  their types and values name, through every declaration outside `Init` and `Std`: the auxiliary declarations of a
  definition (`match_1`, `_proof_1`, ...) are named under it, and any other is a constant the copy does not hold,
  such as a shadow of a core name or a local instance (a local macro changes the term itself). It fails unless both
  sides reach the same declarations, each of the same kind with the same universe parameters, type and value up to
  the mapping, and reach outside them only declarations of `Init` and `Std`, which both sides load from the one
  toolchain. Equal text in two files can elaborate to different terms: this compares the terms. It also fails when
  the copy's module declares anything beyond what the three reach, and when, in the statement's modules it loads, a
  declaration other than `busLayout` and `placementsOf` names the statement's `stackOffsets` or either of those two
  does not name it (`statementUsers`): a local macro after the definition could send the statement's uses to a
  wrapper while the definition itself stays the copy's.
* `refers PATH MODULE THEOREM...`: imports `MODULE` and follows, from the types of the theorems, the constants named
  by every type, the value of every definition and the constructors of every inductive type, not the proofs. It
  fails unless the constants it reaches whose name has a component `stackOffsets`, `log2Ceil` or `bitLength` are
  exactly the copy's three and their auxiliary declarations, declared in the copy's module, with the copy's
  `stackOffsets` among them, and unless `StackOffsetsX64.BodySorted.SortedReturned`, which states the result, is
  reached and names the copy's `stackOffsets` itself: so the end theorems state their result against the copy, not
  against another declaration of the name or a wrapper that an `export` or a macro puts in its place.
-/

open Lean

private def statementRoots : List Name :=
  [`LeanVM.bitLength, `LeanVM.log2Ceil, `LeanVM.Protocol.Verifier.stackOffsets]

private def copyRoots : List Name :=
  [`StackOffsetsX64.StackOffsetsSpec.bitLength, `StackOffsetsX64.StackOffsetsSpec.log2Ceil,
    `StackOffsetsX64.StackOffsetsSpec.stackOffsets]

/-- Whether `c` lies in a module of `Init` or `Std`. -/
private def inCore (env : Environment) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | some i => let m := env.header.moduleNames[i.toNat]!; (`Init).isPrefixOf m || (`Std).isPrefixOf m
  | none => false

/-- The module that declares `c`, if any. -/
private def moduleOf (env : Environment) (c : Name) : Option Name :=
  (env.getModuleIdxFor? c).map (env.header.moduleNames[·.toNat]!)

/-- The constants that the type and the value of `c` name. -/
private def namesDirectly (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some ci => ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
  | none => #[]

/-- The statement's declarations that name its `stackOffsets`, in the modules that `same` loads: `busLayout` and
`placementsOf`, which lay out the bus and the committed columns. Every use of `stackOffsets` in those modules goes
through one of them, so a declaration that names it beside them, a wrapper that a local macro puts in its place, fails;
`LeanVmGuestProver`, which needs the generated data, is not loaded. -/
private def statementUsers : List Name :=
  [`LeanVM.Protocol.Verifier.busLayout, `LeanVM.Protocol.Verifier.placementsOf]

/-- The root among `roots` that `c` is, or that `c` is named under. -/
private def rootOf (roots : List Name) (c : Name) : Option Name :=
  roots.find? (·.isPrefixOf c)

/-- `c` with its root among `source` replaced by the root at the same position in `target`. -/
private def mapName (source target : List Name) (c : Name) : Name :=
  match (source.zip target).find? (·.1.isPrefixOf c) with
  | some (a, b) => c.replacePrefix a b
  | none => c

/-- The constants that a declaration names: its type, its value if it has one, the constructors of an inductive type,
and the type of a theorem without its proof when `proofs` is false. -/
private def namedBy (ci : ConstantInfo) (proofs : Bool) : Array Name :=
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
private partial def reach (env : Environment) (roots : List Name) (proofs : Bool) (stop : Name → Bool) :
    NameSet × NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut missing : NameSet := {}
  let mut todo := roots.toArray
  while h : 0 < todo.size do
    let c := todo.back
    todo := todo.pop
    if seen.contains c || stop c then continue
    match env.find? c with
    | none => missing := missing.insert c
    | some ci =>
      seen := seen.insert c
      todo := todo ++ namedBy ci proofs
  return (seen, missing)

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

private def importAll (path : List System.FilePath) (modules : Array Name) : IO Environment := do
  initSearchPath (← findSysroot) path
  importModules (modules.map fun m => ({ module := m, importAll := true } : Import)) {} (loadExts := false)

private def same (env : Environment) : List String := Id.run do
  let stop (c : Name) := inCore env c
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
    if moduleOf env c == some `StackOffsetsX64.StackOffsetsSpec && !copy.contains c then
      errors := errors ++ [s!"the copy's module declares `{c}`, which its definitions do not reach"]
    let stackOffsets := `LeanVM.Protocol.Verifier.stackOffsets
    if (moduleOf env c).any (`Statement).isPrefixOf && !stmt.contains c &&
        (namesDirectly env c).contains stackOffsets && (rootOf statementUsers c).isNone then
      errors := errors ++ [s!"`{c}` names the statement's `stackOffsets`, beside `busLayout` and `placementsOf`"]
  for c in statementUsers do
    if !(namesDirectly env c).contains `LeanVM.Protocol.Verifier.stackOffsets then
      errors := errors ++ [s!"`{c}` does not name the statement's `stackOffsets`"]
  return errors

private def refers (env : Environment) (theorems : List Name) : List String := Id.run do
  let names := ["stackOffsets", "log2Ceil", "bitLength"]
  let (seen, missing) := reach env theorems false fun _ => false
  let mut errors : List String := missing.toList.map fun c => s!"`{c}` is named but not declared"
  for c in seen.toList do
    if c.components.any (fun part => names.contains part.toString) && (rootOf copyRoots c).isNone then
      errors := errors ++ [s!"the end theorems reach `{c}`, which is not the copy's"]
    if (rootOf copyRoots c).isSome && moduleOf env c != some `StackOffsetsX64.StackOffsetsSpec then
      errors := errors ++ [s!"the end theorems reach `{c}`, declared outside `StackOffsetsX64.StackOffsetsSpec`"]
  if !seen.contains `StackOffsetsX64.StackOffsetsSpec.stackOffsets then
    errors := errors ++ ["the end theorems do not reach `StackOffsetsX64.StackOffsetsSpec.stackOffsets`"]
  if !seen.contains `StackOffsetsX64.BodySorted.SortedReturned then
    errors := errors ++ ["the end theorems do not reach `StackOffsetsX64.BodySorted.SortedReturned`"]
  else if !(namesDirectly env `StackOffsetsX64.BodySorted.SortedReturned).contains
      `StackOffsetsX64.StackOffsetsSpec.stackOffsets then
    errors := errors ++ ["`StackOffsetsX64.BodySorted.SortedReturned` does not name the copy's `stackOffsets`"]
  return errors

def main (args : List String) : IO UInt32 := do
  let usage := "usage: lean --run SpecCopyCheck.lean same PATH | refers PATH MODULE THEOREM..."
  let (errors, what) ← match args with
    | ["same", path] =>
      let env ← importAll (System.SearchPath.parse path)
        #[`Statement.Keccak, `Statement.Verifier.Layout, `StackOffsetsX64.StackOffsetsSpec]
      pure (same env, "the copy's definitions are the statement's kernel declarations")
    | "refers" :: path :: module :: theorems@(_ :: _) =>
      let env ← importAll (System.SearchPath.parse path) #[module.toName]
      pure (refers env (theorems.map String.toName), "the end theorems refer to the copy's definitions")
    | _ => IO.eprintln usage; return 2
  for e in errors do IO.eprintln s!"error: {e}"
  if errors.isEmpty then IO.println what
  return if errors.isEmpty then 0 else 1
