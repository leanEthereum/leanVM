module

public meta import Lean

/-!
# Copies of the statement's definitions, compiled with the fast forms

A `@[csimp]` lemma acts where code is compiled. The statement (`Spec/`, `Security/`) is compiled
with its own definitions and its compiled functions call one another, so the fast forms
(`Field.lean`, `Keccak.lean`) change nothing in them. This module recompiles them: for a definition
`f`, `f.fast` has `f`'s value with every product `x * y` and power `x ^ n` in `E` replaced by
`mulE x y` and `powE x n` (`Proofs/common/Common/Fast/Arith.lean`, which compute on machine words)
and `f`'s compiler attributes, and `f.fast_eq : @f = @f.fast`, proved by `rfl` (`mulE x y` is
`x * y` by definition), is `@[csimp]`. Copied callee-first, each copy is compiled with the lemmas in
scope, the fast forms' and those of the copies of what it calls, so its code calls them. The code is
the compiler's, from the copies' values: nothing is trusted beyond the compiler.

A structurally recursive definition is compiled from its body (`f._unsafe_rec`), not its value (a
recursor): its copy is that body, the recursive call renamed, elaborated again as a recursive
definition, and the kernel checks `f.fast_eq` by `rfl` as for the others. A well-founded or mutual
recursion is not copied, nor are its callers.

`fast_copy_modules p₁ p₂ …` copies, callee-first, every compiled definition of the modules whose
name starts with one of the prefixes that multiplies in `E`, names a constant with a `@[csimp]`
lemma, or calls a definition that needs a copy; `holding f …` leaves `f` and its callers for a later
command, after a copy of `f` written by hand. `fast_copy_modules_complete` fails if a definition is
left waiting. `tools/fast-check.sh` checks that the compiled runs reach none of the statement's slow
definitions.

The copier walks the environment's constants at every command, so this file imports only Lean, names
`E`, `mulE` and `powE` by their names, and is compiled to a native library that the build loads
(`FastElaborators`).
-/

public meta section

namespace LeanVM.Prover.Fast

open Lean Meta Elab Command

/-- `E`, the type whose products are replaced. -/
def eType : Expr := mkConst `LeanVM.Parameters.E

/-- Whether a type is `E`, up to reducible unfolding. -/
def isE (t : Expr) : MetaM Bool := withReducible (isDefEq t eType)

/-- The value with every product and power in `E` replaced by `mulE` and `powE`, where they are
defined (`Arith.lean`, which the fields' own copies come before). -/
def rewriteArith (e : Expr) : MetaM Expr := do
  unless (← getEnv).contains `LeanVM.Prover.Fast.mulE do return e
  Meta.transform e (post := fun t ↦ do
    match t.getAppFnArgs with
    | (``HMul.hMul, #[α, β, γ, _, a, b]) =>
      if (← isE α) && (← isE β) && (← isE γ) then
        return .done (mkApp2 (mkConst `LeanVM.Prover.Fast.mulE) a b)
      return .continue
    | (``HPow.hPow, #[α, β, γ, _, a, n]) =>
      if (← isE α) && (← withReducible (isDefEq β (mkConst ``Nat))) && (← isE γ) then
        return .done (mkApp2 (mkConst `LeanVM.Prover.Fast.powE) a n)
      return .continue
    | _ => return .continue)

/-- Whether a value is a recursor's application (a recursive definition), which the compiler
does not compile. -/
def isRecursiveValue (v : Expr) : Bool :=
  v.getUsedConstants.any fun c ↦
    c == ``WellFounded.fix || c.getString! == "brecOn" || c.getString! == "binductionOn"

/-- The copy's name. -/
def fastName (c : Name) : Name := c.str "fast"

/-- A recursive definition's body as the compiler reads it, its recursive calls calls of
`c._unsafe_rec`: its value is a recursor's application, which the compiler does not compile. -/
def recBody? (c : Name) : MetaM (Option Expr) := do
  match (← getEnv).find? (Compiler.mkUnsafeRecName c) with
  | some (.defnInfo body) => return some body.value
  | _ => return none

/-- Give `c`'s compiler attributes (`@[macro_inline]`, `@[inline]`, `@[specialize]`) to its copy
`n`: a `Word` built by a `@[macro_inline]` definition is a closure over values computed once. -/
def copyAttrs (c n : Name) : MetaM Unit := do
  let env ← getEnv
  if let some kind := Compiler.getInlineAttribute? env c then
    match Compiler.setInlineAttribute env n kind with
    | .ok env => setEnv env
    | .error e => throwError e
  if let some args := Compiler.getSpecializationArgs? env c then
    match Compiler.specializeAttr.setParam (← getEnv) n args with
    | .ok env => setEnv env
    | .error e => throwError e

/-- Copy `c` as `c.fast`, its value rewritten, with the `@[csimp]` lemma `c.fast_eq` by `rfl`;
`false` if it is not copied (not a definition, or one the compiler has no code for). A recursive
definition's copy is its body as the compiler reads it (`c._unsafe_rec`), the recursive call
renamed, elaborated again as a recursive definition: the kernel checks it against `c`. -/
def copyDecl (c : Name) : TermElabM Bool := do
  let .defnInfo info ← getConstInfo c | return false
  let n := fastName c
  if isRecursiveValue info.value then
    -- Structural recursion alone: its termination is found again without a proof.
    if info.value.getUsedConstants.contains ``WellFounded.fix then return false
    let self := Compiler.mkUnsafeRecName c
    let some body ← recBody? c | return false
    -- Not a mutual recursion: its body calls the others' bodies.
    if body.getUsedConstants.any fun d ↦ d != self && (Compiler.isUnsafeRecName? d).isSome then
      return false
    let v := (← rewriteArith body).replace fun e ↦
      if e.isConstOf self then some (mkConst n e.constLevels!) else none
    addPreDefinitions ({}, #[]) #[
      { ref := .missing, kind := .def, levelParams := info.levelParams, modifiers := {},
        declName := n, binders := .missing, type := info.type, value := v, termination := .none }]
  else
    addDecl (forceExpose := true) <| .defnDecl
      { name := n, levelParams := info.levelParams, type := info.type,
        value := ← rewriteArith info.value, hints := info.hints, safety := .safe }
    copyAttrs c n
    compileDecls #[n]
  let lvls := info.levelParams.map Level.param
  let eqName := c.str "fast_eq"
  addDecl <| .thmDecl
    { name := eqName, levelParams := info.levelParams,
      type := ← mkEq (mkConst c lvls) (mkConst n lvls),
      value := ← mkEqRefl (mkConst c lvls) }
  Compiler.CSimp.add eqName .global
  return true

/-- Whether a constant has a `@[csimp]` lemma here: it compiles as another. -/
def compilesAsAnother (env : Environment) (c : Name) : Bool :=
  (Compiler.CSimp.ext.getState env).map.contains c

/-- Whether a constant is a definition the copy may replace: not internal, not a matcher or a
type's auxiliary recursor, not noncomputable, not already replaced by a `@[csimp]` lemma (it keeps
that). -/
def copyable (env : Environment) (c : Name) : Bool :=
  !c.isInternal && !isMatcherCore env c && !isAuxRecursor env c && !isNoConfusion env c &&
    !isNoncomputable env c && !compilesAsAnother env c &&
    match env.find? c with
    | some (.defnInfo _) => true
    | _ => false

/-- The constants a definition's code refers to and whether it multiplies in `E`. -/
def codeOf (c : Name) : MetaM (Option (Array Name × Bool)) := do
  let .defnInfo i ← getConstInfo c | return none
  let body ← if isRecursiveValue i.value then pure ((← recBody? c).getD i.value) else pure i.value
  return some (body.getUsedConstants, (← rewriteArith body) != body)

/-- The candidate definitions of the modules whose name starts with one of the prefixes,
callee-first. -/
def modulesDecls (ps : Array Name) : MetaM (Array Name) := do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut cands : NameSet := {}
  for (c, _) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? c then
      let m := mods[idx.toNat]!
      -- The generated data (`Spec/Data/`) stays as it is compiled.
      if ps.any (·.isPrefixOf m) && !(`Spec.Data).isPrefixOf m && copyable env c then
        cands := cands.insert c
  -- Callee-first: a depth-first walk over the references among the candidates.
  let mut order : Array Name := #[]
  let mut seen : NameSet := {}
  for c in cands.toList.toArray.qsort Name.lt do
    let mut stack : List (Name × Bool) := [(c, false)]
    while !stack.isEmpty do
      match stack with
      | [] => pure ()
      | (x, done) :: rest =>
        stack := rest
        if done then order := order.push x
        else if !seen.contains x then
          seen := seen.insert x
          stack := (x, true) :: stack
          if let some (refs, _) ← codeOf x then
            for d in refs do
              if cands.contains d && !seen.contains d then stack := (d, false) :: stack
  return order

/-- Whether a definition's values are types or propositions: it compiles to nothing. -/
def isTypeFormer (c : Name) : MetaM Bool := do
  forallTelescope (← getConstInfo c).type fun _ b ↦ return b.isSort

/-- Copy, callee-first, the definitions of the modules whose name starts with one of the prefixes
that multiply in `E`, name a constant that compiles as another here (a `@[csimp]` lemma: a copy's,
or a fast form's), or call a definition that needs a copy. A definition in `hold`, and so its
callers, wait for a copy written by hand; `complete` fails if one is left waiting. -/
def copyModules (ps hold : Array Name) (complete : Bool) : TermElabM Unit := do
  let order ← modulesDecls ps
  let cands : NameSet := order.foldl (·.insert ·) {}
  -- `needs`: needs a copy; `done`: has one.
  let mut needs : NameSet := {}
  let mut done : NameSet := {}
  let mut waiting : Array Name := #[]
  for c in order do
    let some (refs, mul) ← codeOf c | continue
    let deps := refs.filter fun d ↦ cands.contains d && d != c
    let held := hold.contains c
    unless held || mul || deps.any needs.contains || refs.any (compilesAsAnother (← getEnv)) do
      continue
    if ← isTypeFormer c then continue
    needs := needs.insert c
    if held || deps.any (fun d ↦ needs.contains d && !done.contains d) then
      waiting := waiting.push c; continue
    if ← (try copyDecl c catch e => throwError "copying {c}: {e.toMessageData}") then
      done := done.insert c
  if complete then
    unless waiting.isEmpty do
      throwError "definitions waiting for a copy written by hand: {waiting}"

/-- Copy the definitions of the modules whose name starts with one of the prefixes that need a
copy and have none; those after `holding`, and their callers, wait for a copy written by hand. -/
syntax "fast_copy_modules " ident+ (" holding " ident+)? : command

/-- `fast_copy_modules`, failing if a definition is left waiting. -/
syntax "fast_copy_modules_complete " ident+ : command

elab_rules : command
  | `(fast_copy_modules $ps* $[holding $hs*]?) => liftTermElabM do
    copyModules (ps.map (·.getId)) ((hs.getD #[]).map (·.getId)) false
  | `(fast_copy_modules_complete $ps*) => liftTermElabM do
    copyModules (ps.map (·.getId)) #[] true

end LeanVM.Prover.Fast

end
