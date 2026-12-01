module

public import LeanVM.Ram.Compiler.Translate
public meta import LeanVM.Ram.Compiler.Translate
public meta import Lean.Elab.Command

/-!
# The compiler to the RAM's judgments

`ram_compile` compiles Lean definitions to the RAM's judgments (`Ram/Runs.lean`) by its rules
(`LeanVM.Ram.Rule`, from the core rules of `Ram/Rules/Core*.lean`). `translate` takes a Lean
expression `e` (its free variables bound in the machine's environment) and returns code `t`, a
price `c` (a Lean expression of `ℕ` in the same variables, a sum of named `Price`s) and a proof of
`Runs P env t (encodeValue e) c`. Per compiled function `f` it emits:

* `f.costBody` (the code), `f.costIdx` (its index in the program), `f.costDeps` (the bodies its
  spec needs, by index);
* `f.price`, a Lean function of `f`'s arguments: the price folded (`foldPrice`), a function
  argument `g` followed by its price `pg`. A recursive `f`'s is `WellFounded.fix` on its measure,
  each recursive price guarded by the decrease (`if h : m y < m x then pr y h else 0`);
* `f.price_eq`, its recurrence (`WellFounded.fix_eq`), and `f.price_<ctor>`, the recurrence at
  each constructor of the first parameter it cases on, the guards decided;
* `f.costSpec`: `RunsBody P f.costIdx [args] (encodeValue (f args)) (f.price args)` in every
  program holding `f.costDeps`, a function argument's runs at its price a hypothesis.

A function of one dictionary `d : Dict` is translated threading it (`translateS`): each part from
the dictionary the previous one left, a part that does not touch it a run that leaves it alone.
Its reads and writes, `if`s and matches on numbers are rules (`rulesS`); a `let` and a match bind
in order, each branch ending with its own dictionary, the match's the match of theirs; a match of
a `Dict × β` rebinds the dictionary to its first field; a call of a function of a dictionary
(itself included, by induction on its measure) is its spec; a read, a write, a call or a match
inside an expression that does not thread the dictionary is bound by a `let` before it.

A function generic over a class of maps compiles at an instance on `Dict`: a method of the
instance (a projection of its constructor) is its field, unfolded; a match on the value a method
returns reduces statically when the value is a constructor (`iotaCtor?`); dictionaries are the
same up to instances (`sameDict`). The instance's methods must be reducible, and a run over a
list structural recursion (a `foldl` would capture the dictionary in a closure). Its spec:

  `RunsBodyS P f.costIdx d [args, dictToken at d's place] (encodeValue (f args)) d' (f.price args)`

`d'` the result (a `Dict`), its first component (a `Dict × α`) or `d` (any other result). A
dictionary is stale once a run threaded it on: no rule applies to it, so a read, a write, a call
or a match of a stale dictionary, or a result holding one, does not compile. A dictionary is never
captured by a closure.

A function argument that reads the dictionary, `fun x ↦ h d x` (EthLib's Keccak-256 over the
store's first forward answers, `keccak256ToLanesWith (forward256 d)`), is specialized instead: a
non-recursive callee is unfolded with the function applied in place; a recursive callee `f` gets
a definition `f.ramSpecD<k>` of the dictionary and its other arguments, `f` at that function
argument, and the unfolding equation `f.ramSpecD<k>.ram_unfold`, which is `f`'s with the recursive
calls at the same argument its own. It compiles as a function of the dictionary threading it; the
call is stated at the original (definitionally equal). A dictionary argument computed in place (a
branch, a `let`, a call) is bound before the call.

Bit vectors are their numbers: `++` a shift and an or, `extractLsb'` a shift and a mask, `^^^`
the numbers' (`Rule.bvAppend`, `Rule.bvExtractLsb'`, `Rule.bvXor`); a Keccak state is the array
of its lanes, its constructor and fields entries of it (`Rewrite.stateMk`, `Rewrite.stateA0`…);
`Nat.log2` halves the width, logarithmically many steps (`Rewrite.natLog2`).

Around it: `ram_measure` (a recursion's measure), `ram_rewrite` (a definition compiled through an
equal form), `ram_enc` (a type encoded by its constructors), `ram_literal` (a constant compiled as
a literal), `ram_given` (a function compiled by hand). Nothing here is trusted: the kernel checks
every proof the compiler builds.
-/

public meta section

namespace LeanVM.Ram.Compiler

open Lean Meta Elab
open LeanVM.Ram.Lang (MachineValue MachineProgram MachineEncoding Term Includes)

/-- `ram_compile name [at i] [measure m] := term`: compile `term` (a function: a constant applied
to its fixed arguments, such as types and instances) to the body of function `i` (the next free
index by default), and add:
* `name.costBody` (the code), `name.costIdx` (its index `i`), `name.costDeps` (the bodies its spec
  needs, by index), all three exposed to importing modules;
* `name.price`: the price, a Lean function of the arguments (a function argument followed by its
  price); a recursive term's by `WellFounded.fix` on its measure;
* `name.price_eq`: its recurrence, the recursive prices guarded by the decrease;
* `name.price_nil`, `name.price_cons`, `name.price_zero`, `name.price_succ`, … (one per
  constructor), when the price cases on an encoded parameter: the recurrence at that constructor,
  the case reduced, the guards decided;
* `name.costSpec`: the run on every argument at `name.price`, in every program holding
  `name.costDeps`, each function argument's runs at its price assumed.

A recursive term needs a measure of its encoded parameters that its recursive calls decrease; its
function parameters stay fixed. -/
syntax (name := ramCompile) "ram_compile " ident (" at " num)? (&" measure " term)? " := " term :
  command

@[command_elab ramCompile] def elabRamCompile : Command.CommandElab := fun stx ↦
  Command.liftTermElabM do
    let name := (Lean.TSyntax.getId ⟨stx[1]⟩ : Name)
    let name := (← getCurrNamespace) ++ name
    let term ← Term.elabTerm stx[5] none
    Term.synthesizeSyntheticMVarsNoPostponing
    let term ← instantiateMVars term
    let idx ← if stx[2].isNone then nextIndex else pure (TSyntax.getNat ⟨stx[2][1]⟩)
    let measure? ← if stx[3].isNone then pure none else do
      let ty ← inferType term
      -- the measure takes the encoded parameters
      let mty ← forallTelescopeReducing ty fun xs _ ↦ do
        let t ← mkForallFVars xs (mkConst ``Nat)
        -- every binder explicit: the measure names all its parameters
        let rec explicit : Expr → Expr
          | .forallE n d b _ => .forallE n d (explicit b) .default
          | e => e
        pure (explicit t)
      let m ← Term.elabTerm stx[3][1] (some mty)
      Term.synthesizeSyntheticMVarsNoPostponing
      pure (some (← instantiateMVars m))
    -- a failed compilation leaves nothing behind; the unifier walks a literal table (the guest's
    -- functions' counts) one frame per entry
    let st ← saveState
    try
      discard <| (withTheReader Core.Context
        (fun c ↦ { c with maxRecDepth := max c.maxRecDepth 100000 })
        (compileFn name term idx measure?) : MetaM CompiledFn)
    catch ex =>
      st.restore
      throw ex

/-- `ram_auto f…`: compile each `f` (a constant applied to its fixed arguments, its universes at
`0`) as a call would compile it on demand, to its next chain `LeanVM.Ram.Auto.f.c<k>`. Two chains
of programs that import one module both find the functions compiled there, so they never compile
them twice under one name. -/
syntax (name := ramAuto) "ram_auto " (colGt term:max)+ : command

@[command_elab ramAuto] def elabRamAuto : Command.CommandElab := fun stx ↦
  Command.liftTermElabM do
    for t in stx[1].getArgs do
      let term ← Term.elabTerm t none
      Term.synthesizeSyntheticMVarsNoPostponing
      let term ← instantiateMVars term
      let term := term.replace fun s ↦ match s with
        | .const n ls => some (.const n (ls.map fun l ↦ l.replace fun l' ↦
            if l'.isMVar then some Level.zero else none))
        | _ => none
      let .const f _ := term.getAppFn | throwError "ram_auto: {term} is not a constant applied"
      if term.hasMVar || term.hasFVar then throwError "ram_auto: {term} is not closed"
      let args := term.getAppArgs
      for cf in ((compiledExt.getState (← getEnv)).find? f).getD #[] do
        if cf.static.size == args.size && cf.lam?.isNone then
          if ← (args.zip cf.static).allM fun (a, b) ↦ isDefEq a b then
            throwError "ram_auto: {term} is compiled already"
      let st ← saveState
      try
        discard <| (withTheReader Core.Context
          (fun c ↦ { c with maxRecDepth := max c.maxRecDepth 100000 })
          (do compileChain f term (← isRecursive f) #[]) : MetaM CompiledFn)
      catch ex =>
        st.restore
        throw ex

/-- `ram_measure f := m`: the measure (of all `f`'s parameters) that `f`'s recursive calls
decrease, used when `f` is compiled on demand. -/
syntax (name := ramMeasure) "ram_measure " ident " := " term : command

@[command_elab ramMeasure] def elabRamMeasure : Command.CommandElab := fun stx ↦
  Command.liftTermElabM do
    let f ← realizeGlobalConstNoOverloadWithInfo (⟨stx[1]⟩ : Ident)
    let info ← getConstInfo f
    let mty ← forallTelescopeReducing info.type fun xs _ ↦ do
      let t ← mkForallFVars xs (mkConst ``Nat)
      let rec explicit : Expr → Expr
        | .forallE n d b _ => .forallE n d (explicit b) .default
        | e => e
      pure (explicit t)
    let mty := mty.instantiateLevelParams info.levelParams
      (info.levelParams.map fun _ ↦ Level.zero)
    let m ← Term.elabTerm stx[3] (some mty)
    Term.synthesizeSyntheticMVarsNoPostponing
    let m ← instantiateMVars m
    modifyEnv (measureExt.addEntry · (f, m))

/-- `ram_rewrite thm`: compile the left side of the equation `thm` through its right side. -/
elab "ram_rewrite " id:ident : command => Command.liftTermElabM do
  let thm ← realizeGlobalConstNoOverloadWithInfo id
  let ty := (← getConstInfo thm).type
  let key ← forallTelescopeReducing ty fun _ b ↦ do
    let some (_, l, _) := b.eq? | throwError "{thm} is not an equation"
    let some k := l.getAppFn.constName? | throwError "{thm}: the left side has no head constant"
    pure k
  modifyEnv (rewriteExt.addEntry · (key, thm))

/-- `ram_literal x…`: each closed constant `c` (or `h : encodeValue c = v`, `v` a closed term
naming `c`) compiled as the literal `encodeValue c` (or `v`), where the compiler would build it
entry by entry (a table). The program's size evaluation reads it: an encoding the kernel evaluates
structurally (a list's; an array's through its list, `v`). -/
elab "ram_literal " ids:ident+ : command => Command.liftTermElabM do
  for id in ids do
    let x ← realizeGlobalConstNoOverloadWithInfo id
    let ty := (← getConstInfo x).type
    if let some (_, l, r) := ty.eq? then
      let bad : MessageData := m!"{x} is not `encodeValue c = v`, `v` naming `c`"
      unless l.isAppOfArity ``MachineEncoding.encodeValue 3 do throwError bad
      let some c := l.appArg!.constName? | throwError bad
      unless r.containsConst (· == c) && !r.hasFVar do throwError bad
      modifyEnv (literalExt.addEntry · (c, x))
    else modifyEnv (literalExt.addEntry · (x, .anonymous))

/-- `ram_enc T`: the encoding of the inductive type `T` by its constructors, constructor `j` of
data fields `x…` (proofs dropped) `.constructor j [encodeValue x…]`, an instance for every
encoding of `T`'s type parameters. -/
elab "ram_enc " id:ident : command => Command.liftTermElabM do
  let T ← realizeGlobalConstNoOverloadWithInfo id
  let ind ← getConstInfoInduct T
  let lvls := ind.levelParams.map fun _ ↦ Level.zero
  forallTelescopeReducing (ind.type.instantiateLevelParams ind.levelParams lvls) fun params _ ↦ do
  let typeParams ← params.filterM fun p ↦ do return (← whnf (← inferType p)).isSort
  withEncInsts typeParams #[] fun insts ↦ do
    let Tapp := mkAppN (mkConst T lvls) params
    let encOf ← withLocalDeclD `x Tapp fun x ↦ do
      let motive ← mkLambdaFVars #[x] (mkConst ``MachineValue)
      let minors ← ind.ctors.toArray.mapIdxM fun j c ↦ do
        let cty ← instantiateForall (← inferType (mkConst c lvls)) params
        forallTelescopeReducing cty fun fields _ ↦ do
          let dataFs ← fields.filterM fun f ↦ do return !(← isProp (← inferType f))
          mkLambdaFVars fields
            (mkApp2 (mkConst ``MachineValue.constructor) (mkNatLit j) (← encList dataFs))
      mkLambdaFVars #[x] (mkAppN (mkConst (mkCasesOnName T) (Level.one :: lvls))
        (params ++ #[motive, x] ++ minors))
    let bs := params ++ insts.map (·.2)
    let ty ← mkForallFVars bs (← mkAppM ``MachineEncoding #[Tapp])
    let val ← mkLambdaFVars bs (← mkAppOptM ``MachineEncoding.mk #[Tapp, encOf])
    let name := `LeanVM.Ram.EncOf ++ T
    -- exposed: a module importing this one unfolds the encoding (`encodesAsCtor`)
    addExposedDef name (← instantiateMVars ty) (← instantiateMVars val) (.regular 0)
    setReducibilityStatus name .instanceReducible
    addInstance name .global 1000

/-- `ram_given name := h`: a function compiled by hand. `h` runs a body `b` as function `j` of
every program holding it, at a price `c` of the arguments:
`h : ∀ (P : MachineProgram) (j : ℕ), Includes P [(j, b)] →`
`∀ x…, RunsBody P j [encodeValue x…] (encodeValue (f x…)) c`.
It adds `name.costBody` (`b`), `name.costIdx` (the next free index), `name.costDeps`,
`name.price` (`fun x… ↦ c`), `name.price_eq` and `name.costSpec` (`h` there), and registers `f`
(a constant, applied to closed arguments then to the `x…`) as compiled there. -/
elab "ram_given " id:ident " := " h:ident : command => Command.liftTermElabM do
  let name := (← getCurrNamespace) ++ id.getId
  let thm ← realizeGlobalConstNoOverloadWithInfo h
  let thmTy := (← getConstInfo thm).type
  let bad : MessageData :=
    m!"{thm} is not `∀ P j, Includes P [(j, b)] → ∀ x…, RunsBody …`"
  forallBoundedTelescope thmTy (some 3) fun pre ty ↦ do
  let #[P, j, hP] := pre | throwError bad
  let some (_, [pair]) := (← inferType hP).appArg!.listLit? | throwError bad
  let b := pair.appArg!
  forallTelescope ty fun xs run ↦ do
  unless run.isAppOfArity ``RunsBody 5 do throwError bad
  let #[_, _, vs, v, c] := run.getAppArgs | throwError bad
  let some fx := encArg? v | throwError bad
  let args := fx.getAppArgs
  let static := args.extract 0 (args.size - xs.size)
  unless fx.getAppFn.isConst && args.extract static.size args.size == xs &&
      !static.any (·.hasFVar) && (← isDefEq vs (← encList xs)) &&
      !(b.hasFVar || c.containsFVar P.fvarId! || c.containsFVar j.fvarId!) do
    throwError bad
  -- every parameter encoded (`vs`), a function among them as its encoding (data)
  let kinds ← xs.mapIdxM fun i x ↦ do
    let later := xs.extract (i + 1) xs.size
    if ← later.anyM fun y ↦ do return (← inferType y).containsFVar x.fvarId! then
      return ParamKind.fixed
    return ParamKind.enc
  let idx ← nextIndex
  let bodyName := name.str "costBody"
  addExposedDef bodyName (mkConst ``LeanVM.Ram.Lang.Term) b
  addExposedDef (name.str "costIdx") (mkConst ``Nat) (mkNatLit idx)
  let idxE := mkConst (name.str "costIdx")
  let deps := #[(idx, bodyName)]
  let depsTy ← mkAppM ``List #[← mkAppM ``Prod #[mkConst ``Nat, mkConst ``LeanVM.Ram.Lang.Term]]
  addExposedDef (name.str "costDeps") depsTy (← depsExpr deps)
  let priceName := name.str "price"
  addPriceDef priceName (← mkForallFVars xs (mkConst ``Nat)) (← mkLambdaFVars xs c)
  let priceX := mkAppN (mkConst priceName) xs
  let eqTy ← mkForallFVars xs (← mkEq priceX c)
  let eqVal ← mkLambdaFVars xs (← mkEqRefl priceX)
  addDecl <| .thmDecl
    { name := name.str "price_eq", levelParams := [], type := eqTy, value := eqVal }
  let depsC := mkConst (name.str "costDeps")
  withLocalDeclD `hP (mkAppN (mkConst ``Includes) #[P, depsC]) fun hP' ↦ do
    let specTy ← mkForallFVars (#[P, hP'] ++ xs)
      (mkAppN (mkConst ``RunsBody) #[P, idxE, vs, v, priceX])
    let specVal ← mkLambdaFVars (#[P, hP'] ++ xs) (mkAppN (mkConst thm) (#[P, idxE, hP'] ++ xs))
    let specVal ← mkExpectedTypeHint specVal specTy
    addDecl <| .thmDecl
      { name := name.str "costSpec", levelParams := [], type := specTy, value := specVal }
  modifyEnv (compiledExt.addEntry · {
    head := fx.getAppFn.constName!, static, params := kinds, index := idx, body := bodyName,
    price := priceName, priceArgs := (Array.range xs.size).map .param,
    spec := name.str "costSpec", deps })

end LeanVM.Ram.Compiler
