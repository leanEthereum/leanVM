module

public import LeanVM.Ram.Compiler.Basic
public meta import LeanVM.Ram.Compiler.Basic
import LeanVM.Ram.Compiler.Lemmas

/-!
# The compiler's prices

`foldPrice` folds a price (sums nested to the left, literal lengths evaluated, decided guards
applied); `branchEqs` states a price's recurrence at each constructor of the parameter it cases on.
-/

public meta section

namespace LeanVM.Ram.Compiler

open Lean Meta Elab
open LeanVM.Ram.Lang (MachineValue MachineProgram MachineEncoding Term Includes)

/-- `e = e'` by `rfl`, `e` definitionally `e'`. -/
def rflProof (e e' : Expr) : MetaM Expr := do
  mkExpectedTypeHint (← mkEqRefl e') (← mkEq e e')

/-- A literal list's length (`List.cons`, `List.nil`). -/
partial def listLength? (e : Expr) : Option Nat :=
  match e.getAppFnArgs with
  | (``List.nil, #[_]) => some 0
  | (``List.cons, #[_, _, t]) => (· + 1) <$> listLength? t
  | _ => none

/-- The heads the fold looks into: sums, `if`s, the `casesOn`s. A named price (`Price.x n`) has
the lengths of literal lists in its arguments evaluated; everything else (values, a callee's
price) is kept as it is. -/
def guardPrice : Simp.Simproc := fun e ↦ do
  let lengths (e : Expr) : Expr := e.replace fun s ↦
    if s.isAppOfArity ``List.length 2 then (listLength? s.appArg!).map mkNatLit else none
  match e.getAppFn with
  | .const n _ =>
    if n == ``HAdd.hAdd || n == ``ite || n == ``dite || isCasesOnRecursor (← getEnv) n then
      return .continue
    let e' := lengths e
    if n.getPrefix == `LeanVM.Ram.Price && e' != e then
      return .done { expr := e', proof? := ← rflProof e e' }
    if n == ``List.length && e' != e then
      return .done { expr := e', proof? := ← rflProof e e' }
    return .done { expr := e }
  | .lam .. | .bvar _ | .mdata .. => return .continue
  | _ => return .done { expr := e }

/-- The depth of `e` as a tree, a shared subterm visited once. -/
partial def treeDepth (e : Expr) : StateM (Std.HashMap Expr Nat) Nat := do
  if e.approxDepth.toNat < 255 then return e.approxDepth.toNat
  if let some d := (← get)[e]? then return d
  let d ← match e with
    | .app f a => pure <| max (← treeDepth f) (← treeDepth a) + 1
    | .lam _ t b _ | .forallE _ t b _ => pure <| max (← treeDepth t) (← treeDepth b) + 1
    | .letE _ t v b _ => pure <| max (← treeDepth t) (max (← treeDepth v) (← treeDepth b)) + 1
    | .mdata _ b | .proj _ _ b => pure <| (← treeDepth b) + 1
    | _ => pure 0
  modify (·.insert e d)
  return d

/-- **The fold** of a price `e`: no `0 +`, no `+ 0`, sums nested to the left, the lengths of
literal lists evaluated, the `extra` equations (decided guards) applied; the folded price and a
proof `e = e'` (`none`: unchanged). -/
def foldPrice (e : Expr) (extra : Array Expr := #[]) : MetaM Simp.Result := do
  let mut thms ← [``add_zero_eq, ``Nat.zero_add, ``add_left_nest].foldlM
    (fun s n ↦ s.addConst n) ({} : SimpTheorems)
  for h in extra do
    thms ← thms.add (.other `guard) #[] h
  let config : Simp.Config :=
    { iota := false, proj := false, beta := true, zeta := false, dsimp := false,
      maxSteps := 10000000 }
  let ctx ← Simp.mkContext config (simpTheorems := #[thms])
    (congrTheorems := ← getSimpCongrTheorems)
  let anyKeys ← withSimpGlobalConfig do
    DiscrTree.mkPath (← mkFreshExprMVar (mkConst ``Nat))
  let s := ({} : Simprocs).addCore anyKeys `LeanVM.Ram.Compiler.guardPrice false (.inl guardPrice)
  -- simp recurses a few dozen frames per level of the price, which is as deep as a literal table
  -- is long
  let depth := max maxRecDepth.defValue (64 * Id.run ((treeDepth e).run' {}))
  let (r, _) ← withTheReader Core.Context ({ · with maxRecDepth := depth }) (Meta.simp e ctx #[s])
  return r

/-- `e = e'` from a fold's result. -/
def foldProof (e : Expr) (r : Simp.Result) : MetaM Expr := do
  match r.proof? with
  | some p => return p
  | none => mkEqRefl e

/-- The guards `if c then a else b` of a price, their conditions closed. -/
partial def guards (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let acc := if e.isAppOfArity ``ite 5 && !(e.getArg! 1).hasLooseBVars &&
      !acc.any (·.getArg! 1 == e.getArg! 1) then acc.push e
    else acc
  match e with
  | .app f a => guards a (guards f acc)
  | .lam _ t b _ | .forallE _ t b _ => guards b (guards t acc)
  | .letE _ t v b _ => guards b (guards v (guards t acc))
  | .mdata _ b | .proj _ _ b => guards b acc
  | _ => acc

/-- **One equation per branch**: when the price `rhs` of `lhs` (under the price's `binders`, proved
by `pf`) cases (anywhere) on an encoded parameter `x` of `encXs`, the equation at each constructor
of `x`'s type, the `casesOn` reduced, the guards `if m y < m x then f.price y else 0` decided and
the price folded: `name.price_nil`, `name.price_cons`, `name.price_zero`, `name.price_succ`, … -/
def branchEqs (name : Name) (binders encXs : Array Expr) (lhs rhs pf : Expr) : MetaM Unit := do
  let env ← getEnv
  let found := rhs.find? fun s ↦ Id.run do
    let .const c _ := s.getAppFn | return false
    unless isCasesOnRecursor env c do return false
    let some (.inductInfo ind) := env.find? c.getPrefix | return false
    let major := s.getAppArgs[ind.numParams + 1 + ind.numIndices]?
    return (major.map fun a ↦ a.isFVar && encXs.contains a).getD false
  let some s := found | return
  let .const c _ := s.getAppFn | return
  let some (.inductInfo ind) := env.find? c.getPrefix | return
  let x := s.getAppArgs[ind.numParams + 1 + ind.numIndices]!
  let some xPos := binders.idxOf? x | return
  -- no later binder depends on `x`
  if ← (binders.extract (xPos + 1) binders.size).anyM fun b ↦ do
      return (← inferType b).containsFVar x.fvarId! then return
  let xTy ← whnf (← inferType x)
  let params := xTy.getAppArgs.extract 0 ind.numParams
  let m0 := ind.numParams + 1 + ind.numIndices + 1
  let ctorLvls := if ind.levelParams.isEmpty then [] else xTy.getAppFn.constLevels!
  for ctor in ind.ctors, ci in [0:ind.ctors.length] do
    let cty ← instantiateForall (← inferType (mkConst ctor ctorLvls)) params
    -- the fields named as the alternative names them
    let minor := s.getAppArgs[m0 + ci]?
    forallTelescopeReducing cty fun fields _ ↦ do
      let names ← match minor with
        | some (.lam ..) => lambdaTelescope minor.get! fun ys _ ↦ ys.mapM (·.fvarId!.getUserName)
        | _ => pure #[]
      let mut lctx ← getLCtx
      for f in fields, j in [0:fields.size] do
        if let some n := names[j]? then
          unless n.isInternal || n.hasMacroScopes do lctx := lctx.setUserName f.fvarId! n
      withLCtx lctx (← getLocalInstances) do
      let v ← if ind.name == ``Nat then
          if fields.isEmpty then pure (mkNatLit 0) else mkAdd fields[0]! (mkNatLit 1)
        else pure (mkAppN (mkConst ctor ctorLvls) (params ++ fields))
      let lhs' := lhs.replaceFVar x v
      -- the `casesOn`s on `x` reduced to their branch at this constructor (definitionally)
      let rhs' := rhs.replace fun s ↦
        if s.isAppOf c && (s.getAppArgs[m0 - 1]? == some x) &&
            s.getAppNumArgs ≥ m0 + ind.numCtors then
          let args := s.getAppArgs
          some (mkAppN (args[m0 + ci]!.beta fields) (args.extract (m0 + ind.numCtors) args.size))
        else none
      let rhs' ← cleanTuples (rhs'.replaceFVar x v)
      -- the guards, decided
      let mut extra := #[]
      for g in guards rhs' do
        let a := g.getAppArgs
        try
          let h ← proveByTactic a[1]!
          -- at every branch, under binders too
          extra := extra.push (← withLocalDeclD `t a[0]! fun t ↦ withLocalDeclD `e a[0]! fun e ↦ do
            mkLambdaFVars #[t, e]
              (mkAppN (mkConst ``if_pos [← getLevel a[0]!]) #[a[1]!, a[2]!, h, a[0]!, t, e]))
        catch _ => pure ()
      let pf' := pf.replaceFVar x v
      let r ← foldPrice rhs' extra
      let eq ← mkEq lhs' r.expr
      let proof ← mkEqTrans (← mkExpectedTypeHint pf' (← mkEq lhs' rhs'))
        (← foldProof rhs' r)
      let bs := (binders.extract 0 xPos) ++ fields ++ (binders.extract (xPos + 1) binders.size)
      let ty ← instantiateMVars (← mkForallFVars bs eq)
      let val ← instantiateMVars (← mkLambdaFVars bs proof)
      let cname := ctor.lastComponentAsString
      addDecl <| .thmDecl
        { name := name.str s!"price_{cname}", levelParams := [], type := ty, value := val }

end LeanVM.Ram.Compiler
