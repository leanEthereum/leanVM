module

public import LeanVM.Ram.Rules.Data
public import LeanVM.Ram.Rules.Nat
public import LeanVM.Ram.Rules.Words
public import LeanVM.Ram.Rules.Arrays
public import LeanVM.Ram.Rules.CoreDict
public meta import Lean.Elab.Command
public meta import Lean.Meta.Basic
public meta import Lean.Meta.Match.MatcherApp.Basic
public meta import Lean.Meta.Constructions.SparseCasesOn
public meta import Lean.Meta.Tactic.Simp.Main
public meta import LeanVM.Ram.Rules.Data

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
inside an expression that does not thread the dictionary is bound by a `let` before it. Its spec:

  `RunsBodyS P f.costIdx d [args, dictToken at d's place] (encodeValue (f args)) d' (f.price args)`

`d'` the result (a `Dict`), its first component (a `Dict × α`) or `d` (any other result). A
dictionary is stale once a run threaded it on: no rule applies to it, so a read, a write, a call
or a match of a stale dictionary, or a result holding one, does not compile. A dictionary is never
captured by a closure.

Around it: `ram_measure` (a recursion's measure), `ram_rewrite` (a definition compiled through an
equal form), `ram_enc` (a type encoded by its constructors), `ram_given` (a function compiled by
hand). Nothing here is trusted: the kernel checks every proof the compiler builds.
-/

namespace LeanVM.Ram.Compiler

open LeanVM.Cost (MachineValue MachineProgram Term encodeValue)

@[expose] public section

/-- Both cases of a number leaving the same dictionary. -/
theorem natCasesOn_self (n : ℕ) (d : Dict) :
    Nat.casesOn (motive := fun _ ↦ Dict) n d (fun _ ↦ d) = d := by
  cases n <;> rfl

/-- Both branches of a dependent `if` leaving the same dictionary. -/
theorem dite_self (p : Prop) [Decidable p] (d : Dict) : (if _ : p then d else d) = d := by
  split <;> rfl

/-- Sums nested to the left. -/
theorem add_left_nest (a b c : ℕ) : a + (b + c) = a + b + c := (Nat.add_assoc a b c).symm

variable {P : MachineProgram} {env : List MachineValue}

/-- `case` on a constructor without fields, threading the dictionary. -/
theorem case0S {d₀ d₁ d₂ : Dict} {t a : Term} {alts : List Term} {ars : List ℕ} {k : ℕ}
    {v : MachineValue} {c e : ℕ} (h : RunsS P env d₀ t (.constructor k []) d₁ c)
    (ha : alts[k]? = some a) (har : ars[k]? = some 0) (hb : RunsS P env d₁ a v d₂ e) :
    RunsS P env d₀ (.case t alts ars) v d₂ (c + e + Price.case) :=
  (RunsS.case h ha har hb).of_eq (by simp)

/-- `case` on a constructor of `m` fields, their price with the alternative's, threading the
dictionary. -/
theorem caseAtS {d₀ d₁ d₂ : Dict} {t a : Term} {alts : List Term} {ars : List ℕ} {k : ℕ}
    {fs : List MachineValue} {v : MachineValue} {c e m : ℕ}
    (h : RunsS P env d₀ t (.constructor k fs) d₁ c) (ha : alts[k]? = some a)
    (har : ars[k]? = some m) (hb : RunsS P (fs ++ env) d₁ a v d₂ e) (hm : fs.length = m) :
    RunsS P env d₀ (.case t alts ars) v d₂ (c + (e + Price.fields m) + Price.case) :=
  (RunsS.case h ha (hm ▸ har) hb).of_eq (by subst hm; omega)

/-- `case` on a constructor without fields. -/
theorem case0 {t a : Term} {alts : List Term} {ars : List ℕ} {k : ℕ} {v : MachineValue}
    {c d : ℕ} (h : Runs P env t (.constructor k []) c) (ha : alts[k]? = some a)
    (har : ars[k]? = some 0) (hb : Runs P env a v d) :
    Runs P env (.case t alts ars) v (c + d + Price.case) :=
  fun d₀ ↦ case0S (h d₀) ha har (hb d₀)

/-- `case` on a constructor of `m` fields, their price with the alternative's. -/
theorem caseAt {t a : Term} {alts : List Term} {ars : List ℕ} {k : ℕ} {fs : List MachineValue}
    {v : MachineValue} {c d m : ℕ} (h : Runs P env t (.constructor k fs) c)
    (ha : alts[k]? = some a) (har : ars[k]? = some m) (hb : Runs P (fs ++ env) a v d)
    (hm : fs.length = m) :
    Runs P env (.case t alts ars) v (c + (d + Price.fields m) + Price.case) :=
  fun d₀ ↦ caseAtS (h d₀) ha har (hb d₀) hm

end

end LeanVM.Ram.Compiler

public meta section

namespace LeanVM.Ram.Compiler

open Lean Meta Elab
open LeanVM.Cost (MachineValue MachineProgram MachineEncoding Term Includes)

initialize registerTraceClass `ram.compile

/-- The rules (`LeanVM.Ram.Rule`), by the head constant of the Lean expressions they translate. -/
def rules : List (Name × Name) := [
  (``Option.none, ``Rule.none), (``Option.some, ``Rule.some), (``List.nil, ``Rule.nil),
  (``List.cons, ``Rule.cons), (``Prod.mk, ``Rule.pair), (``Prod.fst, ``Rule.fst),
  (``Prod.snd, ``Rule.snd), (``Option.casesOn, ``Rule.caseOption),
  (``List.casesOn, ``Rule.caseList), (``Prod.casesOn, ``Rule.casePair),
  (``Nat.casesOn, ``Rule.caseNat), (``ite, ``Rule.ite), (``dite, ``Rule.dite),
  (``cond, ``Rule.cond), (``Bool.or, ``Rule.boolOr), (``Bool.and, ``Rule.boolAnd),
  (``Bool.not, ``Rule.boolNot), (``HAdd.hAdd, ``Rule.natAdd), (``HAdd.hAdd, ``Rule.kAdd),
  (``HSub.hSub, ``Rule.natSub), (``HMul.hMul, ``Rule.natMul), (``HMul.hMul, ``Rule.kMul),
  (``HDiv.hDiv, ``Rule.natDiv), (``HMod.hMod, ``Rule.natMod), (``Decidable.decide, ``Rule.natLt),
  (``Decidable.decide, ``Rule.natLe), (``Decidable.decide, ``Rule.natEq),
  (``Decidable.decide, ``Rule.wordLt), (``Decidable.decide, ``Rule.wordEq),
  (``Decidable.decide, ``Rule.kEq), (``Decidable.decide, ``Rule.decideEqTrue),
  (``Decidable.decide, ``Rule.uint8Eq), (``Decidable.decide, ``Rule.decideAnd),
  (``Decidable.decide, ``Rule.decideOr), (``Decidable.decide, ``Rule.decideNot),
  (``HXor.hXor, ``Rule.wXor), (``HXor.hXor, ``Rule.u8Xor), (``HAnd.hAnd, ``Rule.wAnd),
  (``HAnd.hAnd, ``Rule.u8And), (``HAnd.hAnd, ``Rule.natAnd), (``HOr.hOr, ``Rule.natOr),
  (``HXor.hXor, ``Rule.natXor), (``HOr.hOr, ``Rule.wOr), (``HOr.hOr, ``Rule.u8Or),
  (``Complement.complement, ``Rule.wNot), (``HShiftLeft.hShiftLeft, ``Rule.wShl),
  (``HShiftRight.hShiftRight, ``Rule.wShr), (``HShiftRight.hShiftRight, ``Rule.natShiftRight),
  (``UInt64.toNat, ``Rule.wToNat), (``Nat.toUInt64, ``Rule.natToUInt64),
  (``LeanVM.Parameters.K.lane, ``Rule.kLane), (``UInt8.toUInt64, ``Rule.u8ToUInt64),
  (``UInt64.toUInt8, ``Rule.u64ToUInt8), (``BEq.beq, ``Rule.natBEq), (``BEq.beq, ``Rule.wordBEq),
  (``BEq.beq, ``Rule.kBEq), (``Array.size, ``Rule.arrSize),
  (``Array.replicate, ``Rule.arrReplicate), (``Array.toList, ``Rule.arrToList),
  (``List.toArray, ``Rule.listToArray), (``Array.getD, ``Rule.arrGetD),
  (``GetElem?.getElem?, ``Rule.arrGetElem?), (``GetElem.getElem, ``Rule.arrGetElem),
  (``GetElem.getElem, ``Rule.vecGetElem), (``Vector.get, ``Rule.vecGet),
  (``Vector.toArray, ``Rule.vecToArray), (``CompPoly.Extension.Ext.coeff, ``Rule.eLimb0),
  (``CompPoly.Extension.Ext.coeff, ``Rule.eLimb1),
  (``LeanVM.Parameters.E.ofLimbs, ``Rule.eOfLimbs), (``Decidable.decide, ``Rule.u8Lt),
  (``LeanVM.Parameters.K.ofLane, ``Rule.kOfLane), (``UInt8.toNat, ``Rule.uint8ToNat),
  (``UInt64.ofNat, ``Rule.uint64OfNat), (``HShiftLeft.hShiftLeft, ``Rule.natShiftLeft),
  (``Vector.toList, ``Rule.vecToList), (``Vector.mk, ``Rule.vecMk),
  (``Subtype.val, ``Rule.subtypeVal), (``Subtype.mk, ``Rule.subtypeMk),
  (``Array.mk, ``Rule.arrayMk), (``Fin.val, ``Rule.finVal), (``Fin.mk, ``Rule.finMk),
  (``HSub.hSub, ``Rule.kSub), (``BitVec.ofFin, ``Rule.bvOfFin), (``BitVec.toNat, ``Rule.bvToNat),
  (``BitVec.toFin, ``Rule.bvToFin), (``BitVec.ofNat, ``Rule.bvOfNat),
  (`LeanVM.Cost.depFin3, ``Rule.depFin3),
  -- the guest decoder's tables (`Cost/Decoder/GuestTables.lean`), as literals
  (`LeanVM.Cost.Decoder.guestEntries, ``Rule.literalNats),
  (`LeanVM.Cost.Decoder.guestArgCounts, ``Rule.literalNats),
  (`LeanVM.Cost.Decoder.guestRetCounts, ``Rule.literalNats),
  (`LeanVM.Cost.Decoder.guestLocsLit, ``Rule.literalNatArrays)
]

/-- The rules that thread the dictionary (`RunsS`), by head constant: its reads and writes, and
the binding forms the generic match (`translateCasesCore`) does not cover; for a value holding
the dictionary (`Dict × β`), the form ending with its first component. -/
def rulesS : List (Name × Name × Name) := [
  (``Dict.get, ``Rule.dictGet, ``Rule.dictGet), (``Dict.set, ``Rule.dictSet, ``Rule.dictSet),
  (``ite, ``Rule.iteS, ``Rule.iteP), (``dite, ``Rule.diteS, ``Rule.diteP),
  (``cond, ``Rule.condS, ``Rule.condP), (``Nat.casesOn, ``Rule.caseNatS, ``Rule.caseNatP)
]

open LeanVM.Cost in
/-- Rewrites: a library function compiled through an equal form (`lhs = rhs`). -/
def rewrites : List (Name × Name) := [
  (``Array.zipWith, ``Rewrite.arrayZipWith), (``HPow.hPow, ``Rewrite.natTwoPow),
  (``HPow.hPow, ``Rewrite.pow_eq_powSq), (``Decidable.decide, ``Rewrite.decideEqList),
  (``ite, ``Rewrite.iteApp), (``Nat.succ, ``Rewrite.natSucc),
  (``CompPoly.Extension.Ext.coeff, ``Rewrite.eLimbVar), (``dite, ``Rewrite.diteApp),
  (``Decidable.decide, ``Rewrite.decideEqArray), (``Decidable.decide, ``Rewrite.decideEqE),
  (``Decidable.decide, ``Rewrite.decideEqSubtype), (``Decidable.decide, ``Rewrite.decideForallFin),
  (``Decidable.decide, ``Rewrite.decideEqFin), (``Decidable.decide, ``Rewrite.decideBAll),
  (``Decidable.decide, ``Rewrite.decideMemList), (``LeanVM.Parameters.K.ofBits, ``Rewrite.kOfBits),
  (``HAdd.hAdd, ``Rewrite.eAdd), (``HMul.hMul, ``Rewrite.eMul), (``OfNat.ofNat, ``Rewrite.eZero),
  (``OfNat.ofNat, ``Rewrite.eOne), (``Array.ofFn, ``Rewrite.arrOfFn),
  (``List.finRange, ``Rewrite.listFinRange), (``List.ofFn, ``Rewrite.listOfFn),
  (``Finset.prod, ``Rewrite.finsetProdRange), (``Nat.log2, ``Rewrite.natLog2),
  (``Inhabited.default, ``Rewrite.uint64Default), (``Eq.ndrec, ``Rewrite.eqNdrecConst),
  (``List.getLastD, ``Rewrite.listGetLastD), (``Inhabited.default, ``Rewrite.uint8Default),
  (``Vector.ofFn, ``Rewrite.vecOfFn), (``Array.map, ``Rewrite.arrMap),
  (``Array.foldl, ``Rewrite.arrFoldl), (``Array.foldr, ``Rewrite.arrFoldr),
  (``Array.zipIdx, ``Rewrite.arrZipIdx), (``Array.filter, ``Rewrite.arrFilter),
  (``Array.any, ``Rewrite.arrAny), (``Array.isEqv, ``Rewrite.arrIsEqv),
  (``BEq.beq, ``Rewrite.arrBEq), (``Array.all, ``Rewrite.arrAll),
  (``Array.mapIdx, ``Rewrite.arrMapIdx), (``List.mapIdx, ``Rewrite.listMapIdx),
  (``LeanVM.Parameters.ofK, ``LeanVM.Parameters.ofK_eq_ofLimbs)
]

/-- Measures registered by `ram_measure`, by function: over all its parameters. -/
initialize measureExt : SimplePersistentEnvExtension (Name × Expr) (NameMap Expr) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m e ↦ m.insert e.1 e.2
    addImportedFn := fun as ↦ as.foldl (fun m a ↦ a.foldl (fun m e ↦ m.insert e.1 e.2) m) {} }

/-- Rewrites registered by `ram_rewrite`, by the head constant of their left side. -/
initialize rewriteExt : SimplePersistentEnvExtension (Name × Name) (List (Name × Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun l e ↦ l ++ [e]
    addImportedFn := fun as ↦ as.foldl (fun l a ↦ l ++ a.toList) [] }

/-- All rewrites present in the environment. -/
def allRewrites : MetaM (List (Name × Name)) := do
  return rewrites ++ rewriteExt.getState (← getEnv)

/-- What a parameter is: an encoded value, or a function of `arity` arguments (the machine holds
a closure, the spec assumes the closure computes the function at a price), a type, a proof, or an
encoded value another parameter's type depends on (fixed across recursive calls). -/
inductive ParamKind where
  | enc
  | fn (arity : Nat)
  | type
  | proof
  | fixed
  /-- The dictionary (`Dict`): a token in the machine's environment, its contents the
  judgment's (`RunsS`). -/
  | dict
  deriving Inhabited, BEq

/-- An argument of a price: parameter `i`, the price of function parameter `i`, the encoding of
type parameter `i`. -/
inductive PriceArg where
  | param (i : Nat)
  | pfn (i : Nat)
  | inst (i : Nat)
  deriving Inhabited, BEq

/-- A compiled function: the term compiled (a head constant applied to fixed arguments), its
parameters, its index, the constants of its body, price and spec, its price's arguments, and the
bodies its spec needs. -/
structure CompiledFn where
  head : Name
  static : Array Expr
  params : Array ParamKind
  index : Nat
  body : Name
  price : Name
  priceArgs : Array PriceArg
  spec : Name
  deps : Array (Nat × Name)
  /-- A lifted lambda: the closed term compiled. -/
  lam? : Option Expr := none
  deriving Inhabited

/-- The compiled functions, by head constant. -/
initialize compiledExt :
    SimplePersistentEnvExtension CompiledFn (NameMap (Array CompiledFn)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m e ↦ m.insert e.head (((m.find? e.head).getD #[]).push e)
    addImportedFn := fun as ↦ as.foldl (fun m a ↦ a.foldl
      (fun m e ↦ m.insert e.head (((m.find? e.head).getD #[]).push e)) m) {} }

/-- The next free index of the program, past the `reserved` ones. -/
def nextIndex (reserved : Array Nat := #[]) : MetaM Nat := do
  let m := compiledExt.getState (← getEnv)
  let n := m.foldl (fun acc _ fs ↦ fs.foldl (fun acc f ↦ max acc (f.index + 1)) acc) 1
  return reserved.foldl (fun acc r ↦ max acc (r + 1)) n

/-- The name of `f`'s next compiled chain: `LeanVM.Ram.Auto ++ f` and `c0`, `c1`, …, the first not
yet taken. It depends only on the chains of `f` compiled before, so adding or reordering other
functions keeps it. -/
def chainName (f : Name) : CoreM Name := do
  let base := `LeanVM.Ram.Auto ++ f
  let env ← getEnv
  let mut k := 0
  while env.contains ((base.str s!"c{k}").str "costIdx") do k := k + 1
  return base.str s!"c{k}"

/-- An entry of the environment: the encoding of a Lean expression, or a closure `v` computing
the Lean function `f` at the price `pf` (`hf : ∀ a…, RunsApp P v [encodeValue a…]
(encodeValue (f a…)) (pf a…)`). -/
inductive Entry where
  | enc (x : Expr)
  | fn (f v pf hf : Expr) (arity : Nat)

/-- The function being compiled, when it is recursive: its term, the induction hypothesis, the
measure and the price (functions of the tuple of its encoded parameters), that tuple, its
parameters and their kinds. -/
structure SelfInfo where
  term : Expr
  ih : Expr
  measure : Expr
  price : Expr
  x : Expr
  args : Array Expr
  kinds : Array ParamKind

/-- The translation's context: the program, the environment (a list of values) and its entries;
the function being compiled, if it is recursive; the callees' premises `Includes P deps` still to
be proved; the name lifted closures are named after, and their counter. -/
structure Ctx where
  P : Expr
  env : Expr
  vals : Array Entry
  self : Option SelfInfo := none
  pending : IO.Ref (Array (MVarId × Array (Nat × Name)))
  base : Name
  lams : IO.Ref Nat
  /-- The indices of the functions being compiled, not yet registered. -/
  reserved : Array Nat := #[]
  /-- The type parameters in scope (each with a `MachineEncoding` instance in the local context). -/
  types : Array Expr := #[]
  /-- The function's own local context: the callees' premises are created there, outside the
  binders of matches and `let`s. -/
  baseLCtx : LocalContext := {}
  baseInsts : LocalInstances := #[]
  /-- The dictionary the code holds here, in a function of a dictionary. -/
  dict : Option Expr := none

/-- Whether `x`'s value is in the environment. -/
def Ctx.holds (ctx : Ctx) (x : Expr) : Bool :=
  ctx.vals.any fun en ↦ match en with
    | .enc y => y == x
    | _ => false

/-- The context with `x`'s encoding in front. -/
def Ctx.push (ctx : Ctx) (x : Expr) : MetaM Ctx := do
  let v ← mkAppM ``MachineEncoding.encodeValue #[x]
  return { ctx with env := ← mkAppM ``List.cons #[v, ctx.env], vals := #[.enc x] ++ ctx.vals }

/-- The context with the dictionary `d` in front: its token. -/
def Ctx.pushDict (ctx : Ctx) (d : Expr) : MetaM Ctx := do
  return { ctx with env := ← mkAppM ``List.cons #[mkConst ``dictToken, ctx.env],
                    vals := #[.enc d] ++ ctx.vals }

/-- The context with a closure `v` of `f` in front. -/
def Ctx.pushFn (ctx : Ctx) (f v pf hf : Expr) (arity : Nat) : MetaM Ctx := do
  let env ← mkAppM ``List.cons #[v, ctx.env]
  return { ctx with env, vals := #[.fn f v pf hf arity] ++ ctx.vals }

/-- `Runs P env t v c` in the context's program and environment. -/
def runsAt (ctx : Ctx) (t v c : Expr) : Expr := mkAppN (mkConst ``Runs) #[ctx.P, ctx.env, t, v, c]

/-- The parts of `RunsS P env d t v d' c`. -/
def runsSParts? (ty : Expr) : Option (Expr × Expr × Expr × Expr × Expr × Expr × Expr) :=
  if ty.isAppOfArity ``RunsS 7 then
    let a := ty.getAppArgs
    some (a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!)
  else none

/-- The parts of `Runs P env t v c`. -/
def runsParts? (ty : Expr) : Option (Expr × Expr × Expr × Expr × Expr) :=
  if ty.isAppOfArity ``Runs 5 then
    let a := ty.getAppArgs
    some (a[0]!, a[1]!, a[2]!, a[3]!, a[4]!)
  else none

/-- The Lean expression `x` of `encodeValue x`. -/
def encArg? (v : Expr) : Option Expr :=
  if v.isAppOfArity ``MachineEncoding.encodeValue 3 then some v.appArg! else none

/-- The natural number a literal denotes, if `e` is one. -/
def natLit? (e : Expr) : MetaM (Option Nat) := do
  let e ← instantiateMVars e
  if let some n := e.rawNatLit? then return some n
  if e.isConstOf ``Nat.zero then return some 0
  if e.isAppOfArity ``OfNat.ofNat 3 then
    if (← isDefEq (← inferType e) (mkConst ``Nat)) then
      return e.appFn!.appArg!.rawNatLit?
  return none

/-- The arguments as one value: `(x₁, (x₂, …))`, or `x₁` alone, or `()`. -/
def mkTuple (xs : Array Expr) : MetaM Expr := do
  if xs.size == 0 then return mkConst ``Unit.unit
  let mut t := xs[xs.size - 1]!
  for i in (List.range (xs.size - 1)).reverse do
    t ← mkAppM ``Prod.mk #[xs[i]!, t]
  return t

/-- The type of `mkTuple`. -/
def mkTupleType (tys : Array Expr) : MetaM Expr := do
  if tys.size == 0 then return mkConst ``Unit
  let mut t := tys[tys.size - 1]!
  for i in (List.range (tys.size - 1)).reverse do
    t ← mkAppM ``Prod #[tys[i]!, t]
  return t

/-- The components of a tuple `x` of `n` values. -/
def tupleComponents (x : Expr) (n : Nat) : MetaM (Array Expr) := do
  if n == 0 then return #[]
  let mut out := #[]
  let mut t := x
  for _ in [0:n - 1] do
    out := out.push (← mkAppM ``Prod.fst #[t])
    t ← mkAppM ``Prod.snd #[t]
  return out.push t

/-- A body's index in statements: its function's `costIdx`. -/
def idxExpr (i : Nat) (b : Name) : MetaM Expr := do
  let n := b.getPrefix.str "costIdx"
  return if (← getEnv).contains n then mkConst n else mkNatLit i

/-- The list `[(f.costIdx, f.costBody), …]` of a spec's needed bodies. -/
def depsExpr (deps : Array (Nat × Name)) : MetaM Expr := do
  let pairTy ← mkAppM ``Prod #[mkConst ``Nat, mkConst ``LeanVM.Cost.Term]
  let mut l ← mkAppOptM ``List.nil #[pairTy]
  for (i, b) in deps.reverse do
    l ← mkAppM ``List.cons #[← mkAppM ``Prod.mk #[← idxExpr i b, mkConst b], l]
  return l

/-- A callee's premise `Includes P deps`, open until the end, in the function's own context. -/
def Ctx.premise (ctx : Ctx) (deps : Array (Nat × Name)) : MetaM Expr := do
  let ty := mkAppN (mkConst ``Includes) #[ctx.P, ← depsExpr deps]
  let m ← withLCtx ctx.baseLCtx ctx.baseInsts (mkFreshExprMVar ty)
  ctx.pending.modify (·.push (m.mvarId!, deps))
  return m

/-- A proof of `goal` (a decrease) by a tactic, the hypotheses about runs cleared first. -/
def proveByTactic (goal : Expr) : MetaM Expr := do
  let mvar ← mkFreshExprSyntheticOpaqueMVar goal
  let mut g := mvar.mvarId!
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if (ty.find? fun e ↦ e.isConstOf ``RunsBody || e.isConstOf ``RunsApp ||
        e.isConstOf ``RunsBodyS || e.isConstOf ``Includes).isSome then
      g ← g.tryClear d.fvarId
  let tac ← `(tactic| first | omega | (simp_all <;> omega) | decreasing_tactic)
  let remaining ← Term.TermElabM.run' (Tactic.run g (Tactic.evalTactic tac))
  unless remaining.isEmpty do throwError "could not prove {goal}"
  instantiateMVars mvar

/-- `Prod.fst (a, b)` to `a` and `Prod.snd (a, b)` to `b`, everywhere in `e` (inside out), after
`β`. -/
def cleanTuples (e : Expr) : MetaM Expr := do
  let e ← Core.betaReduce (← instantiateMVars e)
  let pair (s : Expr) : Bool := s.appArg!.isAppOfArity ``Prod.mk 4
  Meta.transform e (post := fun s ↦ do
    if s.isAppOfArity ``Prod.fst 3 && pair s then return .done s.appArg!.appFn!.appArg!
    if s.isAppOfArity ``Prod.snd 3 && pair s then return .done s.appArg!.appArg!
    return .done s)

/-- The occurrences of the loose bound variable `i` in `e`. -/
partial def bvarCount (e : Expr) (i : Nat) : Nat :=
  match e with
  | .bvar j => if j == i then 1 else 0
  | .app f a => bvarCount f i + bvarCount a i
  | .lam _ t b _ | .forallE _ t b _ => bvarCount t i + bvarCount b (i + 1)
  | .letE _ t v b _ => bvarCount t i + bvarCount v i + bvarCount b (i + 1)
  | .mdata _ b | .proj _ _ b => bvarCount b i
  | _ => 0

/-- Whether the loose bound variable `i` occurs in a binder's type in `e` (a dependent use). -/
partial def bvarInTypes (e : Expr) (i : Nat) : Bool :=
  match e with
  | .lam _ t b _ | .forallE _ t b _ => t.hasLooseBVar i || bvarInTypes b (i + 1)
  | .letE _ t v b _ => t.hasLooseBVar i || bvarInTypes v i || bvarInTypes b (i + 1)
  | .app f a => bvarInTypes f i || bvarInTypes a i
  | .mdata _ b | .proj _ _ b => bvarInTypes b i
  | _ => false

/-- `f` applied to `args`, β-reduced, a compound data argument used more than once bound by a
`let` (definitionally equal: it is evaluated once). -/
partial def betaWithLets (f : Expr) (args : List Expr) (all : List Expr := args) :
    MetaM Expr := do
  match f, args with
  | .lam n t b _, a :: as =>
    -- an argument another argument mentions (an instance or a proof about it) is substituted
    let mentioned := all.any fun o ↦ o != a && (o.find? (· == a)).isSome
    let simple := a.isFVar || a.isConst || a.isLit || a.isLambda || bvarCount b 0 ≤ 1 ||
      !a.hasFVar || a.isAppOf ``OfNat.ofNat || bvarInTypes b 0 ||
      mentioned || (← isProp t) || (← isType a) || (← whnfR t).isForall ||
      (← isClass? t).isSome
    if simple then betaWithLets (b.instantiate1 a) as all
    else return .letE n t a (← betaWithLets b as all) false
  | f, as => return mkAppN f as.toArray

/-- Every `match` in `e` replaced by its `casesOn` (definitionally equal). -/
def unfoldMatchers (e : Expr) : MetaM Expr := do
  let e ← Meta.transform e (post := fun s ↦ do
    if let .const f _ := s.getAppFn then
      if (← Meta.isMatcher f) && s.getAppNumArgs > 0 then
        if let some s' ← delta? s (· == f) then
          return .visit (← Core.betaReduce s')
    return .done s)
  Core.betaReduce e

/-- The type `α → β → ℕ` of a price of a function of type `α → β → γ`. -/
def priceType (fty : Expr) : MetaM Expr :=
  forallTelescopeReducing fty fun as _ ↦ mkForallFVars as (mkConst ``Nat)

/-- `∀ a…, RunsApp P v [encodeValue a…] (encodeValue (f a…)) (pf a…)` for a function type
`ty`. -/
def runsAppType (P f v pf ty : Expr) : MetaM Expr :=
  forallTelescopeReducing ty fun as _ ↦ do
    let vs ← as.foldrM (fun a l ↦ do
        mkAppM ``List.cons #[← mkAppM ``MachineEncoding.encodeValue #[a], l])
      (← mkAppOptM ``List.nil #[mkConst ``MachineValue])
    let w ← mkAppM ``MachineEncoding.encodeValue #[mkAppN f as]
    mkForallFVars as (mkAppN (mkConst ``RunsApp) #[P, v, vs, w, ← Core.betaReduce (mkAppN pf as)])

/-- The kind of a parameter of type `ty`: a function (not a proof, not a type), or a value. -/
def paramKind (ty : Expr) : MetaM ParamKind := do
  if ← isProp ty then return .proof
  let ty ← whnfR ty
  if ty.isConstOf ``Dict then return .dict
  if ty.isSort then return .type
  if ty.isForall then
    let n ← forallTelescopeReducing ty fun as _ ↦ pure as.size
    return .fn n
  return .enc

/-! ## Dictionaries -/

/-- Whether `e` mentions a dictionary of the local context. -/
def touchesDict (e : Expr) : MetaM Bool := do
  unless e.hasFVar do return false
  return (← getLCtx).foldl (init := false) fun acc dl ↦
    acc || (dl.type.isConstOf ``Dict && e.containsFVar dl.fvarId)

/-- Whether an argument of the application `e` (closed) is a dictionary. -/
def takesDict (e : Expr) : MetaM Bool :=
  e.getAppArgs.anyM fun a ↦ do return (← whnfR (← inferType a)).isConstOf ``Dict

/-- The dictionary the value `x` holds: itself (a `Dict`), its first component (a `Dict × β`). -/
def dictOf? (x : Expr) : MetaM (Option Expr) := do
  let ty ← whnfR (← inferType x)
  if ty.isConstOf ``Dict then return some x
  unless ty.isAppOfArity ``Prod 2 do return none
  unless (← whnfR ty.appFn!.appArg!).isConstOf ``Dict do return none
  return some (← mkAppM ``Prod.fst #[x])

/-- The same dictionary, up to reducible unfolding (a pair's projection). -/
def sameDict (a b : Expr) : MetaM Bool := withReducible (isDefEq a b)

/-- Whether `e` is a branching form: an `if`, a match, a `casesOn`. -/
def isBranch (e : Expr) : MetaM Bool := do
  let .const f _ := e.getAppFn | return false
  let env ← getEnv
  return f == ``ite || f == ``dite || f == ``cond || isCasesOnRecursor env f ||
    isSparseCasesOn env f || (← Meta.isMatcher f)

/-- A definition applied, unfolded: a lambda's body at the arguments (`betaWithLets`). -/
def unfoldApp? (e : Expr) : MetaM (Option Expr) := do
  let .const f lvls := e.getAppFn | return none
  match (← getEnv).find? f with
  | some (.defnInfo info) =>
    if e.getAppNumArgs > 0 && info.value.isLambda then
      let v := info.value.instantiateLevelParams info.levelParams lvls
      return some (← betaWithLets v e.getAppArgs.toList)
    unfoldDefinition? e
  | _ => unfoldDefinition? e

/-- The compiled function `e` is a call of, and the call's data arguments. -/
def findCompiled? (e : Expr) : MetaM (Option (CompiledFn × Array Expr)) := do
  let .const h _ := e.getAppFn | return none
  let some cands := (compiledExt.getState (← getEnv)).find? h | return none
  let args := e.getAppArgs
  for cf in cands do
    if args.size == cf.static.size + cf.params.size then
      let mut ok := true
      for i in [0:cf.static.size] do
        unless ← isDefEq args[i]! cf.static[i]! do
          ok := false
          break
      -- a type parameter needs its encoding: without one, the call is translated otherwise
      if ok then
        let rest := args.extract cf.static.size args.size
        for (a, k) in rest.zip cf.params do
          if k == .type then
            let enc? ← try synthInstance? (← mkAppM ``MachineEncoding #[a]) catch _ => pure none
            if enc?.isNone then
              ok := false
              break
        if ok then return some (cf, rest)
  return none

/-- The bodies a spec needs: its own, then its callees', each once, sorted by index (a callee's
list is then a sublist of its caller's). -/
def mergeDeps (own : Nat × Name) (callees : Array (Array (Nat × Name))) : Array (Nat × Name) :=
  (callees.foldl (fun acc ds ↦ ds.foldl (fun acc d ↦
    if acc.any (·.1 == d.1) then acc else acc.push d) acc) #[own]).qsort (·.1 < ·.1)

/-- A proof of `List.Sublist l' l` for literal lists, `l'`'s entries occurring in `l` in the same
order: one constructor per entry of `l`. -/
partial def sublistProof (ty l' l : Expr) : MetaM Expr := do
  unless l.isAppOfArity ``List.cons 3 do
    unless l'.isAppOfArity ``List.nil 1 do throwError "sublistProof: not a sublist"
    return mkApp (mkConst ``List.Sublist.slnil [0]) ty
  let a := l.appFn!.appArg!
  let t := l.appArg!
  if l'.isAppOfArity ``List.cons 3 && l'.appFn!.appArg! == a then
    let xs := l'.appArg!
    return mkAppN (mkConst ``List.Sublist.cons_cons [0]) #[ty, xs, t, a, ← sublistProof ty xs t]
  return mkAppN (mkConst ``List.Sublist.cons [0]) #[ty, l', t, a, ← sublistProof ty l' t]

/-- A proof of `x ∈ l`, `l` a list literal holding `x` (syntactically), by its position. -/
partial def memProof (x l : Expr) : MetaM Expr := do
  unless l.isAppOfArity ``List.cons 3 do throwError "memProof: {x} not in the list"
  let hd := l.appFn!.appArg!
  let tl := l.appArg!
  let pf ← if hd == x then mkAppOptM ``List.Mem.head #[none, x, tl]
    else mkAppOptM ``List.Mem.tail #[none, x, hd, tl, ← memProof x tl]
  mkExpectedTypeHint pf (← mkAppM ``Membership.mem #[l, x])

/-- The callees' spec premises, from `hP : Includes P deps`. -/
def solvePending (pending : Array (MVarId × Array (Nat × Name))) (P hP deps : Expr) :
    MetaM Unit := do
  for (m, depsH) in pending do
    let l' ← depsExpr depsH
    let pairTy ← mkAppM ``Prod #[mkConst ``Nat, mkConst ``LeanVM.Cost.Term]
    let hs ← sublistProof pairTy l' deps
    m.assign (mkAppN (mkConst ``Includes.ofSublist) #[P, deps, l', hP, hs])

/-- Add a definition with its body exposed (visible to importing modules without `import all`)
and compile it. -/
def addExposedDef (n : Name) (ty val : Expr) (red : ReducibilityHints := .abbrev) :
    MetaM Unit := do
  let decl := Declaration.defnDecl (mkDefinitionValEx n [] ty val red .safe [])
  addDecl decl (forceExpose := true)
  compileDecl decl

/-- Add a price, exposed; compiled unless it calls a noncomputable price. -/
def addPriceDef (n : Name) (ty val : Expr) : MetaM Unit := do
  let decl := Declaration.defnDecl (mkDefinitionValEx n [] ty val (.regular 0) .safe [])
  addDecl decl (forceExpose := true)
  let env ← getEnv
  if val.getUsedConstants.any (isNoncomputable env) then
    modifyEnv (addNoncomputable · n)
  else compileDecl decl

/-! ## Folding prices -/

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

/-- **The fold** of a price `e`: no `0 +`, no `+ 0`, sums nested to the left, the lengths of
literal lists evaluated, the `extra` equations (decided guards) applied; the folded price and a
proof `e = e'` (`none`: unchanged). -/
def foldPrice (e : Expr) (extra : Array Expr := #[]) : MetaM Simp.Result := do
  let mut thms ← [``Nat.add_zero, ``Nat.zero_add, ``add_left_nest].foldlM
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
  -- a literal table's price is a sum as deep as the table is long
  let (r, _) ← withTheReader Core.Context
    (fun c ↦ { c with maxRecDepth := max c.maxRecDepth 100000 }) (Meta.simp e ctx #[s])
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

mutual

/-- **The translation** of `e`: its code, its price, and a proof of
`Runs P env code (encodeValue e) price`. -/
partial def translate (ctx : Ctx) (e : Expr) : MetaM (Expr × Expr × Expr) := do
  let e ← instantiateMVars e
  let e := e.consumeMData.headBeta
  let encE ← mkAppM ``MachineEncoding.encodeValue #[e]
  -- a `let` applied: the application inside its body (definitionally equal)
  if let .letE n ty v b nd := e.getAppFn then
    if e.getAppNumArgs > 0 then
      let e' := Expr.letE n ty v (mkAppN b (e.getAppArgs.map (·.liftLooseBVars 0 1))) nd
      let (t, c, p) ← translate ctx e'
      return (t, c, ← mkExpectedTypeHint p (runsAt ctx t encE c))
  -- a variable of the environment
  for h : i in [0:ctx.vals.size] do
    if let .enc x := ctx.vals[i] then
      if x == e then
        let hget ← mkEqRefl (← mkAppM ``Option.some #[encE])
        return ← parts
          (← mkAppOptM ``Rule.var #[ctx.P, ctx.env, none, none, mkNatLit i, e, hget])
  -- a natural number literal
  if let some n ← natLit? e then
    return ← parts (← mkAppOptM ``Rule.natLit #[ctx.P, ctx.env, mkNatLit n])
  -- a literal of `K`, `UInt64` or `UInt8`: the natural number it encodes as, evaluated
  if e.isAppOfArity ``OfNat.ofNat 3 && !e.hasFVar then
    let ty ← inferType e
    let lit (rule : Name) (num : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
      let r ← withTransparency .all <| reduce num
      let n := match r.rawNatLit? with
        | some k => mkNatLit k
        | none => match r.nat? with
          | some k => mkNatLit k
          | none => num
      let hn ← mkExpectedTypeHint (← mkEqRefl n) (← mkEq num n)
      some <$> parts (← mkAppOptM rule #[ctx.P, ctx.env, e, n, hn])
    let r? ← if ← isDefEq ty (mkConst ``LeanVM.Parameters.K) then
        lit ``Rule.kLit
          (← mkAppM ``UInt64.toNat #[← mkAppM ``LeanVM.Parameters.K.lane #[e]])
      else if ← isDefEq ty (mkConst ``UInt64) then
        lit ``Rule.wordLit (← mkAppM ``UInt64.toNat #[e])
      else if ← isDefEq ty (mkConst ``UInt8) then
        lit ``Rule.u8Lit (← mkAppM ``UInt8.toNat #[e])
      else pure none
    if let some r := r? then return r
  -- `let`: the body with the value itself, read from the environment where it occurs
  if let .letE _ ty v b _ := e then
    -- a function, a type, a proof, an instance: substituted
    if (← whnf ty).isForall || (← isProp ty) || (← isType v) || (← isClass? ty).isSome then
      return ← translate ctx (b.instantiate1 v)
    let (tv, _, pv) ← translate ctx v
    let ctx' ← ctx.push v
    let (tb, cb, pb) ← translate ctx' (b.instantiate1 v)
    if tb.hasFVar then throwError "translate: the code of a `let` body depends on its variable"
    let pb ← mkExpectedTypeHint pb (runsAt ctx' tb encE cb)
    return ← parts (← mkAppM ``Runs.letIn #[pv, pb])
  -- a function of a finite domain held as data (not a closure of the environment), at an index
  if let .app g i := e then
    let isClosure := ctx.vals.any fun en ↦ match en with
      | .fn f .. => f == g.getAppFn
      | _ => false
    let gf := g.getAppFn
    let projApplied ← match gf with
      | .const c _ => do
        match ← getProjectionFnInfo? c with
        | some info => pure (g.getAppNumArgs == info.numParams + 1)
        | none => pure false
      | _ => pure false
    let isData := gf.isFVar || g.isProj || projApplied
    if !g.isLambda && !isClosure && isData then
      let gty ← whnf (← inferType g)
      if let .forallE _ dom _ _ := gty then
        if (← whnf dom).isAppOf ``Fin && !gty.bindingBody!.hasLooseBVars then
          let (_, _, pg) ← translate ctx g
          let (_, _, pi) ← translate ctx i
          return ← parts (← mkAppM ``Rule.finFunApp #[pg, pi])
  -- an application of a closure of the environment
  if let .fvar _ := e.getAppFn then
    for h : i in [0:ctx.vals.size] do
      if let .fn f v _ hf arity := ctx.vals[i] then
        if f == e.getAppFn && e.getAppNumArgs == arity then
          let args := e.getAppArgs
          let (_, _, _, pl) ← translateList ctx (args.toList.map .inl)
          let hget ← mkEqRefl (← mkAppM ``Option.some #[v])
          let pv ← mkAppOptM ``Rule.rawVar #[ctx.P, ctx.env, mkNatLit i, v, hget]
          return ← parts (← mkAppM ``Rule.applyClosure #[pv, pl, mkAppN hf args])
  -- a call of the function being compiled, or of a compiled function
  if let some self := ctx.self then
    if e.getAppFn == self.term.getAppFn &&
        e.getAppNumArgs == self.term.getAppNumArgs + self.args.size then
      if ← (self.term.getAppArgs.zip (e.getAppArgs.extract 0 self.term.getAppNumArgs)).allM
          fun (a, b) ↦ isDefEq a b then
        let (t, c, p, _) ← translateSelfCall ctx self e
        return (t, c, p)
  -- a non-recursive function given a lambda calling the function being compiled (a `bind` of
  -- `Option`): unfolded, the lambda applied in place, not called
  let inlined ← givenSelfLambda ctx e
  if !inlined then
    if let some (cf, args) ← findCompiled? e then
      return ← translateCall ctx cf args
  -- a constructor, a `casesOn`, a projection of a type encoded as constructors
  if let .const f _ := e.getAppFn then
    let env ← getEnv
    if let some (.ctorInfo ci) := env.find? f then
      if e.getAppNumArgs == ci.numParams + ci.numFields then
        if let some r ← translateCtor ctx ci e then return r
    if isCasesOnRecursor env f then
      if let some (t, c, p, _) ← translateCases { ctx with dict := none } f e then
        return (t, c, p)
    if isSparseCasesOn env f then
      if let some (t, c, p, _) ← translateSparse { ctx with dict := none } f e then
        return (t, c, p)
    if let some pinfo ← getProjectionFnInfo? f then
      if e.getAppNumArgs == pinfo.numParams + 1 then
        if let some r ← translateProj ctx pinfo.ctorName pinfo.i (e.getArg! pinfo.numParams) e
        then return r
  -- a method of an instance: the instance's field
  if let .proj _ i s := e.getAppFn then
    let s' ← whnf s
    if let .const c _ := s'.getAppFn then
      if let some (.ctorInfo ci) := (← getEnv).find? c then
        let field := s'.getArg! (ci.numParams + i)
        return ← translate ctx (mkAppN field e.getAppArgs).headBeta
  if let .proj _ i s := e then
    let s' ← whnfCore s
    if let .const c _ := s'.getAppFn then
      if let some (.ctorInfo ci) := (← getEnv).find? c then
        if s'.getAppNumArgs == ci.numParams + ci.numFields then
          return ← translate ctx (s'.getArg! (ci.numParams + i))
  if let .proj sName i s := e then
    let env ← getEnv
    if (getStructureInfo? env sName).isSome then
      let ctorName := (getStructureCtor env sName).name
      if let some r ← translateProj ctx ctorName i s e then return r
  -- a `match`: its `casesOn`
  if let .const f _ := e.getAppFn then
    if (← Meta.isMatcher f) then
      match ← delta? e (· == f) with
      | some e' =>
        let (t, c, p) ← translate ctx (← Core.betaReduce e')
        return (t, c, ← mkExpectedTypeHint p (runsAt ctx t encE c))
      | none => throwError "translate: cannot unfold the match {e}"
  -- a product in `K`: a call of its compiled body (`Rule.kMulCall`), once it is compiled
  if let some r ← translateKMul ctx e then return r
  -- a rule
  let fn := e.getAppFn
  if let .const f _ := fn then
    for (key, rule) in rules do
      if key == f then
        if let some r ← tryRule ctx rule e then return r
    -- a rewrite
    for (key, rw) in ← allRewrites do
      if key == f then
        if let some r ← tryRewrite ctx rw e then return r
    -- `decide p`, `p` a definition: decided as its unfolding
    if f == ``Decidable.decide && e.getAppNumArgs == 2 then
      if let some r ← decideUnfolded ctx e then return r
    -- a recursive definition: compiled on demand, then called
    if !inlined && (← compileOnDemand ctx f e).isSome then
      if let some (cf', args) ← findCompiled? e then
        return ← translateCall ctx cf' args
    -- a definition: unfolded (the run stated at `e`, definitionally equal), its compound
    -- arguments used more than once bound by `let`s
    if let some e' ← unfoldApp? e then
      trace[ram.compile] "unfold {f} depth {e'.approxDepth}"
      let (t, c, p) ← try translate ctx (← unfoldMatchers e'.headBeta)
        catch ex => throwError "{ex.toMessageData}\n  in the unfolding of {f}"
      return (t, c, ← mkExpectedTypeHint p (runsAt ctx t encE c))
  -- a function of a finite domain as data: the array of its values
  if e.isLambda then
    if let .forallE _ dom _ _ ← whnfR (← inferType e) then
      if (← whnfR dom).isAppOfArity ``Fin 1 then
        let (_, _, p) ← translate ctx (← mkAppM ``Array.ofFn #[e])
        return ← parts (← mkAppM ``Rule.finFunOfArray #[p])
  throwError "translate: no rule for {e} (head {e.getAppFn})"

/-- Whether `e` applies a non-recursive definition to a lambda calling the function being
compiled. -/
partial def givenSelfLambda (ctx : Ctx) (e : Expr) : MetaM Bool := do
  let some self := ctx.self | return false
  let .const f _ := e.getAppFn | return false
  unless e.getAppArgs.any fun a ↦
      a.isLambda && (a.find? (·.getAppFn == self.term.getAppFn)).isSome do
    return false
  return !(← isRecursive f)

/-- A product in `K`, `a * b`: a call of the product's compiled body (`Rule.kMulFn`, compiled by
`ram_compile`) at a constant price (`Rule.kMulCall`); `none` before it is compiled (its own body,
by `Rule.kMul`), or if `e` is no product in `K`. -/
partial def translateKMul (ctx : Ctx) (e : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  unless e.isAppOfArity ``HMul.hMul 6 do return none
  let kTy := mkConst ``LeanVM.Parameters.K
  unless ← isDefEq (← inferType e) kTy do return none
  let some cands := (compiledExt.getState (← getEnv)).find? ``Rule.kMulFn | return none
  let some cf := cands[0]? | return none
  let a := e.getArg! 4
  let b := e.getArg! 5
  unless (← isDefEq (← inferType a) kTy) && (← isDefEq (← inferType b) kTy) do return none
  unless ← withTransparency .instances (isDefEq (← mkAppM ``HMul.hMul #[a, b]) e) do return none
  let (_, _, pa) ← translate ctx a
  let (_, _, pb) ← translate ctx b
  let hInc ← ctx.premise cf.deps
  let body := mkConst cf.body
  let hbody ← mkExpectedTypeHint (← mkEqRefl body)
    (← mkEq body (mkConst ``Rule.kMulBody))
  let (t, c, pf) ← parts (← mkAppOptM ``Rule.kMulCall
    #[ctx.P, ctx.env, none, none, a, b, none, none, ← idxExpr cf.index cf.body, body, hInc, hbody,
      pa, pb])
  return some (t, c, ← mkExpectedTypeHint pf
    (runsAt ctx t (← mkAppM ``MachineEncoding.encodeValue #[e]) c))

/-- Unify a rule's value `encodeValue pat` with `encodeValue e`: argument by argument when `pat`
and `e` have the same head constant (so that a `casesOn` is not unfolded first, structure eta
turning it into projections), as a whole otherwise. -/
partial def matchValue (v target : Expr) : MetaM Bool := do
  unless v.isAppOfArity ``MachineEncoding.encodeValue 3 &&
      target.isAppOfArity ``MachineEncoding.encodeValue 3 do return ← isDefEq v target
  unless ← isDefEq (v.getArg! 0) (target.getArg! 0) do return false
  unless ← isDefEq (v.getArg! 1) (target.getArg! 1) do return false
  let pat ← instantiateMVars (v.getArg! 2)
  let e := target.getArg! 2
  if pat.getAppFn.isConst && pat.getAppFn.constName? == e.getAppFn.constName? &&
      pat.getAppNumArgs == e.getAppNumArgs then
    for (a, b) in pat.getAppArgs.zip e.getAppArgs do
      -- a pattern variable: assigned (its type checked as Lean does)
      if (← instantiateMVars a).isMVar then
        unless ← isDefEq a b do return false
        continue
      unless ← withTransparency .instances (isDefEq a b) do
        -- a type, a predicate, a proof or an instance: equal after unfolding
        let bty ← inferType b
        -- a proposition decides the computation: data
        let isPropB ← isProp b
        let data := isPropB || (!(← isType b) && !(← isProp bty) && (← isClass? bty).isNone &&
          !(← isTypeFormerType bty))
        unless !data && (← isDefEq a b) do return false
    return true
  withTransparency .instances (isDefEq pat e)

/-- `e` translated through the equation `rw : lhs = rhs` whose `lhs` unifies with `e`. -/
partial def tryRewrite (ctx : Ctx) (rw : Name) (e : Expr) :
    MetaM (Option (Expr × Expr × Expr)) := do
  let s ← saveState
  let info ← getConstInfo rw
  let lvls ← info.levelParams.mapM fun _ ↦ mkFreshLevelMVar
  let (args, _, concl) ←
    forallMetaTelescopeReducing (info.type.instantiateLevelParams info.levelParams lvls)
  let some (_, lhs, rhs) := concl.eq? | throwError "{rw} is not an equation"
  -- a `decide` rewrite matches on its proposition (not through the `Decidable` instances)
  if lhs.isAppOfArity ``Decidable.decide 2 && e.isAppOfArity ``Decidable.decide 2 then
    unless ← isDefEq (lhs.getArg! 0) (e.getArg! 0) do
      s.restore
      return none
  unless ← isDefEq lhs e do
    s.restore
    return none
  -- instance arguments not fixed by unification
  for a in args do
    unless (← a.mvarId!.isAssigned) do
      let aty ← instantiateMVars (← inferType a)
      if (← isClass? aty).isSome then
        a.mvarId!.assign (← synthInstance aty)
  let eqPf ← instantiateMVars (mkAppN (mkConst rw lvls) args)
  if eqPf.hasMVar then
    s.restore
    return none
  let rhs ← instantiateMVars rhs
  let (t, c, pf) ← translate ctx rhs
  let motive ← withLocalDeclD `z (← inferType e) fun z ↦ do
    mkLambdaFVars #[z] (runsAt ctx t (← mkAppM ``MachineEncoding.encodeValue #[z]) c)
  return some (t, c, ← mkEqMPR (← mkCongrArg motive eqPf) pf)

/-- `decide p` for `p` a definition (not a projection): `decide` of its unfolding, at the
instance found for it, equal by `decide_eq_decide`. -/
partial def decideUnfolded (ctx : Ctx) (e : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let p := e.appFn!.appArg!
  let .const pn _ := p.getAppFn | return none
  let some (.defnInfo _) := (← getEnv).find? pn | return none
  if (← isProjectionFn pn) || (← isInstance pn) then return none
  let some p' ← unfoldDefinition? p | return none
  let p' := p'.headBeta
  let some inst' ← synthInstance? (mkApp (mkConst ``Decidable) p') | return none
  let e' := mkApp2 (mkConst ``Decidable.decide) p' inst'
  let iff ← mkExpectedTypeHint (← mkAppM ``Iff.refl #[p]) (← mkAppM ``Iff #[p, p'])
  let eqPf ← mkAppM ``Iff.mpr
    #[← mkAppOptM ``decide_eq_decide #[p, p', e.appArg!, inst'], iff]
  let (t, c, pf) ← translate ctx e'
  let motive ← withLocalDeclD `z (← inferType e) fun z ↦ do
    mkLambdaFVars #[z] (runsAt ctx t (← mkAppM ``MachineEncoding.encodeValue #[z]) c)
  return some (t, c, ← mkEqMPR (← mkCongrArg motive eqPf) pf)

/-- Which of the fields `fs` hold data (not proofs). -/
partial def dataMask (fs : Array Expr) : MetaM (Array Bool) :=
  fs.mapM fun f ↦ do return !(← isProp (← inferType f))

/-- The list `[encodeValue x₀, …]` of the data fields. -/
partial def encList (xs : Array Expr) : MetaM Expr := do
  xs.foldrM (fun x l ↦ do mkAppM ``List.cons #[← mkAppM ``MachineEncoding.encodeValue #[x], l])
    (← mkAppOptM ``List.nil #[mkConst ``MachineValue])

/-- Whether `encodeValue x`, `x` a constructor applied to `fields`, is `.constructor j` of its
data fields' encodings (the type's encoding is the constructors', not one of its own such as
`E`'s limbs). -/
partial def encodesAsCtor (x : Expr) (j : Nat) (fields : Array Expr) : MetaM Bool := do
  try
    let v ← whnfD (← mkAppM ``MachineEncoding.encodeValue #[x])
    unless v.isAppOfArity ``MachineValue.constructor 2 do return false
    let tag ← whnfD (← instantiateMVars v.appFn!.appArg!)
    unless tag.nat? == some j || tag.rawNatLit? == some j do return false
    let dataFs := (fields.zip (← dataMask fields)).filterMap fun (f, m) ↦
      if m then some f else none
    isDefEq v.appArg! (← encList dataFs)
  catch _ => return false

/-- A constructor application: `.constructor j` of its data fields. -/
partial def translateCtor (ctx : Ctx) (ci : ConstructorVal) (e : Expr) :
    MetaM (Option (Expr × Expr × Expr)) := do
  let fields := e.getAppArgs.extract ci.numParams e.getAppNumArgs
  unless ← encodesAsCtor e ci.cidx fields do return none
  let mask ← dataMask fields
  let dataFs := (fields.zip mask).filterMap fun (f, m) ↦ if m then some f else none
  let k := mkNatLit ci.cidx
  let pf ← if dataFs.isEmpty then mkAppOptM ``Runs.tag #[ctx.P, ctx.env, k] else do
    let (ts, vs, c, pl) ← translateList ctx (dataFs.toList.map .inl)
    let hts ← mkAppM ``List.cons_ne_nil #[ts.appFn!.appArg!, ts.appArg!]
    pure (mkAppN (mkConst ``Runs.ctor) #[ctx.P, ctx.env, k, ts, vs, c, hts, pl])
  let (t, c, pf) ← parts pf
  return some (t, c, ← mkExpectedTypeHint pf
    (runsAt ctx t (← mkAppM ``MachineEncoding.encodeValue #[e]) c))

/-- A projection: `.field k` of the structure's code, `k` the field's position among the data
fields. -/
partial def translateProj (ctx : Ctx) (ctorName : Name) (i : Nat) (s e : Expr) :
    MetaM (Option (Expr × Expr × Expr)) := do
  let sTy ← whnf (← inferType s)
  let .const sTyName lvls := sTy.getAppFn | return none
  let ci ← getConstInfoCtor ctorName
  unless sTyName == ci.induct do return none
  let params := sTy.getAppArgs
  let ctorTy ← instantiateForall (← instantiateTypeLevelParams ci.toConstantVal lvls) params
  let fieldsOf ← forallTelescopeReducing ctorTy fun fs _ ↦ dataMask fs
  unless fieldsOf[i]?.getD false do return none
  -- the data fields of `s`, as projections
  let structName := sTy.getAppFn.constName!
  let mut projs := #[]
  let mut k := 0
  for j in [0:fieldsOf.size] do
    if fieldsOf[j]! then
      if j == i then k := projs.size
      projs := projs.push (Expr.proj structName j s)
  let allProjs := (List.range fieldsOf.size).toArray.map fun j ↦ Expr.proj structName j s
  unless ← encodesAsCtor (mkAppN (mkAppN (mkConst ctorName lvls) params) allProjs) 0 allProjs do
    return none
  let (t, c, p) ← translate ctx s
  let fs ← encList projs
  let hCtor ← mkExpectedTypeHint p
    (runsAt ctx t (mkApp2 (mkConst ``MachineValue.constructor) (mkNatLit 0) fs) c)
  let v ← mkAppM ``MachineEncoding.encodeValue #[e]
  let hi ← mkEqRefl (← mkAppM ``Option.some #[v])
  some <$> parts (mkAppN (mkConst ``Runs.field)
    #[ctx.P, ctx.env, mkNatLit k, mkNatLit 0, t, fs, v, c, hCtor, hi])

/-- A case split on `major` (of an inductive type encoded as constructors, without indices), its
result not depending on the value: `.case` of the branches (each its constructor's data fields'
count as its arity), each run with the constructor's data fields in front. `bodyOf j fields` is
branch `j`'s Lean expression, `valOf x` the split's value at `x`. The price is
`c + casesOn x (cⱼ + Price.fields nⱼ) + Price.case` (`Price.fields 0` left out).

In a function of a dictionary (`ctx.dict`), the dictionary is threaded: from the scrutinee's into
each branch (a `Dict × β` rebinding it to its first field), the split's after it the value's own
when every branch's is (`dictOf?`), the scrutinee's when no branch changes it, else the `casesOn`
of the branches'. The last component is that dictionary. -/
partial def translateCasesCore (ctx : Ctx) (major : Expr)
    (bodyOf : Nat → Array Expr → MetaM Expr) (valOf : Expr → MetaM Expr) (e : Expr) :
    MetaM (Option (Expr × Expr × Expr × Option Expr)) := do
  let majTy ← whnf (← inferType major)
  let .const indName lvls := majTy.getAppFn | return none
  let indVal ← getConstInfoInduct indName
  unless indVal.numIndices == 0 do return none
  let params := majTy.getAppArgs
  let nc := indVal.ctors.length
  let casesOn := mkCasesOnName indName
  let (t0, c0, p0, d₁?) ← translateM ctx major
  let rebind ← if d₁?.isSome && indName == ``Prod then
      pure ((← whnfR params[0]!).isConstOf ``Dict)
    else pure false
  if let some d₁ := d₁? then
    if rebind then
      unless ← sameDict d₁ (← mkAppM ``Prod.fst #[major]) do
        throwError "translate: {major} does not hold the current dictionary {d₁}"
  -- `Runs P env t v c`, or `RunsS P env d t v d' c` given the dictionaries
  let judg (env t v c : Expr) (ds : Option (Expr × Expr)) : Expr := match ds with
    | some (d, d') => mkAppN (mkConst ``RunsS) #[ctx.P, env, d, t, v, d', c]
    | none => mkAppN (mkConst ``Runs) #[ctx.P, env, t, v, c]
  -- the branches: code, price, proof and dictionary, abstracted over the fields and
  -- `major = C fields`
  let mut alts : Array Expr := #[]
  let mut costLams : Array Expr := #[]
  let mut pfLams : Array Expr := #[]
  let mut dictLams : Array Expr := #[]
  let mut arities : Array Nat := #[]
  let mut carried := true
  let mut kept := !rebind
  for ctorName in indVal.ctors, j in [0:nc] do
    let ctorTy ← instantiateForall (← inferType (mkConst ctorName lvls)) params
    let r ← forallTelescopeReducing ctorTy fun fields _ ↦ do
      let ctorApp := mkAppN (mkAppN (mkConst ctorName lvls) params) fields
      unless ← encodesAsCtor ctorApp j fields do return none
      let mask ← dataMask fields
      let dataFs := (fields.zip mask).filterMap fun (f, m) ↦ if m then some f else none
      withLocalDeclD `hx (← mkEq major ctorApp) fun hx ↦ do
        let mut ctx' := ctx
        for f in dataFs.reverse do ctx' ← ctx'.push f
        let dIn := if rebind then fields[0]? else d₁?
        let body ← Core.betaReduce (← bodyOf j fields)
        let (tj, cj, pj, dj?) ← translateM { ctx' with dict := dIn } body
        if tj.hasFVar then throwError "translate: code depends on a field: {tj}"
        if cj.containsFVar hx.fvarId! then throwError "translate: a price depends on a match"
        let cj' ← if dataFs.isEmpty then pure cj else
          mkAdd cj (mkApp (mkConst ``Price.fields) (mkNatLit dataFs.size))
        let dj ← dj?.mapM fun dj ↦ do
          if dj.containsFVar hx.fvarId! then throwError "translate: a dictionary depends on a match"
          let own ← match ← dictOf? body with
            | some δ => sameDict dj δ
            | none => pure false
          return (← mkLambdaFVars fields dj, own, some dj == dIn)
        return some (tj, ← mkLambdaFVars fields cj', ← mkLambdaFVars (fields.push hx) pj,
          dataFs.size, dj)
    let some (tj, cj, pj, ar, dj) := r | return none
    alts := alts.push tj
    arities := arities.push ar
    costLams := costLams.push cj
    pfLams := pfLams.push pj
    if let some (dl, own, same) := dj then
      dictLams := dictLams.push dl
      carried := carried && own
      kept := kept && same
  let altsE ← alts.foldrM (fun a l ↦ mkAppM ``List.cons #[a, l])
    (← mkAppOptM ``List.nil #[mkConst ``LeanVM.Cost.Term])
  let aritiesE ← arities.foldrM (fun a l ↦ mkAppM ``List.cons #[mkNatLit a, l])
    (← mkAppOptM ``List.nil #[mkConst ``Nat])
  let code := mkApp3 (mkConst ``LeanVM.Cost.Term.case) t0 altsE aritiesE
  let constMotive (ty : Expr) : MetaM Expr := do
    withLocalDeclD `x (← inferType major) fun y ↦ mkLambdaFVars #[y] ty
  let costOf (x : Expr) : MetaM Expr := do
    let cases := mkAppN (mkConst casesOn (Level.one :: lvls))
      (params ++ #[← constMotive (mkConst ``Nat), x] ++ costLams)
    mkAdd (← mkAdd c0 cases) (mkConst ``Price.case)
  let encOf (x : Expr) : MetaM Expr := do mkAppM ``MachineEncoding.encodeValue #[← valOf x]
  -- the dictionaries before and after the split at `x`
  let dictsAt (x : Expr) : MetaM (Option (Expr × Expr)) := do
    let (some d, some d₁) := (ctx.dict, d₁?) | return none
    if carried then return (d, ·) <$> (← dictOf? (← valOf x))
    if kept then return some (d, d₁)
    return some (d, mkAppN (mkConst casesOn (Level.one :: lvls))
      (params ++ #[← constMotive (mkConst ``Dict), x] ++ dictLams))
  -- the proof, by cases on the value
  let pmotive ← withLocalDeclD `x (← inferType major) fun x ↦ do
    mkLambdaFVars #[x]
      (← mkArrow (← mkEq major x) (judg ctx.env code (← encOf x) (← costOf x) (← dictsAt x)))
  let mut minorPfs : Array Expr := #[]
  for ctorName in indVal.ctors, j in [0:nc] do
    let ctorTy ← instantiateForall (← inferType (mkConst ctorName lvls)) params
    let mp ← forallTelescopeReducing ctorTy fun fields _ ↦ do
      let ctorApp := mkAppN (mkAppN (mkConst ctorName lvls) params) fields
      let mask ← dataMask fields
      let dataFs := (fields.zip mask).filterMap fun (f, m) ↦ if m then some f else none
      withLocalDeclD `hx (← mkEq major ctorApp) fun hx ↦ do
        let fs ← encList dataFs
        -- the scrutinee's run at `C fields`, ending with the branch's dictionary
        let dIn? := if rebind then fields[0]? else d₁?
        let dsIn := match ctx.dict, dIn? with
          | some d, some dIn => some (d, dIn)
          | _, _ => none
        let rmotive ← withLocalDeclD `z (← inferType major) fun z ↦ do
          let ds ← match ctx.dict, d₁? with
            | some d, some d₁ =>
              pure (some (d, ← if rebind then mkAppM ``Prod.fst #[z] else pure d₁))
            | _, _ => pure none
          mkLambdaFVars #[z] (judg ctx.env t0 (← mkAppM ``MachineEncoding.encodeValue #[z]) c0 ds)
        let ctorV := mkApp2 (mkConst ``MachineValue.constructor) (mkNatLit j) fs
        let h0 ← mkExpectedTypeHint (← mkEqNDRec rmotive p0 hx) (judg ctx.env t0 ctorV c0 dsIn)
        let ha ← mkEqRefl (← mkAppM ``Option.some #[alts[j]!])
        let har ← mkEqRefl (← mkAppM ``Option.some #[mkNatLit dataFs.size])
        let pj := pfLams[j]!.beta (fields.push hx)
        let env' ← mkAppM ``HAppend.hAppend #[fs, ctx.env]
        let m := mkNatLit dataFs.size
        let hm ← mkExpectedTypeHint (← mkEqRefl m) (← mkEq (← mkAppM ``List.length #[fs]) m)
        let pf ← match runsSParts? (← inferType pj), dsIn with
          | some (_, _, _, _, w, dj, cj), some (d, dIn) =>
            if dataFs.isEmpty then
              pure (mkAppN (mkConst ``case0S) #[ctx.P, ctx.env, d, dIn, dj, t0, alts[j]!, altsE,
                aritiesE, mkNatLit j, w, c0, cj, h0, ha, har, pj])
            else
              let pj ← mkExpectedTypeHint pj
                (mkAppN (mkConst ``RunsS) #[ctx.P, env', dIn, alts[j]!, w, dj, cj])
              pure (mkAppN (mkConst ``caseAtS) #[ctx.P, ctx.env, d, dIn, dj, t0, alts[j]!, altsE,
                aritiesE, mkNatLit j, fs, w, c0, cj, m, h0, ha, har, pj, hm])
          | _, _ =>
            let some (_, _, _, w, cj) := runsParts? (← inferType pj) | throwError "not a run"
            if dataFs.isEmpty then
              pure (mkAppN (mkConst ``case0) #[ctx.P, ctx.env, t0, alts[j]!, altsE, aritiesE,
                mkNatLit j, w, c0, cj, h0, ha, har, pj])
            else
              let pj ← mkExpectedTypeHint pj
                (mkAppN (mkConst ``Runs) #[ctx.P, env', alts[j]!, w, cj])
              pure (mkAppN (mkConst ``caseAt) #[ctx.P, ctx.env, t0, alts[j]!, altsE, aritiesE,
                mkNatLit j, fs, w, c0, cj, m, h0, ha, har, pj, hm])
        mkLambdaFVars (fields.push hx) pf
    minorPfs := minorPfs.push mp
  let pf := mkApp (mkAppN (mkConst casesOn (Level.zero :: lvls))
    (params ++ #[pmotive, major] ++ minorPfs)) (← mkEqRefl major)
  let cost ← costOf major
  let ds ← dictsAt major
  return some (code, cost, ← mkExpectedTypeHint pf
    (judg ctx.env code (← mkAppM ``MachineEncoding.encodeValue #[e]) cost ds), ds.map (·.2))

/-- A `casesOn` with a constant motive. -/
partial def translateCases (ctx : Ctx) (casesOn : Name) (e : Expr) :
    MetaM (Option (Expr × Expr × Expr × Option Expr)) := do
  let indVal ← getConstInfoInduct casesOn.getPrefix
  let np := indVal.numParams
  let nc := indVal.ctors.length
  let args := e.getAppArgs
  unless indVal.numIndices == 0 && args.size == np + 2 + nc do return none
  let motive ← Core.betaReduce args[np]!
  let constMotive ← lambdaTelescope motive fun xs b ↦
    pure !(b.hasAnyFVar (xs.contains <| .fvar ·))
  unless constMotive do return none
  let major := args[np + 1]!
  let minors := args.extract (np + 2) (np + 2 + nc)
  translateCasesCore ctx major (fun j fields ↦ pure (mkAppN minors[j]! fields))
    (fun x ↦ pure (mkAppN e.getAppFn (args.set! (np + 1) x))) e

/-- A sparse `casesOn` (arms for some constructors, a catch-all with a proof that the value is
none of them), as a full case split: the catch-all at each other constructor, its proof by
`decide`. -/
partial def translateSparse (ctx : Ctx) (f : Name) (e : Expr) :
    MetaM (Option (Expr × Expr × Expr × Option Expr)) := do
  let some info ← getSparseCasesOnInfo f | return none
  let args := e.getAppArgs
  unless args.size == info.arity do return none
  let major := args[info.majorPos]!
  let indVal ← getConstInfoInduct info.indName
  let np := indVal.numParams
  let motive ← Core.betaReduce args[np]!
  let constMotive ← lambdaTelescope motive fun xs b ↦
    pure !(b.hasAnyFVar (xs.contains <| .fvar ·))
  unless constMotive do return none
  let nArms := info.insterestingCtors.size
  -- the catch-all's hypothesis names the value: every occurrence of `major` is replaced
  let at_ (x : Expr) : Array Expr :=
    args.map fun a ↦ a.replace fun s ↦ if s == major then some x else none
  let bodyOf (j : Nat) (fields : Array Expr) : MetaM Expr := do
    let ctorName := indVal.ctors[j]!
    let majTy ← whnf (← inferType major)
    let ctorApp := mkAppN (mkAppN (mkConst ctorName majTy.getAppFn.constLevels!)
      majTy.getAppArgs) fields
    let argsC := at_ ctorApp
    let arms := argsC.extract (info.majorPos + 1) (info.majorPos + 1 + nArms)
    let catchAll := argsC[info.majorPos + 1 + nArms]!
    match info.insterestingCtors.idxOf? ctorName with
    | some k => pure (mkAppN arms[k]! fields)
    | none =>
      let hTy ← whnfR (← inferType catchAll)
      let .forallE _ hyp _ _ := hTy | throwError "sparse casesOn: unexpected catch-all {hTy}"
      let hyp' ← deltaExpand hyp (· == ``Nat.hasNotBit)
      let pf ← mkExpectedTypeHint (← mkDecideProof hyp') hyp
      pure (mkApp catchAll pf)
  translateCasesCore ctx major bodyOf (fun x ↦ pure (mkAppN e.getAppFn (at_ x))) e

/-- Whether the non-recursive definition `f` (applied in `e` to all its parameters) is compiled to
a function of its own rather than unfolded: a large body (more than `outlineSize` nodes), not an
instance, a projection, a matcher or a reducible definition. -/
partial def shouldOutline (f : Name) (e : Expr) : MetaM Bool := do
  let env ← getEnv
  let some (.defnInfo info) := env.find? f | return false
  if (← isInstance f) || (← getProjectionFnInfo? f).isSome || (← Meta.isMatcher f) then
    return false
  if (← getReducibilityStatus f) == .reducible then return false
  let arity ← forallTelescopeReducing info.type fun xs _ ↦ pure xs.size
  unless e.getAppNumArgs == arity do return false
  return info.value.approxDepth.toNat > 0 && exprSize info.value > outlineSize
where
  outlineSize : Nat := 40
  exprSize (e : Expr) : Nat := Id.run do
    let mut n := 0
    let mut stack := [e]
    while !stack.isEmpty && n ≤ outlineSize do
      match stack with
      | [] => break
      | x :: rest =>
        stack := rest
        n := n + 1
        match x with
        | .app f a => stack := f :: a :: stack
        | .lam _ t b _ | .forallE _ t b _ => stack := t :: b :: stack
        | .letE _ t v b _ => stack := t :: v :: b :: stack
        | .mdata _ b => stack := b :: stack
        | .proj _ _ b => stack := b :: stack
        | _ => pure ()
    return n

/-- Whether `f`'s unfolding mentions `f`. -/
partial def isRecursive (f : Name) : MetaM Bool := do
  let some eqn ← getUnfoldEqnFor? f | return false
  let ty := (← getConstInfo eqn).type
  return (ty.getForallBody.eq?.map fun (_, _, r) ↦ r.containsConst (· == f)).getD false

/-- Compile the recursive `f` of the call `e`: at its types and instances fixed up to its last
instance argument (its types otherwise parameters), with the first measure among the sizes of
its encoded parameters (a natural number itself) that its recursive calls decrease. -/
partial def compileOnDemand (ctx : Ctx) (f : Name) (e : Expr) : MetaM (Option CompiledFn) := do
  let recursive ← isRecursive f
  unless recursive || (← shouldOutline f e) do return none
  let info ← getConstInfo f
  let args := e.getAppArgs
  -- the static prefix: up to the last instance argument, or closed argument of a type without
  -- an encoding (a context of functions, fixed at compile time)
  let bis ← forallTelescopeReducing info.type fun xs _ ↦
    xs.mapM fun x ↦ x.fvarId!.getBinderInfo
  let mut lastStatic := 0
  for h : j in [0:args.size] do
    let a := args[j]
    let isInst := (bis[j]?.map (·.isInstImplicit)).getD false
    let typeFormer ← isTypeFormerType (← inferType a)
    -- a type (of sort `Type`) is a parameter of the compiled function (its encoding an instance
    -- hypothesis), so that one function serves every type; other type formers are fixed
    let isType := (← whnf (← inferType a)).isSort && !(← isProp a)
    if typeFormer && !isType && !a.hasFVar then lastStatic := j + 1
    let noEnc ← if a.hasFVar || typeFormer || (← isProp (← inferType a)) then pure false
      else do
      let ty ← inferType a
      if (← whnf ty).isForall then pure false
      else
        try pure (← synthInstance? (← mkAppM ``MachineEncoding #[ty])).isNone
        catch _ => pure true
    if isInst || noEnc then lastStatic := j + 1
  let static := args.extract 0 lastStatic
  if static.any (·.hasFVar) then
    -- an outlined definition whose instances mention its arguments: unfolded instead
    unless recursive do return none
    throwError "compile {f}: its types or instances are not closed"
  let term := mkAppN e.getAppFn static
  let ty ← inferType term
  let measures ← forallTelescopeReducing ty fun xs _ ↦ do
    let mut out := #[]
    for x in xs do
      if (← paramKind (← inferType x)) == .enc then
        let xty ← whnfR (← inferType x)
        let m ← if ← isDefEq xty (mkConst ``Nat) then pure x
          else if xty.isAppOf ``List then mkAppM ``List.length #[x]
          else if xty.isAppOf ``Array then mkAppM ``Array.size #[x]
          else mkAppM ``SizeOf.sizeOf #[x]
        out := out.push (← mkLambdaFVars xs m)
    return out
  -- a registered measure first
  let measures ← match (measureExt.getState (← getEnv)).find? f with
    | some mReg => do
      let m ← forallTelescopeReducing ty fun xs _ ↦ do
        mkLambdaFVars xs (← Core.betaReduce (mkAppN mReg (static ++ xs)))
      pure (#[m] ++ measures)
    | none => pure measures
  let name ← chainName f
  unless recursive do
    let idx ← nextIndex ctx.reserved
    return some (← withLCtx {} {} (compileFn name term idx none ctx.reserved))
  let mut errs : Array MessageData := #[]
  for m in measures do
    let st ← saveState
    try
      let idx ← nextIndex ctx.reserved
      return some (← withLCtx {} {} (compileFn name term idx (some m) ctx.reserved))
    catch ex =>
      st.restore
      errs := errs.push ex.toMessageData
  throwError "compile {f}: no measure its recursive calls decrease: {errs}"

/-- The code and price a run's proof states. -/
partial def parts (pf : Expr) : MetaM (Expr × Expr × Expr) := do
  let ty ← instantiateMVars (← inferType pf)
  let some (_, _, t, _, cost) := runsParts? ty | throwError "not a run: {ty}"
  return (t, cost, pf)

/-- The translations of the arguments (an encoded value, or a closure: its code, value and proof
already built), as a run of the list: the codes, the values, the price, the proof. -/
partial def translateList (ctx : Ctx) (es : List (Expr ⊕ (Expr × Expr × Expr × Expr))) :
    MetaM (Expr × Expr × Expr × Expr) := do
  match es with
  | [] =>
    let ts ← mkAppOptM ``List.nil #[mkConst ``LeanVM.Cost.Term]
    let vs ← mkAppOptM ``List.nil #[mkConst ``MachineValue]
    return (ts, vs, mkNatLit 0, ← mkAppOptM ``RunsList.nil #[ctx.P, ctx.env])
  | a :: es =>
    let (t, v, c, p) ← match a with
      | .inl e => do
        let (t, c, p) ← translate ctx e
        pure (t, ← mkAppM ``MachineEncoding.encodeValue #[e], c, p)
      | .inr r => pure r
    let (ts, vs, cs, ps) ← translateList ctx es
    let pf ← mkAppOptM ``RunsList.cons #[ctx.P, ctx.env, t, ts, v, vs, c, cs, p, ps]
    return (← mkAppM ``List.cons #[t, ts], ← mkAppM ``List.cons #[v, vs], ← mkAdd c cs, pf)

/-- The price of a compiled function at `args` (its parameters' values), `pfn i` the price of
its function parameter `i`. -/
partial def priceCall (cf : CompiledFn) (args : Array Expr) (pfn : Nat → MetaM Expr) :
    MetaM Expr := do
  let mut out := #[]
  for a in cf.priceArgs do
    match a with
    | .param i => out := out.push args[i]!
    | .pfn i => out := out.push (← pfn i)
    | .inst i => out := out.push (← synthInstance (← mkAppM ``MachineEncoding #[args[i]!]))
  return mkAppN (mkConst cf.price) out

/-- A function argument as a closure: a closure of the environment passed on, or a lambda (its
free variables captured) compiled to a function of its own. Returns the code, the value, the
price, the run's proof, the closure's price function and the hypothesis
`∀ a…, RunsApp P v [encodeValue a…] (encodeValue (f a…)) (pf a…)`. -/
partial def closureOf (ctx : Ctx) (f : Expr) (arity : Nat) :
    MetaM (Expr × Expr × Expr × Expr × Expr × Expr) := do
  -- a closure of the environment
  for h : i in [0:ctx.vals.size] do
    if let .fn g v pf hf _ := ctx.vals[i] then
      if g == f then
        let hget ← mkEqRefl (← mkAppM ``Option.some #[v])
        let (t, c, pv) ←
          parts (← mkAppOptM ``Rule.rawVar #[ctx.P, ctx.env, mkNatLit i, v, hget])
        return (t, v, c, pv, pf, hf)
  -- a lambda: lifted
  let fty ← inferType f
  forallBoundedTelescope fty arity fun ps _ ↦ do
    let body ← Core.betaReduce (mkAppN f ps)
    if ← touchesDict body then throwError "closure: {f} touches a dictionary (no closure holds one)"
    -- values bound by `let` (in the environment by value) that the lambda uses: captured, so
    -- that the lambda reads them instead of recomputing them; abstracted as parameters (the
    -- larger first, a value inside another replaced with it)
    let mut cands : Array Expr := #[]
    for en in ctx.vals do
      if let .enc x := en then
        if !x.isFVar && !x.hasLooseBVars && (← natLit? x).isNone && !cands.contains x &&
            (body.find? (· == x)).isSome then
          cands := cands.push x
    -- a partial application's data arguments are evaluated once, when the closure is made
    unless f.isLambda do
      for a in f.getAppArgs do
        if a.isFVar || a.hasLooseBVars || cands.contains a || (← natLit? a).isSome then continue
        let aty ← inferType a
        if (← isProp aty) || (← isType a) || (← whnf aty).isForall ||
            (← isClass? aty).isSome then
          continue
        let some _ ←
            (try synthInstance? (← mkAppM ``MachineEncoding #[aty]) catch _ => pure none)
          | continue
        cands := cands.push a
    -- kept when abstracting it leaves the lambda well typed (a value may occur in types)
    -- (one only inside a larger value kept is not)
    let mut used : Array Expr := #[]
    let mut rest := body
    for x in cands.qsort fun a b ↦ a.approxDepth > b.approxDepth do
      unless (rest.find? (· == x)).isSome do continue
      let ok ← withLocalDeclD `c (← inferType x) fun y ↦ do
        let b := body.replace fun s ↦ if s == x then some y else none
        isTypeCorrect (← mkLambdaFVars (#[y] ++ ps) b)
      if ok then
        used := used.push x
        rest := rest.replace fun s ↦ if s == x then some (mkConst ``Unit.unit) else none
    let letVals := used
    let letDecls ← letVals.mapIdxM fun i x ↦ do
      pure (Name.mkSimple s!"cap{i}", ← inferType x)
    withLocalDeclsDND letDecls fun ys ↦ do
    let body' := (letVals.zip ys).foldl (fun b (x, y) ↦
      b.replace fun s ↦ if s == x then some y else none) body
    -- a recursive call in a value bound by `let` is captured, not called
    if let some self := ctx.self then
      if (body'.find? fun s ↦ s.getAppFn == self.term.getAppFn).isSome then
        throwError "closure: a lambda calling the function being compiled is not supported yet"
    let fvs := (← body'.collectFVars.run {}).2.fvarIds.filter fun x ↦
      !ps.contains (.fvar x) && !ys.contains (.fvar x)
    let caps := (ctx.vals.filter fun en ↦ match en with
      | .enc x => x.isFVar && fvs.contains x.fvarId!
      | .fn g .. => g.isFVar && fvs.contains g.fvarId!) ++ letVals.map Entry.enc
    let capFvs : Array Expr := (caps.extract 0 (caps.size - letVals.size)).map (fun en ↦
      match en with
      | .enc x => x
      | .fn g .. => g) ++ ys
    for x in fvs do
      unless capFvs.contains (.fvar x) || ctx.types.contains (.fvar x) do
        throwError "closure: free variable {Expr.fvar x} of {f} is not in the environment"
    let lam ← instantiateMVars (← mkLambdaFVars (ctx.types ++ capFvs ++ ps) body')
    let nt := ctx.types.size
    let encAt := (caps.zipIdx.filterMap fun (en, j) ↦ match en with
        | .enc _ => some (nt + j)
        | .fn .. => none) ++ (Array.range ps.size).map (nt + caps.size + ·)
    -- the same lambda compiled before: reused
    let reg := compiledExt.getState (← getEnv)
    let prior := reg.foldl (fun acc _ fs ↦ acc <|> fs.find? (·.lam? == some lam)) none
    let cf ← match prior with
      | some cf => pure cf
      | none => do
        let k ← ctx.lams.modifyGet fun n ↦ (n, n + 1)
        let name := ctx.base.str s!"lam{k}"
        let idx ← nextIndex ctx.reserved
        withLCtx {} {} (compileFn name lam idx none ctx.reserved encAt)
    -- the closure: function `cf.index` with the captures' values
    let mut capArgs : Array (Expr ⊕ (Expr × Expr × Expr × Expr)) := #[]
    for en in caps do
      match en with
      | .enc x => capArgs := capArgs.push (.inl x)
      | .fn g _ _ _ arity =>
        let (t, v, c, p, _, _) ← closureOf ctx g arity
        capArgs := capArgs.push (.inr (t, v, c, p))
    let (ts, us, c, pl) ← translateList ctx capArgs.toList
    let j ← idxExpr cf.index cf.body
    let (t, cost, pf) ←
      parts (mkAppN (mkConst ``Runs.closure) #[ctx.P, ctx.env, j, ts, us, c, pl])
    let v ← mkAppM ``MachineValue.closure #[j, us]
    -- the price and the hypothesis, from the lifted function's spec
    let hInc ← ctx.premise cf.deps
    let lamArgs := ctx.types ++ (caps.map fun en ↦ match en with
      | .enc x => x
      | .fn g .. => g)
    let capPfn (i : Nat) : MetaM Expr := do
      match caps[i - nt]? with
      | some (.fn _ _ pg _ _) => pure pg
      | _ => throwError "closure: no price for parameter {i}"
    let mut specArgs := #[ctx.P, hInc]
    for ty in ctx.types do
      specArgs := specArgs ++ #[ty, ← synthInstance (← mkAppM ``MachineEncoding #[ty])]
    for en in caps do
      match en with
      | .enc x => specArgs := specArgs.push x
      | .fn g v pg hf _ => specArgs := specArgs ++ #[g, v, pg, hf]
    let nCap := mkNatLit us.listLit?.get!.2.length
    let mkFor (qs : Array Expr) : MetaM (Expr × Expr) := do
      let spec := mkAppN (mkConst cf.spec) (specArgs ++ qs)
      let pr ← priceCall cf (lamArgs ++ qs) capPfn
      let vs ← encList qs
      let w ← mkAppM ``MachineEncoding.encodeValue #[← Core.betaReduce (mkAppN f qs)]
      let spec ← mkExpectedTypeHint spec (mkAppN (mkConst ``RunsBody)
        #[ctx.P, j, ← mkAppM ``HAppend.hAppend #[us, vs], w, pr])
      let hb ← mkAppOptM ``RunsApp.of_body #[ctx.P, j, us, vs, w, pr, spec]
      return (← mkAdd pr (mkApp (mkConst ``Price.capture) nCap), hb)
    -- a parameter's type may name the earlier parameters (a dependent function)
    let (pfn, hf) ← withLocalDeclsD (← ps.mapM fun p ↦ do
        pure ((← p.fvarId!.getUserName), fun prev ↦ do
          return (← inferType p).replaceFVars (ps.extract 0 prev.size) prev)) fun qs ↦ do
      let (pr, hb) ← mkFor qs
      return (← mkLambdaFVars qs pr, ← mkLambdaFVars qs hb)
    let hfTy ← runsAppType ctx.P f v pfn fty
    return (t, v, cost, pf, pfn, ← mkExpectedTypeHint hf hfTy)

/-- A call of a compiled function: its spec at the arguments, the premise `Includes P deps`
left to the end. -/
partial def translateCall (ctx : Ctx) (cf : CompiledFn) (args : Array Expr) :
    MetaM (Expr × Expr × Expr) := do
  let mut items : Array (Expr ⊕ (Expr × Expr × Expr × Expr)) := #[]
  let mut specArgs : Array Expr := #[]
  for (a, k) in args.zip cf.params do
    match k with
    | .enc | .fixed =>
      items := items.push (.inl a)
      specArgs := specArgs.push a
    | .fn arity =>
      let (t, v, c, p, pf, hf) ← closureOf ctx a arity
      items := items.push (.inr (t, v, c, p))
      specArgs := specArgs ++ #[a, v, pf, hf]
    | .type => specArgs := specArgs ++ #[a, ← synthInstance (← mkAppM ``MachineEncoding #[a])]
    | .proof => specArgs := specArgs.push a
    | .dict => throwError "translate: a call of {cf.head} outside a function of a dictionary"
  let (_, _, _, pl) ← translateList ctx items.toList
  let hInc ← ctx.premise cf.deps
  let spec := mkAppN (mkConst cf.spec) (#[ctx.P, hInc] ++ specArgs)
  parts (← mkAppM ``Rule.call #[pl, spec])

/-- A call of a compiled function of a dictionary: the arguments threading it, ending with the
one passed, then its spec. -/
partial def translateCallS (ctx : Ctx) (cf : CompiledFn) (args : Array Expr) :
    MetaM (Expr × Expr × Expr × Expr) := do
  let mut items : Array (Expr ⊕ (Expr × Expr × Expr × Expr)) := #[]
  let mut specArgs : Array Expr := #[]
  let mut dArg : Option Expr := none
  for (a, k) in args.zip cf.params do
    match k with
    | .enc | .fixed | .dict =>
      items := items.push (.inl a)
      specArgs := specArgs.push a
      if k == .dict then dArg := some a
    | .fn arity =>
      let (t, v, c, p, pf, hf) ← closureOf ctx a arity
      items := items.push (.inr (t, v, c, p))
      specArgs := specArgs ++ #[a, v, pf, hf]
    | .type => specArgs := specArgs ++ #[a, ← synthInstance (← mkAppM ``MachineEncoding #[a])]
    | .proof => specArgs := specArgs.push a
  let (_, _, _, pl, d₁) ← translateListS ctx items.toList
  let some da := dArg | throwError "translateCallS: {cf.head} takes no dictionary"
  unless ← sameDict d₁ da do
    throwError "translate: the call of {mkConst cf.head} is not on the current dictionary {d₁}"
  let hInc ← ctx.premise cf.deps
  let spec := mkAppN (mkConst cf.spec) (#[ctx.P, hInc] ++ specArgs)
  partsS (← mkAppM ``RunsS.call #[pl, spec])

/-- `translateList` threading the dictionary: the codes, the values, the price, the proof, and
the dictionary after. -/
partial def translateListS (ctx : Ctx) (es : List (Expr ⊕ (Expr × Expr × Expr × Expr))) :
    MetaM (Expr × Expr × Expr × Expr × Expr) := do
  let some d := ctx.dict | throwError "translateListS: no dictionary"
  match es with
  | [] =>
    let ts ← mkAppOptM ``List.nil #[mkConst ``LeanVM.Cost.Term]
    let vs ← mkAppOptM ``List.nil #[mkConst ``MachineValue]
    return (ts, vs, mkNatLit 0, ← mkAppOptM ``RunsListS.nil #[ctx.P, ctx.env, d], d)
  | a :: es =>
    let (t, v, c, p, d₁) ← match a with
      | .inl e => do
        let (t, c, p, d₁) ← translateS ctx e
        pure (t, ← mkAppM ``MachineEncoding.encodeValue #[e], c, p, d₁)
      | .inr (t, v, c, p) =>
        pure (t, v, c, ← mkAppOptM ``Runs.toS #[ctx.P, ctx.env, d, none, none, none, p], d)
    let (ts, vs, cs, ps, d₂) ← translateListS { ctx with dict := some d₁ } es
    let pf ← mkAppOptM ``RunsListS.cons
      #[ctx.P, ctx.env, d, d₁, d₂, t, ts, v, vs, c, cs, p, ps]
    return (← mkAppM ``List.cons #[t, ts], ← mkAppM ``List.cons #[v, vs], ← mkAdd c cs, pf, d₂)

/-- A recursive call: the induction hypothesis at the arguments, the decrease by a tactic, the
price `if m y < m x then pr y else 0` (the guard true here). The function arguments must be the
function's own. In a function of a dictionary, the arguments thread it, ending with the one
passed; the last component is the dictionary after. -/
partial def translateSelfCall (ctx : Ctx) (self : SelfInfo) (e : Expr) :
    MetaM (Expr × Expr × Expr × Option Expr) := do
  let args := e.getAppArgs.extract self.term.getAppNumArgs e.getAppNumArgs
  let mut items : Array (Expr ⊕ (Expr × Expr × Expr × Expr)) := #[]
  let mut encArgs : Array Expr := #[]
  let mut dArg : Option Expr := none
  for ((a, x), k) in (args.zip self.args).zip self.kinds do
    match k with
    | .enc | .dict =>
      items := items.push (.inl a)
      encArgs := encArgs.push a
      if k == .dict then dArg := some a
    | .fn arity =>
      unless a == x do throwError "a recursive call changes the function argument {x}"
      let (t, v, c, p, _, _) ← closureOf ctx a arity
      items := items.push (.inr (t, v, c, p))
    | .type =>
      unless a == x do throwError "a recursive call changes the type argument {x}"
    | .proof => throwError "a recursive function with a proof parameter {x}: not supported"
    | .fixed =>
      unless a == x do throwError "a recursive call changes the fixed argument {x}"
      items := items.push (.inl a)
  let y ← mkTuple encArgs
  let dec ← cleanTuples
    (← mkAppM ``LT.lt #[self.measure.beta #[y], self.measure.beta #[self.x]])
  let decPf ← proveByTactic dec
  let pr := mkApp self.price y
  let inst ← synthInstance (mkApp (mkConst ``Decidable) dec)
  let guarded := mkAppN (mkConst ``ite [1]) #[mkConst ``Nat, dec, inst, pr, mkNatLit 0]
  let hif := mkAppN (mkConst ``if_pos [1]) #[dec, inst, decPf, mkConst ``Nat, pr, mkNatLit 0]
  let ihY := mkAppN self.ih #[y, decPf]
  -- the body's run at the guarded price
  let guard (ofEq : Name) (judg : Name) (n : Nat) : MetaM Expr := do
    let hb ← mkAppM ofEq #[ihY, ← mkEqSymm hif]
    let hbTy ← inferType hb
    unless hbTy.isAppOfArity judg n do throwError "not a body's run: {hbTy}"
    mkExpectedTypeHint hb
      (← cleanTuples (mkAppN (mkConst judg) ((hbTy.getAppArgs.extract 0 (n - 1)).push guarded)))
  match dArg with
  | none =>
    let (_, _, _, pl) ← translateList ctx items.toList
    let (t, c, p) ← parts (← mkAppM ``Rule.call #[pl, ← guard ``RunsBody.of_eq ``RunsBody 5])
    return (t, c, p, none)
  | some da =>
    let (_, _, _, pl, d₁) ← translateListS ctx items.toList
    unless ← sameDict d₁ da do
      throwError "translate: {e} is not on the current dictionary {d₁}"
    let (t, c, p, d') ←
      partsS (← mkAppM ``RunsS.call #[pl, ← guard ``RunsBodyS.of_eq ``RunsBodyS 7])
    return (t, c, p, some d')

/-- The rule `rule` applied to `e`, if its conclusion's value unifies with `encodeValue e` and its
premises are solved. -/
partial def tryRule (ctx : Ctx) (rule : Name) (e : Expr) :
    MetaM (Option (Expr × Expr × Expr)) := do
  let s ← saveState
  let info ← getConstInfo rule
  let lvls ← info.levelParams.mapM fun _ ↦ mkFreshLevelMVar
  let ty := info.type.instantiateLevelParams info.levelParams lvls
  -- not reducing: a run is a `∀` of its own
  let (args, _, concl) ← forallMetaTelescope ty
  let some (P, env, t, v, c) := runsParts? concl | throwError "rule {rule} does not conclude a run"
  let target ← mkAppM ``MachineEncoding.encodeValue #[e]
  unless (← isDefEq P ctx.P) && (← isDefEq env ctx.env) && (← matchValue v target) do
    s.restore
    return none
  -- instances whose class is known now, before the premises read them
  for a in args do
    unless (← a.mvarId!.isAssigned) do
      let aty ← instantiateMVars (← inferType a)
      if !aty.hasMVar && (← isClass? aty).isSome then
        a.mvarId!.assign (← synthInstance aty)
  for a in args do
    if (← a.mvarId!.isAssigned) then continue
    let aty ← instantiateMVars (← inferType a)
    if (← isProp aty) then
      unless ← solvePremise ctx a.mvarId! aty do
        s.restore
        return none
  for a in args do
    unless (← a.mvarId!.isAssigned) do
      let aty ← instantiateMVars (← inferType a)
      if (← isClass? aty).isSome then
        a.mvarId!.assign (← synthInstance aty)
  let pf ← instantiateMVars (mkAppN (mkConst rule lvls) args)
  let t ← instantiateMVars t
  let c ← instantiateMVars c
  -- the callees' `Includes` premises stay open until the end; nothing else may
  if t.hasMVar || c.hasMVar then
    s.restore
    throwError "translate: rule {rule} left the code or the price open: {t}, {c}"
  return some (t, c, pf)

/-- The context of a premise's environment `env`: the context's, with values in front. -/
partial def premiseCtx (ctx : Ctx) (env : Expr) : MetaM Ctx := do
  let mut ctx' := ctx
  let mut e ← instantiateMVars env
  let mut front : Array Expr := #[]
  let base ← instantiateMVars ctx.env
  while e.isAppOfArity ``List.cons 3 do
    if e == base then break
    let hd := e.appFn!.appArg!
    match encArg? hd with
    | some y => front := front.push y
    | none => throwError "an environment entry is not an encoding: {hd}"
    e := e.appArg!
  for y in front.reverse do
    ctx' ← ctx'.push y
  return ctx'

/-- A premise of a rule: a run (under binders and hypotheses), solved by translating its value;
anything else by `rfl`. -/
partial def solvePremise (ctx : Ctx) (g : MVarId) (ty : Expr) : MetaM Bool := do
  forallTelescope ty fun xs body ↦ do
    if let some (_, env, d₀, t, v, d₁, c) := runsSParts? body then
      let some x := encArg? v | throwError "a premise's value is not an encoding: {v}"
      let ctx' ← premiseCtx ctx env
      let (t', c', p', d') ← translateS { ctx' with dict := some (← instantiateMVars d₀) }
        (← instantiateMVars x)
      if t'.hasFVar then throwError "translate: code depends on a bound variable: {t'}"
      unless ← isDefEq t t' do throwError "premise: code mismatch {t} vs {t'}"
      unless ← isDefEq c c' do throwError "premise: price mismatch {c} vs {c'}"
      unless ← sameDict d₁ d' do return false
      g.assign (← mkLambdaFVars xs p')
      return true
    match runsParts? body with
    | some (_, env, t, v, c) =>
      let some x := encArg? v | throwError "a premise's value is not an encoding: {v}"
      let ctx' ← premiseCtx ctx env
      let (t', c', p') ← translate ctx' (← instantiateMVars x)
      if t'.hasFVar then throwError "translate: code depends on a bound variable: {t'}"
      unless ← isDefEq t t' do throwError "premise: code mismatch {t} vs {t'}"
      unless ← isDefEq c c' do throwError "premise: price mismatch {c} vs {c'}"
      g.assign (← mkLambdaFVars xs p')
      return true
    | none =>
      let some (_, a, _) := body.eq? | return false
      try
        g.assign (← mkLambdaFVars xs (← mkEqRefl a))
        return true
      catch _ => return false

/-- `translateS` in a function of a dictionary, `translate` otherwise (no dictionary after). -/
partial def translateM (ctx : Ctx) (e : Expr) : MetaM (Expr × Expr × Expr × Option Expr) := do
  if ctx.dict.isSome then
    let (t, c, p, d') ← translateS ctx e
    return (t, c, p, some d')
  let (t, c, p) ← translate ctx e
  return (t, c, p, none)

/-- **The translation threading the dictionary**, in a function of a dictionary: code, price, a
proof of `RunsS P env d t (encodeValue e) d' c` from the context's dictionary `d`, and `d'`. A value
of the environment, or one that does not touch a dictionary, by `translate` (`Runs.toS`); a `let`,
a call of a function of a dictionary, a match, a rule of `rulesS`, a definition taking a
dictionary (compiled or unfolded) threading it; any other expression with a part that touches it
(`hoistable?`) with that part bound first. -/
partial def translateS (ctx : Ctx) (e : Expr) : MetaM (Expr × Expr × Expr × Expr) := do
  let some d := ctx.dict | throwError "translateS: no dictionary"
  let e := (← instantiateMVars e).consumeMData.headBeta
  if ctx.holds e || !(← touchesDict e) then
    let (t, c, p) ← translate ctx e
    return (t, c, ← mkAppOptM ``Runs.toS #[ctx.P, ctx.env, d, none, none, none, p], d)
  -- the run stated at `e` (definitionally equal)
  let restate (r : Expr × Expr × Expr × Expr) : MetaM (Expr × Expr × Expr × Expr) := do
    let (t, c, p, d') := r
    return (t, c, ← mkExpectedTypeHint p (mkAppN (mkConst ``RunsS)
      #[ctx.P, ctx.env, d, t, ← mkAppM ``MachineEncoding.encodeValue #[e], d', c]), d')
  -- `let`: the value, then the body with the value in front
  if let .letE _ ty v b _ := e then
    if (← whnf ty).isForall || (← isProp ty) || (← isType v) || (← isClass? ty).isSome then
      return ← restate (← translateS ctx (b.instantiate1 v))
    return ← bindS ctx v (b.instantiate1 v) e
  -- a call of the function being compiled, or of a compiled function of a dictionary
  if let some self := ctx.self then
    if e.getAppFn == self.term.getAppFn &&
        e.getAppNumArgs == self.term.getAppNumArgs + self.args.size then
      if let (t, c, p, some d') ← translateSelfCall ctx self e then return (t, c, p, d')
  let inlined ← givenSelfLambda ctx e
  if let some (cf, args) ← findCompiled? e then
    if cf.params.contains .dict && !inlined then return ← translateCallS ctx cf args
  if let .const f _ := e.getAppFn then
    let env ← getEnv
    if ← Meta.isMatcher f then
      if let some e' ← delta? e (· == f) then
        return ← restate (← translateS ctx (← Core.betaReduce e'))
    if isCasesOnRecursor env f then
      if let some (t, c, p, some d') ← translateCases ctx f e then return (t, c, p, d')
    if isSparseCasesOn env f then
      if let some (t, c, p, some d') ← translateSparse ctx f e then return (t, c, p, d')
    -- `Nat.casesOn` runs its scrutinee's code twice: one touching the dictionary bound first
    if f == ``Nat.casesOn && e.getAppNumArgs ≥ 2 then
      let n := e.getArg! 1
      if !n.hasLooseBVars && !ctx.holds n && (← touchesDict n) then return ← bindS ctx n e e
    let pair := (← dictOf? e).any (· != e)
    for (key, rule, ruleP) in rulesS do
      if key == f then
        if let some r ← tryRuleS ctx (if pair then ruleP else rule) e then return r
    if f == ``Dict.get || f == ``Dict.set then
      -- the dictionary read or written computed here: bound first
      if let some s ← hoistable? ctx e false then return ← bindS ctx s e e
      throwError "translate: {e} is not on the current dictionary {d}"
    -- a definition taking a dictionary: compiled (recursive or large), or unfolded
    if ← takesDict e then
      if !inlined && (← compileOnDemand ctx f e).isSome then
        if let some (cf, args) ← findCompiled? e then return ← translateCallS ctx cf args
      if let some e' ← unfoldApp? e then
        return ← restate (← translateS ctx (← unfoldMatchers e'.headBeta))
  -- a part touching the dictionary, bound first
  if let some s ← hoistable? ctx e false then return ← bindS ctx s e e
  let (t, c, p) ← translate ctx e
  return (t, c, ← mkAppOptM ``Runs.toS #[ctx.P, ctx.env, d, none, none, none, p], d)

/-- `s`, then `body` with `s`'s value in front of the environment, stated at `e` (definitionally
`body`): a `let`, or a part of an expression bound before it. -/
partial def bindS (ctx : Ctx) (s body e : Expr) : MetaM (Expr × Expr × Expr × Expr) := do
  let (_, _, ps, d₁) ← translateS ctx s
  let ctx' := { (← ctx.push s) with dict := some d₁ }
  let (tb, cb, pb, d₂) ← translateS ctx' body
  if tb.hasFVar then throwError "translate: the code of a `let` body depends on its variable"
  let pb ← mkExpectedTypeHint pb (mkAppN (mkConst ``RunsS)
    #[ctx.P, ctx'.env, d₁, tb, ← mkAppM ``MachineEncoding.encodeValue #[e], d₂, cb])
  partsS (← mkAppM ``RunsS.letIn #[ps, pb])

/-- The first part of `e` (`e` itself if `here`) to bind before it: closed, touching a dictionary,
and a read, a write or a call (taking a dictionary), a match or a `let`; the outermost first, then
left to right, none in a value of the environment. -/
partial def hoistable? (ctx : Ctx) (e : Expr) (here : Bool) : MetaM (Option Expr) := do
  if ctx.holds e then return none
  if !e.hasLooseBVars then
    if ← isProof e then return none
  if here && !e.hasLooseBVars && (← touchesDict e) then
    if e.isLet || (← isBranch e) || (e.isApp && (← takesDict e)) then return some e
  match e with
  | .app .. =>
    for a in e.getAppArgs do
      if let some s ← hoistable? ctx a true then return some s
    return none
  | .lam _ _ b _ | .forallE _ _ b _ | .mdata _ b | .proj _ _ b => hoistable? ctx b true
  | .letE _ _ v b _ => return (← hoistable? ctx v true) <|> (← hoistable? ctx b true)
  | _ => return none

/-- The code, price, proof and final dictionary of a run threading the dictionary. -/
partial def partsS (pf : Expr) : MetaM (Expr × Expr × Expr × Expr) := do
  let ty ← instantiateMVars (← inferType pf)
  let some (_, _, _, t, _, d', c) := runsSParts? ty | throwError "not a run: {ty}"
  return (t, c, pf, d')

/-- `tryRule` for a rule threading the dictionary: its conclusion's first dictionary the
context's, each premise translated from the dictionary the previous one left (a stale dictionary
does not unify). -/
partial def tryRuleS (ctx : Ctx) (rule : Name) (e : Expr) :
    MetaM (Option (Expr × Expr × Expr × Expr)) := do
  let some d := ctx.dict | return none
  let s ← saveState
  let info ← getConstInfo rule
  let lvls ← info.levelParams.mapM fun _ ↦ mkFreshLevelMVar
  let (args, _, concl) ←
    forallMetaTelescope (info.type.instantiateLevelParams info.levelParams lvls)
  let some (P, env, d₀, _, v, _, _) := runsSParts? concl | return none
  let target ← mkAppM ``MachineEncoding.encodeValue #[e]
  unless (← isDefEq P ctx.P) && (← isDefEq env ctx.env) &&
      (← sameDict d₀ d) && (← matchValue v target) do
    s.restore
    return none
  for a in args do
    unless (← a.mvarId!.isAssigned) do
      let aty ← instantiateMVars (← inferType a)
      if !aty.hasMVar && (← isClass? aty).isSome then
        a.mvarId!.assign (← synthInstance aty)
  for a in args do
    if (← a.mvarId!.isAssigned) then continue
    let aty ← instantiateMVars (← inferType a)
    if (← isProp aty) then
      unless ← solvePremise ctx a.mvarId! aty do
        s.restore
        return none
  for a in args do
    unless (← a.mvarId!.isAssigned) do
      let aty ← instantiateMVars (← inferType a)
      if (← isClass? aty).isSome then
        a.mvarId!.assign (← synthInstance aty)
  let pf ← instantiateMVars (mkAppN (mkConst rule lvls) args)
  let (t, c, pf, d') ← partsS pf
  if t.hasMVar || c.hasMVar || d'.hasMVar then
    s.restore
    throwError "translate: rule {rule} left the code, the price or the dictionary open"
  -- branches leaving the same dictionary: that dictionary
  if d'.isAppOfArity ``ite 5 && d'.getArg! 3 == d'.getArg! 4 then
    let a := d'.getArg! 3
    let h ← mkAppOptM ``ite_self #[none, d'.getArg! 1, d'.getArg! 2, a]
    return some (t, c, ← mkAppM ``RunsS.of_dict #[pf, h], a)
  if d'.isAppOfArity ``Nat.casesOn 4 then
    if let .lam _ _ b _ := d'.getArg! 3 then
      if !b.hasLooseBVars && b == d'.getArg! 2 then
        return some (t, c, ← mkAppM ``RunsS.of_dict #[pf,
          ← mkAppM ``natCasesOn_self #[d'.getArg! 1, b]], b)
  if d'.isAppOfArity ``dite 5 then
    if let (.lam _ _ a _, .lam _ _ b _) := (d'.getArg! 3, d'.getArg! 4) then
      if !a.hasLooseBVars && a == b then
        let h ← mkAppOptM ``dite_self #[d'.getArg! 1, d'.getArg! 2, a]
        return some (t, c, ← mkAppM ``RunsS.of_dict #[pf, h], a)
  if d'.isAppOfArity ``cond 4 && d'.getArg! 2 == d'.getArg! 3 then
    let a := d'.getArg! 2
    let h ← mkAppOptM ``Bool.cond_self #[none, d'.getArg! 1, a]
    return some (t, c, ← mkAppM ``RunsS.of_dict #[pf, h], a)
  return some (t, c, pf, d')

/-- **Compile** the function `term` (closed) to the body of function `idx`: add `name.costIdx`,
`name.costBody`, `name.costDeps` (exposed: usable without `import all`), `name.price`,
`name.price_eq`, the branch equations `name.price_<constructor>` (`branchEqs`) and `name.costSpec`,
and register it. A recursive term needs `measure?`, a function of its encoded parameters (as a
tuple) that its recursive calls decrease. The parameters at `encAt` (a lifted lambda's encoded
captures and its own parameters, passed as values) are encoded, functions included. -/
partial def compileFn (name : Name) (term : Expr) (idx : Nat) (measure? : Option Expr)
    (reserved : Array Nat := #[]) (encAt : Array Nat := #[]) : MetaM CompiledFn := do
  let term ← instantiateMVars term
  let ty ← inferType term
  forallTelescopeReducing ty fun xs _ ↦ do
  withLocalDeclD `P (mkConst ``MachineProgram) fun P ↦ do
    let kinds0 ← xs.mapIdxM fun i x ↦ do
      let k ← paramKind (← inferType x)
      if encAt.contains i then
        if let .fn _ := k then return ParamKind.enc
      return k
    -- an encoded parameter a later parameter's type mentions stays fixed in recursive calls
    let kinds ← (xs.zip kinds0).mapIdxM fun i (x, k) ↦ do
      if k != .enc then return k
      let later := xs.extract (i + 1) xs.size
      if ← later.anyM fun y ↦ do return (← inferType y).containsFVar x.fvarId! then
        return ParamKind.fixed
      return k
    let fnInfo := (xs.zip kinds).filterMap fun (x, k) ↦ match k with
      | .fn _ => some x
      | _ => none
    let typeXs := (xs.zip kinds).filterMap fun (x, k) ↦ if k == .type then some x else none
    withEncInsts typeXs #[] fun insts ↦ do
    withFnHyps P fnInfo #[] fun fnHyps ↦ do
    let pending ← IO.mkRef #[]
    let lams ← IO.mkRef 0
    let lhs ← Core.betaReduce (mkAppN term xs)
    let (rhs, eqPf) ← if term.isLambda then
        -- a lifted lambda: its body as it is
        let r' ← unfoldMatchers lhs
        pure (r', ← mkExpectedTypeHint (← mkEqRefl lhs) (← mkEq lhs r'))
      else
        let head := lhs.getAppFn
        let some headName := head.constName? | throwError "compile: {lhs} has no head constant"
        let lvls := head.constLevels!
        match ← getUnfoldEqnFor? headName with
        | some eqn =>
          let pf := mkAppN (mkConst eqn lvls) lhs.getAppArgs
          let some (_, l, r) := (← inferType pf).eq? | throwError "{eqn} is not an equation"
          let r' ← unfoldMatchers r
          pure (r', ← mkExpectedTypeHint pf (← mkEq l r'))
        | none =>
          let some r ← delta? lhs (· == headName) | throwError "cannot unfold {headName}"
          let r' ← unfoldMatchers r.headBeta
          pure (r', ← mkExpectedTypeHint (← mkEqRefl lhs) (← mkEq lhs r'))
    let idxName := name.str "costIdx"
    addExposedDef idxName (mkConst ``Nat) (mkNatLit idx)
    let idxE := mkConst idxName
    let env0 ← mkAppOptM ``List.nil #[mkConst ``MachineValue]
    let mut ctx : Ctx := { P := P, env := env0, vals := #[], pending := pending, base := name,
                           lams := lams, reserved := reserved.push idx, types := typeXs,
                           baseLCtx := ← getLCtx, baseInsts := ← getLocalInstances }
    for (x, k) in (xs.zip kinds).reverse do
      match k with
      | .enc | .fixed => ctx ← ctx.push x
      | .fn arity =>
        let some (_, v, pf, hf) := fnHyps.find? (·.1 == x) | throwError "no closure for {x}"
        ctx ← ctx.pushFn x v pf hf arity
      | .dict => ctx := { ← ctx.pushDict x with dict := some x }
      | .type | .proof => pure ()
    -- the parameters recursive calls change: the encoded ones and the dictionary
    let encXs := (xs.zip kinds).filterMap fun (x, k) ↦
      if k == .enc || k == .dict then some x else none
    let dictXs := (xs.zip kinds).filterMap fun (x, k) ↦ if k == .dict then some x else none
    if dictXs.size > 1 then throwError "compile {name}: more than one dictionary"
    let tupleTy ← mkTupleType (← encXs.mapM fun x ↦ inferType x)
    -- the environment and the value as functions of the tuple of the encoded parameters
    let argsF ← withLocalDeclD `y tupleTy fun y ↦ do
      let comps ← tupleComponents y encXs.size
      let mut l ← mkAppOptM ``List.nil #[mkConst ``MachineValue]
      let mut j := encXs.size
      for (x, k) in (xs.zip kinds).reverse do
        match k with
        | .enc =>
          j := j - 1
          l ← mkAppM ``List.cons #[← mkAppM ``MachineEncoding.encodeValue #[comps[j]!], l]
        | .fixed => l ← mkAppM ``List.cons #[← mkAppM ``MachineEncoding.encodeValue #[x], l]
        | .fn _ =>
          let some (_, v, _, _) := fnHyps.find? (·.1 == x) | throwError "no closure for {x}"
          l ← mkAppM ``List.cons #[v, l]
        | .dict =>
          j := j - 1
          l ← mkAppM ``List.cons #[mkConst ``dictToken, l]
        | .type | .proof => pure ()
      mkLambdaFVars #[y] l
    -- every parameter, the encoded ones and the dictionary from the tuple `y`
    let argsAt (y : Expr) : MetaM (Array Expr) := do
      let comps ← tupleComponents y encXs.size
      let mut j := 0
      let mut args := #[]
      for (x, k) in xs.zip kinds do
        if k == .enc || k == .dict then
          args := args.push comps[j]!
          j := j + 1
        else args := args.push x
      return args
    let valF ← withLocalDeclD `y tupleTy fun y ↦ do
      mkLambdaFVars #[y] (← mkAppM ``MachineEncoding.encodeValue
        #[← Core.betaReduce (mkAppN term (← argsAt y))])
    -- the dictionary after a run whose result is `v`, `d` before: `v`'s own, or `d`
    let dictAfter (d v : Expr) : MetaM Expr := return (← dictOf? v).getD d
    -- in a function of a dictionary, the dictionaries before and after as functions of `y`
    let dictsF ← dictXs[0]?.mapM fun dx ↦ do
      let j := encXs.idxOf dx
      let dF ← withLocalDeclD `y tupleTy fun y ↦ do
        mkLambdaFVars #[y] (← tupleComponents y encXs.size)[j]!
      let outF ← withLocalDeclD `y tupleTy fun y ↦ do
        let args ← argsAt y
        mkLambdaFVars #[y] (← dictAfter args[xs.idxOf dx]! (← Core.betaReduce (mkAppN term args)))
      return (dF, outF)
    -- the run of function `idx` at `y` (its arguments' tuple) at price `pr`
    let bodyRun (y pr : Expr) : MetaM Expr := do
      let args ← Core.betaReduce (argsF.beta #[y])
      return match dictsF with
        | some (dF, outF) => mkAppN (mkConst ``RunsBodyS)
          #[P, idxE, dF.beta #[y], args, valF.beta #[y], outF.beta #[y], pr]
        | none => mkAppN (mkConst ``RunsBody) #[P, idxE, args, valF.beta #[y], pr]
    let x ← mkTuple encXs
    let mf? ← measure?.mapM fun m ↦ withLocalDeclD `y tupleTy fun y ↦ do
      mkLambdaFVars #[y] (← Core.betaReduce (m.beta (← argsAt y)))
    -- the price's binders: each parameter, a function's price after it, a type's encoding if
    -- the price mentions it
    let priceBinders (body : Expr) : MetaM (Array Expr × Array PriceArg) := do
      let mut bs := #[]
      let mut pa := #[]
      for (x, k) in xs.zip kinds, i in [0:xs.size] do
        match k with
        | .fn _ =>
          let some (_, _, pf, _) := fnHyps.find? (·.1 == x) | throwError "no closure for {x}"
          bs := bs ++ #[x, pf]
          pa := pa ++ #[.param i, .pfn i]
        | .type =>
          bs := bs.push x
          pa := pa.push (.param i)
          let some (_, inst) := insts.find? (·.1 == x) | throwError "no instance for {x}"
          if body.containsFVar inst.fvarId! then
            bs := bs.push inst
            pa := pa.push (.inst i)
        | _ =>
          bs := bs.push x
          pa := pa.push (.param i)
      return (bs, pa)
    let priceName := name.str "price"
    -- the run of the body, under the induction hypothesis when recursive (its price `pr`)
    let body (ih? : Option (Expr × Expr)) :
        MetaM (Expr × Expr × Expr × Array (Nat × Name) × Option Expr) := do
      let ctx := match ih?, mf? with
        | some (pr, ih), some mf =>
          { ctx with self := some { term, ih, measure := mf, price := pr, x, args := xs, kinds } }
        | _, _ => ctx
      trace[ram.compile] "compile {name} start"
      let (t, c, pf, d'?) ← translateM ctx rhs
      -- the dictionary after: the result's, or the one before
      if let (some d, some d') := (ctx.dict, d'?) then
        let want ← dictAfter d rhs
        unless ← sameDict d' want do
          throwError "compile {name}: the dictionary after the body is {d'}, not {want} (a \
            stale dictionary, or a change the result does not hold)"
      let t ← instantiateMVars t
      if t.hasFVar || t.hasMVar then throwError "the code is not closed: {t}"
      let bodyName := name.str "costBody"
      addExposedDef bodyName (mkConst ``LeanVM.Cost.Term) t
      let deps := mergeDeps (idx, bodyName) ((← pending.get).map (·.2))
      let depsE ← depsExpr deps
      let depsTy ← mkAppM ``List #[← mkAppM ``Prod #[mkConst ``Nat, mkConst ``LeanVM.Cost.Term]]
      addExposedDef (name.str "costDeps") depsTy depsE
      -- the body's run, from `hP : Includes P deps`
      let hb ← withLocalDeclD `hP (mkAppN (mkConst ``Includes) #[P, depsE]) fun hP ↦ do
        solvePending (← pending.get) P hP depsE
        let mem ← memProof (← mkAppM ``Prod.mk #[idxE, mkConst bodyName]) depsE
        let hget ← mkAppM ``Includes.get #[hP, mem]
        let motive ← withLocalDeclD `z (← inferType lhs) fun z ↦ do
          let v ← mkAppM ``MachineEncoding.encodeValue #[z]
          let run ← match ctx.dict with
            | some d => do
              pure (mkAppN (mkConst ``RunsS) #[P, ctx.env, d, mkConst bodyName, v,
                ← dictAfter d z, c])
            | none => pure (mkAppN (mkConst ``Runs) #[P, ctx.env, mkConst bodyName, v, c])
          mkLambdaFVars #[z] run
        let pf' ← mkEqMPR (← mkCongrArg motive eqPf) pf
        let intro := if d'?.isSome then ``RunsBodyS.intro else ``RunsBody.intro
        mkLambdaFVars #[hP] (← mkAppM intro #[hget, pf'])
      let total ← mkAdd (← instantiateMVars c) (mkConst ``Price.body)
      return (hb, total, mkConst (name.str "costDeps"), deps, d'?)
    -- the spec's binders: `P`, `hP`, each parameter (a function with its closure, price and
    -- hypothesis, a type with its encoding)
    let specBinders (hP : Expr) : MetaM (Array Expr) := do
      let mut bs := #[P, hP]
      for (x, k) in xs.zip kinds do
        match k with
        | .enc | .fixed | .proof | .dict => bs := bs.push x
        | .fn _ =>
          let some (_, v, pf, hf) := fnHyps.find? (·.1 == x) | throwError "no closure for {x}"
          bs := bs ++ #[x, v, pf, hf]
        | .type =>
          let some (_, inst) := insts.find? (·.1 == x) | throwError "no instance for {x}"
          bs := bs ++ #[x, inst]
      return bs
    let finishSpec (specTy specVal : Expr) : MetaM Unit := do
      addDecl <| .thmDecl
        { name := name.str "costSpec", levelParams := [], type := ← instantiateMVars specTy,
          value := ← instantiateMVars specVal }
    let (pa, deps) ← match mf? with
      | none =>
        let (hb, total, depsC, deps, d'?) ← body none
        let r ← foldPrice total
        let (bs, pa) ← priceBinders r.expr
        let pty ← mkForallFVars bs (mkConst ``Nat)
        let pval ← mkLambdaFVars bs r.expr
        if pval.hasFVar then throwError "the price depends on more than the arguments: {pval}"
        addPriceDef priceName pty pval
        let priceX := mkAppN (mkConst priceName) bs
        -- the recurrence: the definition itself
        let eqTy ← mkForallFVars bs (← mkEq priceX r.expr)
        addDecl <| .thmDecl
          { name := name.str "price_eq", levelParams := [], type := ← instantiateMVars eqTy,
            value := ← mkLambdaFVars bs (← mkEqRefl priceX) }
        tryBranchEqs name bs encXs priceX r.expr (mkAppN (mkConst (name.str "price_eq")) bs)
        withLocalDeclD `hP (mkAppN (mkConst ``Includes) #[P, depsC]) fun hP ↦ do
          let bs' ← specBinders hP
          let run := hb.beta #[hP]
          let hc ← mkExpectedTypeHint (← foldProof total r) (← mkEq total priceX)
          let v ← mkAppM ``MachineEncoding.encodeValue #[lhs]
          let (specBody, ofEq) ← match d'?, dictXs[0]? with
            | some _, some d =>
              pure (mkAppN (mkConst ``RunsBodyS) #[P, idxE, d, ctx.env, v, ← dictAfter d lhs,
                priceX], ``RunsBodyS.of_eq)
            | _, _ => pure (mkAppN (mkConst ``RunsBody) #[P, idxE, ctx.env, v, priceX],
                ``RunsBody.of_eq)
          finishSpec (← mkForallFVars bs' specBody)
            (← mkLambdaFVars bs' (← mkExpectedTypeHint (← mkAppM ofEq #[run, hc]) specBody))
        pure (pa, deps)
      | some mf =>
        -- the run under `pr`, `ih`
        let ihTy (pr : Expr) : MetaM Expr := withLocalDeclD `y tupleTy fun y ↦ do
          let lt ← mkAppM ``LT.lt #[mf.beta #[y], mf.beta #[x]]
          mkForallFVars #[y] (← mkArrow lt (← bodyRun y (pr.beta #[y])))
        withLocalDeclD `pr (← mkArrow tupleTy (mkConst ``Nat)) fun pr ↦ do
        withLocalDeclD `ih (← ihTy pr) fun ih ↦ do
        let (hb, total, depsC, deps, _) ← body (some (pr, ih))
        let r ← foldPrice total
        let (bs, pa) ← priceBinders r.expr
        let outer := bs.filter fun b ↦ !encXs.contains b
        -- `F y pr' := price[x := y, pr z := if h : m z < m y then pr' z h else 0]`
        let wf ← mkAppOptM ``WellFoundedRelation.wf #[none, ← mkAppM ``invImage #[mf.eta,
          mkConst ``Nat.lt_wfRel]]
        -- well-founded through `Classical.choice`: the kernel never unfolds the recursion, so it
        -- never computes a price (a closed call's, when it checks a caller's equations)
        let wf ← mkAppM ``Classical.choice #[← mkAppM ``Nonempty.intro #[wf]]
        let rel := (← inferType wf).appArg!
        let F ← withLocalDeclD `y tupleTy fun y ↦ do
          let comps ← tupleComponents y encXs.size
          let prTy ← withLocalDeclD `z tupleTy fun z ↦ do
            mkForallFVars #[z] (← mkArrow (mkApp2 rel z y) (mkConst ``Nat))
          withLocalDeclD `pr prTy fun pr' ↦ do
            let e := (r.expr.replaceFVars encXs comps).replace fun s ↦
              if s.isAppOfArity ``ite 5 && (s.getArg! 3).isApp && (s.getArg! 3).appFn! == pr then
                let a := s.getAppArgs
                some (mkAppN (mkConst ``dite [1]) #[a[0]!, a[1]!, a[2]!,
                  .lam `h a[1]! (mkApp2 pr' (a[3]!.appArg!.liftLooseBVars 0 1) (.bvar 0)) .default,
                  .lam `h (mkNot a[1]!) a[4]! .default])
              else none
            mkLambdaFVars #[y, pr'] e
        let fix ← mkAppOptM ``WellFounded.fix
          #[tupleTy, ← withLocalDeclD `y tupleTy fun y ↦ mkLambdaFVars #[y] (mkConst ``Nat),
            rel, wf, F]
        let pval ← if encXs.size == 1 && bs.back? == encXs[0]? then mkLambdaFVars outer fix
          else mkLambdaFVars bs (mkApp fix x)
        if pval.hasFVar then throwError "the price depends on more than the arguments: {pval}"
        addPriceDef priceName (← mkForallFVars bs (mkConst ``Nat)) pval
        setReducibilityStatus priceName .irreducible
        let priceX := mkAppN (mkConst priceName) bs
        -- the price of the tuple `y`
        let priceF ← withLocalDeclD `y tupleTy fun y ↦ do
          mkLambdaFVars #[y] (mkAppN (mkConst priceName)
            (← bs.mapM fun b ↦ do
              match encXs.idxOf? b with
              | some j => return (← tupleComponents y encXs.size)[j]!
              | none => return b))
        -- the recurrence, by `fix_eq`
        let rhs ← cleanTuples (r.expr.replaceFVar pr priceF)
        let eqTy ← mkEq priceX rhs
        let fixEq ← mkAppM ``WellFounded.fix_eq #[wf, F, x]
        addDecl <| .thmDecl
          { name := name.str "price_eq", levelParams := [],
            type := ← instantiateMVars (← mkForallFVars bs eqTy),
            value := ← instantiateMVars
              (← mkLambdaFVars bs (← mkExpectedTypeHint fixEq eqTy)) }
        let eqAt := mkAppN (mkConst (name.str "price_eq")) bs
        tryBranchEqs name bs encXs priceX rhs eqAt
        -- the spec, by induction on the measure
        withLocalDeclD `hP (mkAppN (mkConst ``Includes) #[P, depsC]) fun hP ↦ do
          let bs' ← specBinders hP
          let step ← withLocalDeclD `x tupleTy fun x' ↦ do
            let comps ← tupleComponents x' encXs.size
            let ihTy' ← withLocalDeclD `y tupleTy fun y ↦ do
              let lt ← mkAppM ``LT.lt #[mf.beta #[y], mf.beta #[x']]
              mkForallFVars #[y] (← mkArrow lt (← bodyRun y (priceF.beta #[y])))
            withLocalDeclD `ih ihTy' fun ih' ↦ do
              let sub (e : Expr) : Expr :=
                (e.replaceFVars encXs comps).replaceFVar pr priceF |>.replaceFVar ih ih'
              let run := sub (hb.beta #[hP])
              let hc ← mkEqTrans (sub (← foldProof total r)) (← mkEqSymm (sub eqAt))
              let ofEq := if dictsF.isSome then ``RunsBodyS.of_eq else ``RunsBody.of_eq
              mkLambdaFVars #[x', ih'] (← mkExpectedTypeHint (← mkAppM ofEq #[run, hc])
                (← bodyRun x' (priceF.beta #[x'])))
          let specT ← match dictsF with
            | some (dF, outF) =>
              mkAppM ``RunsBodyS.induction #[mf, dF, argsF, valF, outF, priceF, step]
            | none => mkAppM ``RunsBody.induction #[mf, argsF, valF, priceF, step]
          let specBody ← cleanTuples (← inferType (mkApp specT x))
          finishSpec (← mkForallFVars bs' specBody)
            (← mkLambdaFVars bs' (← mkExpectedTypeHint (mkApp specT x) specBody))
        pure (pa, deps)
    let headC := if term.isLambda then name else term.getAppFn.constName!
    let entry : CompiledFn :=
      { head := headC, static := term.getAppArgs, params := kinds, index := idx,
        body := name.str "costBody", price := priceName, priceArgs := pa,
        spec := name.str "costSpec", deps, lam? := if term.isLambda then some term else none }
    modifyEnv (compiledExt.addEntry · entry)
    trace[ram.compile] m!"{name}: function {idx}"
    return entry

/-- The branch equations, on a budget of their own (a convenience: none when it runs out). -/
partial def tryBranchEqs (name : Name) (bs encXs : Array Expr) (lhs rhs pf : Expr) :
    MetaM Unit := do
  let st ← saveState
  tryCatchRuntimeEx
    (withCurrHeartbeats <| withTheReader Core.Context
      (fun c ↦ { c with maxHeartbeats := 300000 * 1000 }) <|
      branchEqs name bs encXs lhs rhs pf)
    fun ex ↦ do
      st.restore
      logInfo m!"compile {name}: no branch equations: {ex.toMessageData}"

/-- Local `MachineEncoding` instances for the type parameters `ts`. -/
partial def withEncInsts {α : Type} (ts : Array Expr) (acc : Array (Expr × Expr))
    (k : Array (Expr × Expr) → MetaM α) : MetaM α := do
  if h : acc.size < ts.size then
    let t := ts[acc.size]
    withLocalDecl `inst .instImplicit (← mkAppM ``MachineEncoding #[t]) fun i ↦
      withEncInsts ts (acc.push (t, i)) k
  else k acc

/-- Local closures `gv`, prices `pg` and hypotheses `hg` for the function parameters `fs`. -/
partial def withFnHyps {α : Type} (P : Expr) (fs : Array Expr)
    (acc : Array (Expr × Expr × Expr × Expr))
    (k : Array (Expr × Expr × Expr × Expr) → MetaM α) :
    MetaM α := do
  if h : acc.size < fs.size then
    let f := fs[acc.size]
    let n ← f.fvarId!.getUserName
    withLocalDeclD (n.appendAfter "v") (mkConst ``MachineValue) fun v ↦ do
    withLocalDeclD (n.appendBefore "p") (← priceType (← inferType f)) fun pf ↦ do
      let hty ← runsAppType P f v pf (← inferType f)
      withLocalDeclD (n.appendBefore "h") hty fun hf ↦
        withFnHyps P fs (acc.push (f, v, pf, hf)) k
  else k acc

end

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
    -- a failed compilation leaves nothing behind
    let st ← saveState
    try discard <| compileFn name term idx measure?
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
  addExposedDef bodyName (mkConst ``LeanVM.Cost.Term) b
  addExposedDef (name.str "costIdx") (mkConst ``Nat) (mkNatLit idx)
  let idxE := mkConst (name.str "costIdx")
  let deps := #[(idx, bodyName)]
  let depsTy ← mkAppM ``List #[← mkAppM ``Prod #[mkConst ``Nat, mkConst ``LeanVM.Cost.Term]]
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
