module

public import LeanVM.Ram.Compiler.Lemmas
public meta import Lean.Elab.Command
public meta import Lean.Meta.Basic
public meta import Lean.Meta.Match.MatcherApp.Basic
public meta import Lean.Meta.Constructions.SparseCasesOn
public meta import Lean.Meta.Tactic.Simp.Main
public meta import LeanVM.Ram.Rules.Data

/-!
# The compiler's tables and context

The rules and rewrites by the head constant they translate, the environment extensions (compiled
functions, measures, rewrites), the translation's context, and the helpers on expressions the
translation uses.
-/

public meta section

namespace LeanVM.Ram.Compiler

open Lean Meta Elab
open LeanVM.Ram.Lang (MachineValue MachineProgram MachineEncoding Term Includes)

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
  (``HSub.hSub, ``Rule.natSub), (``HSub.hSub, ``Rule.wSub), (``HMul.hMul, ``Rule.natMul),
  (``HMul.hMul, ``Rule.kMul),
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
  (``LeanVM.Ram.Lang.lanesVector, ``Rule.lanesVector),
  (``LeanVM.Ram.Lang.ofLanesVector, ``Rule.ofLanesVector),
  (``Subtype.val, ``Rule.subtypeVal), (``Subtype.mk, ``Rule.subtypeMk),
  (``Array.mk, ``Rule.arrayMk), (``Fin.val, ``Rule.finVal), (``Fin.mk, ``Rule.finMk),
  (``HSub.hSub, ``Rule.kSub), (``BitVec.ofFin, ``Rule.bvOfFin), (``BitVec.toNat, ``Rule.bvToNat),
  (``BitVec.toFin, ``Rule.bvToFin), (``BitVec.ofNat, ``Rule.bvOfNat),
  (`LeanVM.Ram.Lang.lanes2OfFin, ``Rule.lanes2OfFin),
  (`LeanVM.Ram.Lang.lanes2Nat, ``Rule.lanes2Nat),
  (``UInt32.ofNatLT, ``Rule.uint32OfNatLT), (``UInt32.toNat, ``Rule.uint32ToNat),
  (``UInt32.ofBitVec, ``Rule.uint32OfBitVec), (`LeanVM.Ram.Lang.bytesOfFin, ``Rule.bytesOfFin),
  (`LeanVM.Ram.Lang.bytesNat, ``Rule.bytesNat),
  (``UInt64.toBitVec, ``Rule.uint64ToBitVec), (``UInt64.ofBitVec, ``Rule.uint64OfBitVec),
  (``HAppend.hAppend, ``Rule.bvAppend), (``BitVec.extractLsb', ``Rule.bvExtractLsb'),
  (``HXor.hXor, ``Rule.bvXor),
  -- the guest decoder's tables (`Guest/DecoderTables/GuestTables.lean`), as literals
  (`LeanVM.Guest.DecoderTables.guestEntries, ``Rule.literalNats),
  (`LeanVM.Guest.DecoderTables.guestArgCounts, ``Rule.literalNats),
  (`LeanVM.Guest.DecoderTables.guestRetCounts, ``Rule.literalNats),
  (`LeanVM.Guest.DecoderTables.guestLocsLit, ``Rule.literalNatArrays)
]

/-- The rules that thread the dictionary (`RunsS`), by head constant: its reads and writes, and
the binding forms the generic match (`translateCasesCore`) does not cover; for a value holding
the dictionary (`Dict × β`), the form ending with its first component. -/
def rulesS : List (Name × Name × Name) := [
  (``Dict.get, ``Rule.dictGet, ``Rule.dictGet), (``Dict.set, ``Rule.dictSet, ``Rule.dictSet),
  (``ite, ``Rule.iteS, ``Rule.iteP), (``dite, ``Rule.diteS, ``Rule.diteP),
  (``cond, ``Rule.condS, ``Rule.condP), (``Nat.casesOn, ``Rule.caseNatS, ``Rule.caseNatP)
]

open LeanVM.Ram.Lang in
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
  (``List.finRange, ``Rewrite.listFinRange), (``List.ofFn, ``Rewrite.stateToList),
  (``List.ofFn, ``Rewrite.listOfFn),
  (``Finset.prod, ``Rewrite.finsetProdRange), (``Nat.log2, ``Rewrite.natLog2),
  (``Inhabited.default, ``Rewrite.uint64Default), (``Eq.ndrec, ``Rewrite.eqNdrecConst),
  (``List.getLastD, ``Rewrite.listGetLastD), (``Inhabited.default, ``Rewrite.uint8Default),
  (``Vector.ofFn, ``Rewrite.vecOfFn), (``Array.map, ``Rewrite.arrMap),
  (``EthLib.Cryptography.Hash.Keccak.State.ofFn, ``Rewrite.stateOfFn),
  (``EthLib.Cryptography.Hash.Keccak.State.zero, ``Rewrite.stateZero),
  (``EthLib.Cryptography.Hash.Keccak.State.get, ``Rewrite.stateGet),
  (``EthLib.Cryptography.Hash.Keccak.State.get, ``Rewrite.stateGetApp),
  (``EthLib.Cryptography.Hash.Keccak.State.getD, ``Rewrite.stateGetD),
  (``EthLib.Cryptography.Hash.Keccak.State.mk, ``Rewrite.stateMk),
  (``EthLib.Cryptography.Hash.Keccak.State.xorLane, ``Rewrite.stateXorLane),
  (``EthLib.Base.byteAtOrZero, ``Rewrite.byteAtOrZero),
  (``EthLib.Cryptography.Hash.Keccak.State.a0, ``Rewrite.stateA0),
  (``EthLib.Cryptography.Hash.Keccak.State.a1, ``Rewrite.stateA1),
  (``EthLib.Cryptography.Hash.Keccak.State.a2, ``Rewrite.stateA2),
  (``EthLib.Cryptography.Hash.Keccak.State.a3, ``Rewrite.stateA3),
  (``EthLib.Cryptography.Hash.Keccak.State.a4, ``Rewrite.stateA4),
  (``EthLib.Cryptography.Hash.Keccak.State.a5, ``Rewrite.stateA5),
  (``EthLib.Cryptography.Hash.Keccak.State.a6, ``Rewrite.stateA6),
  (``EthLib.Cryptography.Hash.Keccak.State.a7, ``Rewrite.stateA7),
  (``EthLib.Cryptography.Hash.Keccak.State.a8, ``Rewrite.stateA8),
  (``EthLib.Cryptography.Hash.Keccak.State.a9, ``Rewrite.stateA9),
  (``EthLib.Cryptography.Hash.Keccak.State.a10, ``Rewrite.stateA10),
  (``EthLib.Cryptography.Hash.Keccak.State.a11, ``Rewrite.stateA11),
  (``EthLib.Cryptography.Hash.Keccak.State.a12, ``Rewrite.stateA12),
  (``EthLib.Cryptography.Hash.Keccak.State.a13, ``Rewrite.stateA13),
  (``EthLib.Cryptography.Hash.Keccak.State.a14, ``Rewrite.stateA14),
  (``EthLib.Cryptography.Hash.Keccak.State.a15, ``Rewrite.stateA15),
  (``EthLib.Cryptography.Hash.Keccak.State.a16, ``Rewrite.stateA16),
  (``EthLib.Cryptography.Hash.Keccak.State.a17, ``Rewrite.stateA17),
  (``EthLib.Cryptography.Hash.Keccak.State.a18, ``Rewrite.stateA18),
  (``EthLib.Cryptography.Hash.Keccak.State.a19, ``Rewrite.stateA19),
  (``EthLib.Cryptography.Hash.Keccak.State.a20, ``Rewrite.stateA20),
  (``EthLib.Cryptography.Hash.Keccak.State.a21, ``Rewrite.stateA21),
  (``EthLib.Cryptography.Hash.Keccak.State.a22, ``Rewrite.stateA22),
  (``EthLib.Cryptography.Hash.Keccak.State.a23, ``Rewrite.stateA23),
  (``EthLib.Cryptography.Hash.Keccak.State.a24, ``Rewrite.stateA24),
  (``Array.foldl, ``Rewrite.arrFoldl), (``Array.foldr, ``Rewrite.arrFoldr),
  (``Array.zipIdx, ``Rewrite.arrZipIdx), (``Array.filter, ``Rewrite.arrFilter),
  (``Array.any, ``Rewrite.arrAny), (``Array.isEqv, ``Rewrite.arrIsEqv),
  (``BEq.beq, ``Rewrite.arrBEq), (``Array.all, ``Rewrite.arrAll),
  (``Array.mapIdx, ``Rewrite.arrMapIdx), (``List.mapIdx, ``Rewrite.listMapIdx),
  (``LeanVM.Parameters.ofK, ``LeanVM.Parameters.ofK_eq_ofLimbs),
  (``ByteArray.extract, ``Rewrite.byteArrayExtract), (``HAppend.hAppend, ``Rewrite.byteArrayAppend),
  (``Array.setIfInBounds, ``Rewrite.arrSetIfInBounds),
  (``Decidable.decide, ``Rewrite.decideEqByteArray)
]

/-- Measures registered by `ram_measure`, by function: over all its parameters. -/
initialize measureExt : SimplePersistentEnvExtension (Name × Expr) (NameMap Expr) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m e ↦ m.insert e.1 e.2
    addImportedFn := fun as ↦ as.foldl (fun m a ↦ a.foldl (fun m e ↦ m.insert e.1 e.2) m) {} }

/-- Constants registered by `ram_literal`, compiled as literals of the program: each with the
equation `encodeValue c = v` that gives its encoding (`.anonymous`: `v` is `encodeValue c`). -/
initialize literalExt : SimplePersistentEnvExtension (Name × Name) (NameMap Name) ←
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
  let pairTy ← mkAppM ``Prod #[mkConst ``Nat, mkConst ``LeanVM.Ram.Lang.Term]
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

/-- The kind of a parameter of type `ty`: a function (not a proof, not a type), or a value. A
named type of functions of a finite domain (`MemoryImage κ`) is a value: the array of its values. -/
def paramKind (ty : Expr) : MetaM ParamKind := do
  if ← isProp ty then return .proof
  let named := !ty.isForall
  let ty ← whnfR ty
  if ty.isConstOf ``Dict then return .dict
  if ty.isSort then return .type
  if ty.isForall then
    if named && (← whnfR ty.bindingDomain!).isAppOfArity ``Fin 1 && !ty.bindingBody!.hasLooseBVars
    then return .enc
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

/-- The same dictionary, up to reducible unfolding (a pair's projection) and instances (the
dictionary a method of an instance returns), else up to unfolding (a field of a structure of
functions, such as EthLib's sponge graph, read through its definition). -/
def sameDict (a b : Expr) : MetaM Bool := do
  if ← withReducibleAndInstances (isDefEq a b) then return true
  withNewMCtxDepth (withTransparency .default (isDefEq a b))

/-- A `casesOn` on a constructor, reduced statically by one iota step: the constructor's branch
at its fields, applied to the arguments after the branches. A match on the value of a method of
an instance leaves one. -/
def iotaCtor? (e : Expr) : MetaM (Option Expr) := do
  let .const f _ := e.getAppFn | return none
  unless isCasesOnRecursor (← getEnv) f do return none
  let .str indName _ := f | return none
  let some (.inductInfo iv) := (← getEnv).find? indName | return none
  let args := e.getAppArgs
  let majorIdx := iv.numParams + 1 + iv.numIndices
  let nAlts := iv.ctors.length
  unless args.size ≥ majorIdx + 1 + nAlts do return none
  let major ← whnfR args[majorIdx]!
  let .const c _ := major.getAppFn | return none
  let some j := iv.ctors.idxOf? c | return none
  let some (.ctorInfo ci) := (← getEnv).find? c | return none
  let fields := major.getAppArgs.extract ci.numParams major.getAppNumArgs
  let alt := args[majorIdx + 1 + j]!
  let rest := args.extract (majorIdx + 1 + nAlts) args.size
  return some (mkAppN (mkAppN alt fields) rest).headBeta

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
    let pairTy ← mkAppM ``Prod #[mkConst ``Nat, mkConst ``LeanVM.Ram.Lang.Term]
    let hs ← sublistProof pairTy l' deps
    m.assign (mkAppN (mkConst ``Includes.ofSublist) #[P, deps, l', hP, hs])

/-- Add a definition with its body exposed (visible to importing modules without `import all`)
and compile it, unless it uses a noncomputable constant. -/
def addExposedDef (n : Name) (ty val : Expr) (red : ReducibilityHints := .abbrev) :
    MetaM Unit := do
  let decl := Declaration.defnDecl (mkDefinitionValEx n [] ty val red .safe [])
  addDecl decl (forceExpose := true)
  let env ← getEnv
  if val.getUsedConstants.any (isNoncomputable env) then
    modifyEnv (addNoncomputable · n)
  else compileDecl decl

/-- Add a price, exposed; compiled unless it calls a noncomputable price. -/
def addPriceDef (n : Name) (ty val : Expr) : MetaM Unit := do
  let decl := Declaration.defnDecl (mkDefinitionValEx n [] ty val (.regular 0) .safe [])
  addDecl decl (forceExpose := true)
  let env ← getEnv
  if val.getUsedConstants.any (isNoncomputable env) then
    modifyEnv (addNoncomputable · n)
  else compileDecl decl

end LeanVM.Ram.Compiler
