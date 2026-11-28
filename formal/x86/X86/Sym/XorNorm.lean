module

public import Lean
public import X86.Sym.XorEx
public meta import X86.Sym.XorEx

/-!
# XOR expressions in normal form, by reflection

An XOR of terms is equal to the XOR of the terms that occur an odd number of times, in any order
(`X86.Sym.XorEx`). The simproc `xorNorm` rewrites every tree of `^^^` on bit vectors into one canonical chain, its atoms ordered by a
global order on terms, the equality checked by the kernel (`decide` on the normal forms), so that equal XORs
nested inside other operations become syntactically equal: its cost is linear in the tree, where simp's ordered
rewriting with associativity and commutativity compares whole subterms.
-/

namespace X86

open Lean Meta

/-- The bit vector width of a term of type `BitVec n`, as an expression. -/
meta def bitVecWidth? (ty : Expr) : MetaM (Option Expr) := do
  let ty ← whnfR ty
  match ty.getAppFnArgs with
  | (``BitVec, #[n]) => return some n
  | _ => return none

/-- `a ^^^ b` on bit vectors: `a` and `b`. -/
meta def xorArgs? (e : Expr) : Option (Expr × Expr) :=
  match e.getAppFnArgs with
  | (``HXor.hXor, #[_, _, _, _, a, b]) => some (a, b)
  | _ => none

/-- The tree of `^^^` at `e`: its expression over the atoms collected so far. -/
meta partial def reify (e : Expr) : StateT (Array Expr) MetaM XorEx := do
  match xorArgs? e with
  | some (a, b) => return .xor (← reify a) (← reify b)
  | none =>
    let ats ← get
    for h : i in [0:ats.size] do
      if ats[i] == e then return .atom i
      if ← withReducible (isDefEq ats[i] e) then return .atom i
    set (ats.push e)
    return .atom ats.size

/-- A global order on atoms: by their printed form, which equal atoms share whatever their implicit arguments. -/
meta def atomKey (a : Expr) : MetaM String := return toString (← ppExpr a)

/-- The expression of a literal `XorEx`. -/
meta def xorExExpr : XorEx → Expr
  | .atom i => mkApp (mkConst ``XorEx.atom) (mkNatLit i)
  | .xor a b => mkApp2 (mkConst ``XorEx.xor) (xorExExpr a) (xorExExpr b)
  | .zero => mkConst ``XorEx.zero

/-- **Every tree of `^^^` on bit vectors as one chain, its atoms in the global order and of odd multiplicity.** -/
public meta def xorNormCore (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let some _ := xorArgs? e | return none
  let ty ← inferType e
  let some w ← bitVecWidth? ty | return none
  let (ex, ats) ← (reify e).run #[]
  -- The atoms in the global order, and the odd ones as a chain.
  let keys ← ats.mapM atomKey
  let order := (List.range ats.size).toArray.qsort fun i j => keys[i]! < keys[j]!
  let rank : Array Nat := Id.run do
    let mut r := Array.replicate ats.size 0
    for h : k in [0:order.size] do r := r.set! order[k] k
    return r
  let rec renum : XorEx → XorEx
    | .atom i => .atom rank[i]!
    | .xor a b => .xor (renum a) (renum b)
    | .zero => .zero
  let ex := renum ex
  let atsSorted := order.map (ats[·]!)
  let odd := ex.nf
  let canon : XorEx := match odd.reverse with
    | [] => .zero
    | last :: rest => rest.foldl (fun acc i => .xor (.atom i) acc) (.atom last)
  if canon == ex then return none
  let atsList ← mkListLit ty atsSorted.toList
  -- The chain itself, with the atoms in place.
  let rec chain : List Nat → MetaM Expr
    | [] => mkAppOptM ``OfNat.ofNat #[ty, mkNatLit 0, none]
    | [i] => return atsSorted[i]!
    | i :: rest => do mkAppM ``HXor.hXor #[atsSorted[i]!, ← chain rest]
  let rhs ← chain odd
  let hnf ← mkDecideProof (← mkEq (mkApp (mkConst ``XorEx.nf) (xorExExpr ex)) (mkApp (mkConst ``XorEx.nf)
    (xorExExpr canon)))
  let pf := mkApp5 (mkConst ``XorEx.denote_eq_of_nf) w atsList (xorExExpr ex) (xorExExpr canon) hnf
  return some (rhs, ← mkExpectedTypeHint pf (← mkEq e rhs))

end X86

public section

/-- Every tree of `^^^` on bit vectors as one chain, its atoms in a global order (`X86.xorNormCore`). -/
simproc_decl xorNorm ((_ : BitVec _) ^^^ _) := fun e => do
  match ← X86.xorNormCore e with
  | some (rhs, pf) => return .visit { expr := rhs, proof? := some pf }
  | none => return .continue

end
