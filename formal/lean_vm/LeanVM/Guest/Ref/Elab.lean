/-
  LeanVM.Guest.Ref.Elab

  A link's map computed at elaboration time and written into a definition, so that the kernel
  only checks it.
-/

module

public meta import LeanVM.Guest.Ref.Link
public meta import Lean.Meta.Basic
public import LeanVM.Guest.Ref.Lang

/-!
# Maps computed once

The link of a core function and its reference function is checked against a map (`Map.check`).
The kernel can infer the map too (`Linked`), but for a large function, checked in pieces in
declarations of their own (`Map.Pieces`), each piece would infer it again. So a function's module
computes it here, at elaboration, and writes it into a definition as literal data:

* `decFn n`: the core function the constant `n` holds, read off its definition's term (the
  generated packs' constructors, lists, appends and the definitions they name);
* `mapE`: the term of a map, its entries in chunks (`Map.e`);
* `cmdE`: the term of a reference function's command, so that a large one's pieces are literals
  checked equal to it once each (`B1/Sig/SpLayerLinks.lean`).

Nothing here is trusted: the kernel checks the map written, and a wrong entry can only make a
check fail.
-/

public meta section

namespace LeanVM.Guest.Ref.Elab

open Lean Meta LeanVM.Guest LeanVM.Guest.Core LeanVM.Parameters

/-- A numeral. -/
partial def decNat (e : Expr) : MetaM Nat := do
  match e with
  | .lit (.natVal n) => return n
  | .mdata _ e => decNat e
  | _ => match e.getAppFnArgs with
    | (``OfNat.ofNat, #[_, n, _]) => decNat n
    | _ => throwError "decNat: {e}"

private def decBool (e : Expr) : MetaM Bool := do
  if e.isConstOf ``Bool.true then return true
  if e.isConstOf ``Bool.false then return false
  throwError "decBool: {e}"

/-- A shift or stream-write field: `none` or `some k`, `k < 8`. -/
private def decFin8 (e : Expr) : MetaM (Option (Fin 8)) := do
  match e.getAppFnArgs with
  | (``Option.none, #[_]) => return none
  | (``Option.some, #[_, k]) =>
      let n ← decNat k
      if h : n < 8 then return some ⟨n, h⟩ else throwError "decFin8: {e}"
  | _ => throwError "decFin8: {e}"

/-- A `KECCAK`'s flags, from `KeccakFlags.ofBits` of `KeccakFlagBits.mk` (or a definition naming them). -/
private partial def decFlags (e : Expr) : MetaM LeanVM.Semantics.KeccakFlags := do
  let bits (e : Expr) : MetaM LeanVM.Semantics.KeccakFlagBits := do
    match e.getAppFnArgs with
    | (``LeanVM.Semantics.KeccakFlagBits.mk, #[odd, w0, w1, trunc, more, cont, kp, start, chain, nodeL,
        nodeR, shift, dig, sw, enc]) =>
        return LeanVM.Semantics.KeccakFlagBits.mk (← decBool odd) (← decBool w0) (← decBool w1)
          (← decBool trunc) (← decBool more) (← decBool cont) (← decBool kp) (← decBool start)
          (← decBool chain) (← decBool nodeL) (← decBool nodeR) (← decFin8 shift) (← decBool dig)
          (← decFin8 sw) (← decBool enc)
    | _ => throwError "decFlags: {e}"
  match e.getAppFnArgs with
  | (``LeanVM.Semantics.KeccakFlags.ofBits, #[b]) => return .ofBits (← bits b)
  | (``LeanVM.Semantics.KeccakFlags.mk, #[b, _]) => return .ofBits (← bits b)
  | _ => match e with
    | .const n _ =>
        let some v := (← getEnv).find? n |>.bind (·.value?) | throwError "decFlags: {n}"
        decFlags v
    | .mdata _ e => decFlags e
    | _ => throwError "decFlags: {e}"

private def decV (e : Expr) : MetaM V := do
  match e.getAppFnArgs with
  | (``V.n, #[k]) => return V.n (← decNat k)
  | _ => throwError "decV: {e}"

private def decE (e : Expr) : MetaM E := do
  match e.getAppFnArgs with
  | (``word, #[a, b]) => return word (← decNat a) (← decNat b)
  | _ => throwError "decE: {e}"

/-- The elements of a list term, through appends, chunks joined (`Core.flatR`) and the definitions it names. -/
partial def decList {α : Type} (d : Expr → MetaM α) (e : Expr) : MetaM (List α) := do
  match e.getAppFnArgs with
  | (``List.cons, #[_, h, t]) => return (← d h) :: (← decList d t)
  | (``List.nil, #[_]) => return []
  | (``HAppend.hAppend, #[_, _, _, _, a, b]) => return (← decList d a) ++ (← decList d b)
  | (``Core.flatR, #[_, cs]) => return (← decList (decList d) cs).flatten
  | _ => match e with
    | .const n _ =>
        let some v := (← getEnv).find? n |>.bind (·.value?) | throwError "decList: {n}"
        decList d v
    | .mdata _ e => decList d e
    | _ => throwError "decList: {e.getAppFn}"

/-- An atom; a hint's contents are dropped (the check reads none). -/
def decAtom (e : Expr) : MetaM Atom := do
  match e.getAppFnArgs with
  | (``Atom.const, #[d, c]) => return .const (← decV d) (← decE c)
  | (``Atom.add, #[d, a, b]) => return .add (← decV d) (← decV a) (← decV b)
  | (``Atom.mul, #[d, a, b]) => return .mul (← decV d) (← decV a) (← decV b)
  | (``Atom.copy, #[d, s]) => return .copy (← decV d) (← decV s)
  | (``Atom.load, #[d, p, o]) => return .load (← decV d) (← decV p) (← decNat o)
  | (``Atom.touch, #[t, p]) => return .touch (← decV t) (← decV p)
  | (``Atom.assertEq, #[a, b]) => return .assertEq (← decV a) (← decV b)
  | (``Atom.rangeCheck, #[x, y, t1, t2, k]) =>
      return .rangeCheck (← decV x) (← decV y) (← decV t1) (← decV t2) (← decV k)
  | (``Atom.keccak, #[m, t, o, i, f]) =>
      return .keccak (← decList decV m) (← decV t) (← decList decV o) (← decNat i) (← decFlags f)
  | (``Atom.assertInK, #[a, b]) => return .assertInK (← decV a) (← decV b)
  | (``Atom.hint, #[_]) => return .hint (.witness "" (.stack []))
  | _ => throwError "decAtom: {e.getAppFn}"

private partial def decStmt (e : Expr) : MetaM Stmt := do
  match e.getAppFnArgs with
  | (``Stmt.atom, #[a]) => return .atom (← decAtom a)
  | (``Stmt.match_, #[x, arms]) => return .match_ (← decV x) (← decList (decList decStmt) arms)
  | (``Stmt.ite, #[c, z, n]) => return .ite (← decV c) (← decList decStmt z) (← decList decStmt n)
  | (``Stmt.ret, #[vs]) => return .ret (← decList decV vs)
  | (``Stmt.callIf, #[c, f, args]) => return .callIf (← decV c) (← decNat f) (← decList decV args)
  | (``Stmt.call, #[f, args, rets]) => return .call (← decNat f) (← decList decV args) (← decList decV rets)
  | (``Stmt.dispatch, #[x, fs, args, rets]) =>
    return .dispatch (← decV x) (← decList decNat fs) (← decList decV args) (← decList decV rets)
  | _ => throwError "decStmt: {e.getAppFn}"

/-- The core function the constant `n` holds. -/
def decFn (n : Name) : MetaM Fn := do
  let some v := (← getEnv).find? n |>.bind (·.value?) | throwError "decFn: {n}"
  match v.getAppFnArgs with
  | (``Fn.mk, #[f, ps, b]) => return ⟨← decNat f, ← decList decV ps, ← decList decStmt b⟩
  | _ => throwError "decFn: {v.getAppFn}"

/-- The term of a word, by its limbs. -/
def eE (w : E) : Expr :=
  mkApp2 (mkConst ``word) (mkNatLit (w.limb 0).toBitVec.toNat) (mkNatLit (w.limb 1).toBitVec.toNat)

/-- The term of a `KECCAK`'s flags: `KeccakFlags.ofBits` of their bits. -/
def flagsE (f : LeanVM.Semantics.KeccakFlags) : Expr :=
  let fin8 (o : Option (Fin 8)) : Expr := match o with
    | none => mkApp (mkConst ``Option.none [.zero]) (toTypeExpr (Fin 8))
    | some k => mkApp2 (mkConst ``Option.some [.zero]) (toTypeExpr (Fin 8)) (toExpr k)
  mkApp (mkConst ``LeanVM.Semantics.KeccakFlags.ofBits) (mkAppN (mkConst ``LeanVM.Semantics.KeccakFlagBits.mk)
    #[toExpr f.odd, toExpr f.w0, toExpr f.w1, toExpr f.trunc, toExpr f.more, toExpr f.cont, toExpr f.kp,
      toExpr f.start, toExpr f.chain, toExpr f.nodeL, toExpr f.nodeR, fin8 f.shift, toExpr f.dig, fin8 f.sw,
      toExpr f.enc])

/-- The term of a term over names. -/
def tmE {X : Type} [ToExpr X] : Tm X → Expr
  | .v x => mkApp2 (mkConst ``Tm.v) (toTypeExpr X) (toExpr x)
  | .const w => mkApp2 (mkConst ``Tm.const) (toTypeExpr X) (eE w)
  | .add a b => mkApp3 (mkConst ``Tm.add) (toTypeExpr X) (tmE a) (tmE b)
  | .mul a b => mkApp3 (mkConst ``Tm.mul) (toTypeExpr X) (tmE a) (tmE b)

/-- The term of a list of type `ty`. -/
def listE (ty : Expr) (l : List Expr) : Expr :=
  l.foldr (mkApp3 (mkConst ``List.cons [.zero]) ty) (mkApp (mkConst ``List.nil [.zero]) ty)

/-- The term of a command over names. -/
partial def cmdE {X : Type} [ToExpr X] : Cmd X → Expr
  | .load d p off => mkApp4 (mkConst ``Cmd.load) (toTypeExpr X) (tmE d) (tmE p) (mkNatLit off)
  | .hash2 l0 l1 r0 r1 o0 o1 =>
      mkAppN (mkConst ``Cmd.hash2) #[toTypeExpr X, tmE l0, tmE l1, tmE r0, tmE r1, tmE o0, tmE o1]
  | .ifNz c z n => mkAppN (mkConst ``Cmd.ifNz) #[toTypeExpr X, tmE c, cmdsE z, cmdsE n]
  | .eq a b => mkApp3 (mkConst ``Cmd.eq) (toTypeExpr X) (tmE a) (tmE b)
  | .range x y t1 t2 k =>
      mkAppN (mkConst ``Cmd.range) #[toTypeExpr X, tmE x, tmE y, tmE t1, tmE t2, tmE k]
  | .keccak msgs tok outs imm flags =>
      mkAppN (mkConst ``Cmd.keccak) #[toTypeExpr X, tmsE msgs, tmE tok, tmsE outs, mkNatLit imm,
        flagsE flags]
  | .inK a b => mkApp3 (mkConst ``Cmd.inK) (toTypeExpr X) (tmE a) (tmE b)
  | .match_ c arms => mkApp3 (mkConst ``Cmd.match_) (toTypeExpr X) (tmE c)
      (listE (mkApp (mkConst ``List [.zero]) (mkApp (mkConst ``Cmd) (toTypeExpr X)))
        (arms.map cmdsE))
  | .call .. => mkStrLit "cmdE: a call's relation has no literal"
where
  tmsE (ts : List (Tm X)) : Expr := listE (mkApp (mkConst ``Tm) (toTypeExpr X)) (ts.map tmE)
  cmdsE (cs : List (Cmd X)) : Expr := listE (mkApp (mkConst ``Cmd) (toTypeExpr X)) (cs.map cmdE)

/-- The term of a map, its entries in chunks of `256` (`Map.e`). -/
def mapE {X : Type} [ToExpr X] (m : Map X) : Expr :=
  let tmTy := mkApp (mkConst ``Tm) (toTypeExpr X)
  let ety := mkApp2 (mkConst ``Prod [.zero, .zero]) tmTy (mkConst ``Bool)
  let es := m.ent.map fun (t, b) =>
    mkApp4 (mkConst ``Prod.mk [.zero, .zero]) tmTy (mkConst ``Bool) (tmE t) (toExpr b)
  let chunks := (List.range ((es.length + 255) / 256)).map fun j => (es.drop (256 * j)).take 256
  mkApp2 (mkConst ``Map.mk) (toTypeExpr X)
    (listE (mkApp (mkConst ``List [.zero]) ety) (chunks.map (listE ety)))

end LeanVM.Guest.Ref.Elab
