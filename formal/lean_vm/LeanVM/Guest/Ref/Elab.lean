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
  checked equal to it once each (`B1/Sig/SpWotsLinks.lean`).

Nothing here is trusted: the kernel checks the map written, and a wrong entry can only make a
check fail.
-/

public meta section

namespace LeanVM.Guest.Ref.Elab

open Lean Meta LeanVM.Guest LeanVM.Guest.Core LeanVM.Parameters LeanVM.Semantics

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

/-- A `KECCAK`'s mode. -/
def decMode (e : Expr) : MetaM KeccakMode := do
  let fin8 (e : Expr) : MetaM (Fin 8) := do
    let n ← decNat e
    if h : n < 8 then return ⟨n, h⟩ else throwError "decMode: window {n}"
  let win (e : Expr) : MetaM KeccakWindow := do
    match e.getAppFnArgs with
    | (``KeccakWindow.plain, #[k]) => return .plain (← fin8 k)
    | (``KeccakWindow.padded, #[k]) =>
      let n ← decNat k
      if h : n < 7 then return .padded ⟨n, h⟩ else throwError "decMode: padded window {n}"
    | _ => throwError "decMode: window {e.getAppFn}"
  match e.getAppFnArgs with
  | (``KeccakMode.cells, #[i, o, n]) =>
    let n ← match n.getAppFn.constName? with
      | some ``KeccakOutputCells.one => pure KeccakOutputCells.one
      | some ``KeccakOutputCells.two => pure .two
      | some ``KeccakOutputCells.all => pure .all
      | _ => throwError "decMode: {n}"
    return .cells (← decBool i) (← decBool o) n
  | (``KeccakMode.window, #[i, d, w]) => return .window (← decBool i) (← decBool d) (← win w)
  | (``KeccakMode.place, #[d, w]) => return .place (← decBool d) (← win w)
  | _ => throwError "decMode: {e.getAppFn}"

/-- The term of a `KECCAK`'s window. -/
def winE : KeccakWindow → Expr
  | .plain k => mkApp (mkConst ``KeccakWindow.plain) (toExpr k)
  | .padded k => mkApp (mkConst ``KeccakWindow.padded) (toExpr k)

/-- The term of a `KECCAK`'s mode. -/
def modeE : KeccakMode → Expr
  | .cells i o n => mkApp3 (mkConst ``KeccakMode.cells) (toExpr i) (toExpr o) (match n with
    | .one => mkConst ``KeccakOutputCells.one
    | .two => mkConst ``KeccakOutputCells.two
    | .all => mkConst ``KeccakOutputCells.all)
  | .window i d w => mkApp3 (mkConst ``KeccakMode.window) (toExpr i) (toExpr d) (winE w)
  | .place d w => mkApp2 (mkConst ``KeccakMode.place) (toExpr d) (winE w)

/-- An atom; a hint's contents are dropped (the check reads none). -/
def decAtom (e : Expr) : MetaM Atom := do
  match e.getAppFnArgs with
  | (``Atom.const, #[d, c]) => return .const (← decV d) (← decE c)
  | (``Atom.add, #[d, a, b]) => return .add (← decV d) (← decV a) (← decV b)
  | (``Atom.mul, #[d, a, b]) => return .mul (← decV d) (← decV a) (← decV b)
  | (``Atom.copy, #[d, s]) => return .copy (← decV d) (← decV s)
  | (``Atom.load, #[d, p, o]) => return .load (← decV d) (← decV p) (← decNat o)
  | (``Atom.assertEq, #[a, b]) => return .assertEq (← decV a) (← decV b)
  | (``Atom.rangeCheck, #[x, y, t1, t2, k]) =>
      return .rangeCheck (← decV x) (← decV y) (← decV t1) (← decV t2) (← decV k)
  | (``Atom.keccak, #[i, o, a, b]) =>
      return .keccak (← decList decV i) (← decList decV o) (← decBool a) (← decBool b)
  | (``Atom.keccakMode, #[i, o, m]) =>
      return .keccakMode (← decList decV i) (← decList decV o) (← decMode m)
  | (``Atom.hint, #[_]) => return .hint (.witness "" (.stack []))
  | (``Atom.assertInK, #[a, b]) => return .assertInK (← decV a) (← decV b)
  | _ => throwError "decAtom: {e.getAppFn}"

private partial def decStmt (e : Expr) : MetaM Stmt := do
  match e.getAppFnArgs with
  | (``Stmt.atom, #[a]) => return .atom (← decAtom a)
  | (``Stmt.match_, #[x, arms]) => return .match_ (← decV x) (← decList (decList decStmt) arms)
  | (``Stmt.ite, #[c, z, n]) => return .ite (← decV c) (← decList decStmt z) (← decList decStmt n)
  | (``Stmt.ret, #[vs]) => return .ret (← decList decV vs)
  | (``Stmt.call, #[f, a, r]) => return .call (← decNat f) (← decList decV a) (← decList decV r)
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
  | .keccak ins outs i o =>
      mkAppN (mkConst ``Cmd.keccak) #[toTypeExpr X, tmsE ins, tmsE outs, toExpr i, toExpr o]
  | .keccakM ins outs m => mkAppN (mkConst ``Cmd.keccakM) #[toTypeExpr X, tmsE ins, tmsE outs, modeE m]
  | .match_ c arms => mkApp3 (mkConst ``Cmd.match_) (toTypeExpr X) (tmE c)
      (listE (mkApp (mkConst ``List [.zero]) (mkApp (mkConst ``Cmd) (toTypeExpr X)))
        (arms.map cmdsE))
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
