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

open Lean Meta LeanVM.Core LeanVM.Guest LeanVM.Parameters

/-- A numeral. -/
partial def decNat (e : Expr) : MetaM Nat := do
  match e with
  | .lit (.natVal n) => return n
  | .mdata _ e => decNat e
  | _ => match e.getAppFnArgs with
    | (``OfNat.ofNat, #[_, n, _]) => decNat n
    | _ => throwError "decNat: {e}"

/-- A split `p < 5`. -/
private def decFin5 (e : Expr) : MetaM (Fin 5) := do
  let n ← decNat e
  if h : n < 5 then return ⟨n, h⟩ else throwError "decFin5: {e}"

/-- A `KECCAK`'s flags, from `KeccakFlags.mk` of a read layout and a write mode (or a definition naming them). -/
private partial def decFlags (e : Expr) : MetaM LeanVM.Semantics.KeccakFlags := do
  let read (e : Expr) : MetaM LeanVM.Semantics.KeccakLayout := do
    match e.getAppFnArgs with
    | (``LeanVM.Semantics.KeccakLayout.even, _) => return .even
    | (``LeanVM.Semantics.KeccakLayout.odd, _) => return .odd
    | (``LeanVM.Semantics.KeccakLayout.head, _) => return .head
    | (``LeanVM.Semantics.KeccakLayout.packed, #[p]) => return .packed (← decFin5 p)
    | _ => throwError "decFlags: {e}"
  let out (e : Expr) : MetaM LeanVM.Semantics.KeccakOutLayout := do
    match e.getAppFnArgs with
    | (``LeanVM.Semantics.KeccakOutLayout.even, _) => return .even
    | (``LeanVM.Semantics.KeccakOutLayout.odd, _) => return .odd
    | (``LeanVM.Semantics.KeccakOutLayout.head, _) => return .head
    | (``LeanVM.Semantics.KeccakOutLayout.packed, #[p]) => return .packed (← decFin5 p)
    | _ => throwError "decFlags: {e}"
  let write (e : Expr) : MetaM LeanVM.Semantics.KeccakWrite := do
    match e.getAppFnArgs with
    | (``LeanVM.Semantics.KeccakWrite.state, #[o]) => return .state (← out o)
    | (``LeanVM.Semantics.KeccakWrite.two, _) => return .two
    | (``LeanVM.Semantics.KeccakWrite.value, _) => return .value
    | (``LeanVM.Semantics.KeccakWrite.cut, #[p]) => return .cut (← decFin5 p)
    | _ => throwError "decFlags: {e}"
  match e.getAppFnArgs with
  | (``LeanVM.Semantics.KeccakFlags.mk, #[r, w]) => return ⟨← read r, ← write w⟩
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
  | (``word, #[a, b, c]) => return word (← decNat a) (← decNat b) (← decNat c)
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
  | (``Atom.keccak, #[m, o, f]) =>
      return .keccak (← decList decV m) (← decList decV o) (← decFlags f)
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
  mkApp3 (mkConst ``word) (mkNatLit (w.limb 0).toBitVec.toNat) (mkNatLit (w.limb 1).toBitVec.toNat)
    (mkNatLit (w.limb 2).toBitVec.toNat)

/-- The term of a `KECCAK`'s flags: `KeccakFlags.mk` of its read layout and its write mode. -/
def flagsE (f : LeanVM.Semantics.KeccakFlags) : Expr :=
  let split (n : Name) (p : Nat) : Expr := mkApp (mkConst n) (toExpr (Fin.ofNat 5 p))
  let read : Expr := match f.read with
    | 0 => mkConst ``LeanVM.Semantics.KeccakLayout.even
    | 1 => mkConst ``LeanVM.Semantics.KeccakLayout.odd
    | 2 => mkConst ``LeanVM.Semantics.KeccakLayout.head
    | l => split ``LeanVM.Semantics.KeccakLayout.packed (l.val - 3)
  let state (out : Expr) : Expr := mkApp (mkConst ``LeanVM.Semantics.KeccakWrite.state) out
  let write : Expr := match f.write with
    | 0 => state (mkConst ``LeanVM.Semantics.KeccakOutLayout.even)
    | 1 => state (mkConst ``LeanVM.Semantics.KeccakOutLayout.odd)
    | 2 => state (mkConst ``LeanVM.Semantics.KeccakOutLayout.head)
    | 8 => mkConst ``LeanVM.Semantics.KeccakWrite.two
    | 9 => mkConst ``LeanVM.Semantics.KeccakWrite.value
    | w => if w.val < 8 then state (split ``LeanVM.Semantics.KeccakOutLayout.packed (w.val - 3))
        else split ``LeanVM.Semantics.KeccakWrite.cut (w.val - 10)
  mkApp2 (mkConst ``LeanVM.Semantics.KeccakFlags.mk) read write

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
  | .keccak ins outs flags =>
      mkAppN (mkConst ``Cmd.keccak) #[toTypeExpr X, tmsE ins, tmsE outs, flagsE flags]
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
