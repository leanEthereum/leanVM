/-
  LeanVM.Guest.B1.Sig.XmssLinks

  `verify_lean_xmss`'s link, in pieces: the segment, the map, the cuts and each piece's check.
-/

module

public import LeanVM.Guest.B1.Sig.XmssRef
public import LeanVM.Guest.B1.Sig.LxLink
public import LeanVM.Guest.Pack.main_loop2.Core
public import LeanVM.KernelRfl
public import LeanVM.Guest.CoreRef
meta import LeanVM.Guest.Ref.Elab
meta import LeanVM.Guest.B1.Sig.XmssRef
meta import LeanVM.Guest.B1.Sig.LxLink
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop2

/-!
# `verify_lean_xmss`, linked in pieces

`xSeg` is the check as `main_loop2` inlines it: its statements from `p_lo`'s load up to the
counter's step (`s5#0`), which fall through to the rest of the loop's body. The link
(`LeanVM.Guest.Ref.Link`) of the segment against `lxRef`'s commands is too large for one kernel
evaluation; it is checked in pieces (`Map.Chain`, `B1/Sig/LxLink.lean`): the prologue up to the
first digit dispatch, that dispatch, then each next digit dispatch with what precedes it, the
leaf's dispatch with what precedes it, each path window (its bound, its range check and its
dispatch), and the root's loads (`xCuts`), against the commands cut likewise (`lxRefCuts`).

Everything the kernel would recompute is computed when this module is elaborated and written as
literal data, unverified: the map (`lx_map%`: the inference `infer` run on the segment, after
naming `main_loop2`'s values before the check `pre k` and the hinted shifts `his[w]`, which the segment
reads first through arithmetic), the cuts (`lx_cuts%`), the values known between pieces
(`lx_ks%`, each the set the previous piece leaves) and the commands' pieces (`lx_ref_pieces%`,
tied to `lxRef` by `kernel_rfl`). A wrong datum can only make a piece's check fail.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

meta section

deriving instance Lean.ToExpr for LxName

open Lean Elab Term Meta

/-- The number a term (`pos%`, `span%`, `val%`) elaborates to. -/
def lxNat (s : Syntax) : TermElabM ℕ := do
  let e ← instantiateMVars (← elabTerm s (some (mkConst ``Nat)))
  let e := if e.isAppOfArity ``OfNat.ofNat 3 then e.appFn!.appArg! else e
  let some n := e.rawNatLit? | throwError "lx: not a numeral: {e}"
  return n

/-- The elements of a list term, undecoded. -/
partial def lxListE (e : Expr) : MetaM (List Expr) := do
  match e.getAppFnArgs with
  | (``List.cons, #[_, h, t]) => return h :: (← lxListE t)
  | (``List.nil, #[_]) => return []
  | (``HAppend.hAppend, #[_, _, _, _, a, b]) => return (← lxListE a) ++ (← lxListE b)
  | (``Core.flatR, #[_, cs]) => return (← (← lxListE cs).mapM lxListE).flatten
  | _ => match e with
    | .const n _ =>
        let some v := (← getEnv).find? n |>.bind (·.value?) | throwError "lxListE: {n}"
        lxListE v
    | .mdata _ e => lxListE e
    | _ => throwError "lxListE: {e.getAppFn}"

/-- A value. -/
def lxV (e : Expr) : MetaM V := do
  match e.getAppFnArgs with
  | (``V.n, #[k]) => return V.n (← Ref.Elab.decNat k)
  | _ => throwError "lxV: {e}"

/-- A statement of the segment: atoms and `match`es. -/
partial def lxStmt (e : Expr) : MetaM Stmt := do
  match e.getAppFnArgs with
  | (``Stmt.atom, #[a]) => return .atom (← Ref.Elab.decAtom a)
  | (``Stmt.match_, #[x, arms]) =>
      return .match_ (← lxV x) (← Ref.Elab.decList (Ref.Elab.decList lxStmt) arms)
  | _ => throwError "lxStmt: {e.getAppFn}"

/-- The segment of `main_loop2`'s body of `len` statements from `lo`, as a function of its first
`lxPreN` values. -/
def lxSegFn (lo len : ℕ) : MetaM Fn := do
  let some v := (← getEnv).find? ``Fn.«main_loop2».core |>.bind (·.value?) | throwError "lxSegFn"
  let (``Fn.mk, #[f, _, b]) := v.getAppFnArgs | throwError "lxSegFn: {v.getAppFn}"
  let ss ← (((← lxListE b).drop lo).take len).mapM lxStmt
  return ⟨← Ref.Elab.decNat f, (List.range lxPreN).map .n, ss⟩

/-- The map inferred on the segment, the values `seeds` named by the names `ns`: the values below
the first seed as a first inference gives them, the seeds, then the inference again past them, so
that the definitions reading a seed read its name. -/
def lxInfer (f : Fn) (seeds : List V) (ns : List LxName) : Map LxName :=
  let a1 := (((⟨[], 0, 0⟩ : Acc LxName).names f.params (lxRef.params.map .v)).stmts f.body
    lxRef.body).1
  let lo := (seeds.map (·.idx)).foldl min a1.n
  let pre := (List.range lo).map a1.entry
  let used := pre.foldl (fun u e => match e.bind ownerCode with
    | some c => u ||| 1 <<< c
    | none => u) 0
  let a2 := (⟨pre.reverse, lo, used⟩ : Acc LxName).names seeds (ns.map .v)
  match (a2.stmts f.body lxRef.body).1 with
  | ⟨rev, _, _⟩ => Map.ofList (rev.reverse.map (·.getD (.const 0, false)))

/-- The segment's pieces: before the first `match`, that `match`, then up to each next `match`
included (a digit group's, the leaf's, a window's), the rest. -/
def lxCutsOf (ss : List Stmt) : List ℕ :=
  let ms := (List.range ss.length).filter fun i =>
    match ss.getD i (.ret []) with
    | .match_ .. => true
    | _ => false
  let m := fun j => ms.getD j 0
  m 0 :: 1 :: (List.range 29).map fun j => m (j + 1) - m j

/-- The known values before each piece: the parameters', then, after each piece, those its
top-level statements read or define (a `match`'s selector, every value of an atom but a hint),
which a piece that answers its commands leaves known; read off the statements, not by running the
check. -/
def lxKsOf (f : Fn) (cuts : List ℕ) : List (List ℕ) :=
  let top := fun (ss : List Stmt) => ss.flatMap fun
    | .atom (.hint _) => []
    | .atom a => a.vals.map (·.idx)
    | .match_ x _ => [x.idx]
    | _ => []
  let go := fun (acc : List (List ℕ)) (ss : List Stmt) =>
    ((acc.headD []) ++ top ss).eraseDups.mergeSort :: acc
  ((cutAt cuts f.body).foldl go [f.params.map (·.idx)]).reverse

/-- The segment and its map. -/
def lxSeg (lo len : Syntax) (seeds : Array Syntax) : TermElabM (Fn × Map LxName) := do
  let g ← lxSegFn (← lxNat lo) (← lxNat len)
  let hs ← seeds.mapM lxNat
  return (g, lxInfer g (hs.toList.map .n) ((List.range hs.size).map .his))

/-- `lx_map% lo len seeds`: the inferred map, as a literal. -/
syntax (name := lxMapStx) "lx_map% " term:max term:max "[" term,* "]" : term

def elabLxMap : TermElab := fun stx _ => do
  let (_, m) ← lxSeg stx[1] stx[2] stx[4].getSepArgs
  return Ref.Elab.mapE m

/-- `lx_cuts% lo len`: the segment's cuts, as a literal. -/
syntax (name := lxCutsStx) "lx_cuts% " term:max term:max : term

def elabLxCuts : TermElab := fun stx _ => do
  let g ← lxSegFn (← lxNat stx[1]) (← lxNat stx[2])
  return toExpr (lxCutsOf g.body)

/-- `lx_ks% lo len seeds`: the values known before each piece, as literal lists. -/
syntax (name := lxKsStx) "lx_ks% " term:max term:max "[" term,* "]" : term

def elabLxKs : TermElab := fun stx _ => do
  let (g, m) ← lxSeg stx[1] stx[2] stx[4].getSepArgs
  return toExpr (lxKsOf g (lxCutsOf g.body))

/-- `lx_ref_pieces%`: `lxRef`'s commands in their pieces, as a literal. -/
syntax (name := lxRefPiecesStx) "lx_ref_pieces%" : term

def elabLxRefPieces : TermElab := fun _ _ => do
  let ty := mkApp (mkConst ``Cmd) (toTypeExpr LxName)
  return Ref.Elab.listE (mkApp (mkConst ``List [.zero]) ty)
    ((cutAt lxRefCuts lxRef.body).map fun q => Ref.Elab.listE ty (q.map Ref.Elab.cmdE))

end

attribute [local term_elab lxMapStx] elabLxMap
attribute [local term_elab lxCutsStx] elabLxCuts
attribute [local term_elab lxKsStx] elabLxKs
attribute [local term_elab lxRefPiecesStx] elabLxRefPieces

@[expose] public section

/-- Where the check starts in `main_loop2`'s body: `p_lo`'s load. -/
def xLo : ℕ := pos% «main_loop2» "p_lo"

/-- The check's statements: up to the counter's step. -/
def xLen : ℕ := span% «main_loop2» "p_lo" "s5#0"

/-- **The leanXMSS check in `main_loop2`**: its statements from `p_lo`'s load to the counter's
step. -/
noncomputable def xSeg : List Stmt := (Fn.«main_loop2».core.body.drop xLo).take xLen

/-- The check's map, computed at elaboration. -/
noncomputable def lxMap : Map LxName :=
  lx_map% (pos% «main_loop2» "p_lo") (span% «main_loop2» "p_lo" "s5#0")
    [val% «main_loop2» "his[0]", val% «main_loop2» "his[1]", val% «main_loop2» "his[2]",
      val% «main_loop2» "his[3]", val% «main_loop2» "his[4]"]

/-- The segment's cuts. -/
def xCuts : List ℕ := lx_cuts% (pos% «main_loop2» "p_lo") (span% «main_loop2» "p_lo" "s5#0")

/-- The values known before each piece. -/
def xKs : List (List ℕ) :=
  lx_ks% (pos% «main_loop2» "p_lo") (span% «main_loop2» "p_lo" "s5#0")
    [val% «main_loop2» "his[0]", val% «main_loop2» "his[1]", val% «main_loop2» "his[2]",
      val% «main_loop2» "his[3]", val% «main_loop2» "his[4]"]

/-- Piece `i` of the segment. -/
noncomputable def xP (i : ℕ) : List Stmt := (cutAt xCuts xSeg).getD i []

/-- Piece `i` of the commands. -/
def xQ (i : ℕ) : List (Cmd LxName) := (cutAt lxRefCuts lxRef.body).getD i []

/-- The commands' pieces, as literals. -/
noncomputable def xQs : List (List (Cmd LxName)) := lx_ref_pieces%

/-- Piece `i`'s check against the commands `q`. -/
noncomputable def xPieceQ (i : ℕ) (q : List (Cmd LxName)) : Bool :=
  lxMap.segOk (bitsOf (xKs.getD i [])) (bitsOf (xKs.getD (i + 1) [])) (xP i) q

/-- Piece `i`'s check. -/
noncomputable def xPiece (i : ℕ) : Bool := xPieceQ i (xQ i)

theorem xPiece_of {i : ℕ} (hq : xQ i = (sfx xQs i).headD [])
    (h : xPieceQ i ((sfx xQs i).headD []) = true) : xPiece i = true := by
  rw [xPiece, hq, h]

end
end LeanVM.Guest.B1.Sig
