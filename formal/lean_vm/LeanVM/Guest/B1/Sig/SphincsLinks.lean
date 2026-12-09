/-
  LeanVM.Guest.B1.Sig.SphincsLinks

  `verify_sig_lean_sphincs`'s link, in pieces: the map, the cuts, the known values between pieces
  and each piece's check.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsRef
public import LeanVM.Guest.Pack.verify_sig_lean_sphincs.Core
public import LeanVM.KernelRfl
meta import LeanVM.Guest.Ref.Elab
meta import LeanVM.Guest.B1.Sig.SphincsRef

/-!
# `verify_sig_lean_sphincs`, linked in pieces

The segmented link (`LeanVM.Guest.Ref.Map.PiecesS`, `SpSeg`) of `verify_sig_lean_sphincs` against
`sphincsRef`: the segments cut into pieces (`sphSegCuts`: the head in two, FORS a tree a piece,
each layer's path and the next layer's encoding apart), the body cut where each piece's commands
end (`sphCuts`), each piece checked from the values known after the one before (`sphKs`), all
against one map, `sphMap`. The map, the body's cuts and the known values are computed when this
module is elaborated (`sph_map%`, `sph_cuts%`, `sph_ks%`: the inference `inferSeg` and the check's
walk, run on the core function read off its definition), unverified: a wrong entry can only make
a piece's check fail. A piece's check is `sphPiece`, the last one's `sphPieceLast`; each is
decided against the piece as a literal (`sphQs`, `sph_ref_pieces%`), which `sphPiece_of` and
`sphPieceLast_of` tie to the reference function by a definitional equality the kernel checks
(`kernel_rfl`). `SphincsLinks0` to `SphincsLinks7` check the pieces; `SphincsLinksAll` assembles
them.

`sphPositions` are the values the signature's decoder reads (the randomizer, each window's word,
the FORS secrets and siblings, the counters' bytes, the layers' siblings) and the names they own.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

@[expose] public section

/-- The reference function's pieces. -/
def sphQ (i : ℕ) : Seg SphName := (segPieces sphincsRef.segs sphSegCuts).getD i (.cmds [])

end

meta section

/-- The commands a top-level statement answers: a definition into an owner, or into a value of
another term, answers one; a read, a `KECCAK`, an `assert`, a range check and a `match` one. -/
def topCmds (m : Map SphName) (s : Stmt) : ℕ :=
  let assign (d : V) (t : Tm SphName) : ℕ :=
    if (m.e d.idx).2 || !(Tm.eqbS (m.h d) t) then 1 else 0
  match s with
  | .atom (.const d c) => assign d (.const c)
  | .atom (.copy d x) => assign d (m.h x)
  | .atom (.add d a b) => assign d (.add (m.h a) (m.h b))
  | .atom (.mul d a b) => assign d (.mul (m.h a) (m.h b))
  | .atom (.load ..) | .atom (.keccak ..) | .atom (.keccakMode ..) | .atom (.assertEq ..)
  | .atom (.rangeCheck ..) | .match_ .. => 1
  | _ => 0

/-- The values a top-level statement defines (their bits): a definition the check makes. -/
def topDefs (m : Map SphName) (s : Stmt) : ℕ :=
  let def_ (d : V) : ℕ := if (m.e d.idx).2 then 0 else Nat.shiftLeft 1 d.idx
  match s with
  | .atom (.const d _) => if topCmds m s = 0 then def_ d else 0
  | .atom (.copy d _) | .atom (.add d _ _) | .atom (.mul d _ _) =>
      if topCmds m s = 0 then def_ d else 0
  | _ => 0

/-- The body's cuts and the values known before each piece, by counting the commands each
top-level statement answers (`topCmds`): a run of commands' piece ends after its last command and
the definitions after it, up to the next command or call; a call's or an `assert_in_k`'s piece is
its statement. The known values grow by each piece's top-level definitions. Unverified: the
pieces' checks decide it. -/
def sphWalk (m : Map SphName) (f : Fn) (Q : List (Seg SphName)) : List ℕ × List ℕ := Id.run do
  let some K0 := m.uses 0 f.params | return ([], [])
  let mut K := K0
  let mut ks : Array ℕ := #[K0]
  let mut cuts : Array ℕ := #[]
  let mut ss := f.body
  for q in Q.dropLast do
    let mut n := 0
    match q with
    | .cmds rs =>
      let mut left := rs.length
      let mut more := true
      while more do
        match ss with
        | s :: rest =>
          let c := topCmds m s
          let special := match s with
            | .call .. | .atom (.assertInK ..) => true
            | _ => false
          if special || (left == 0 && c != 0) then more := false
          else
            left := left - c
            K := K ||| topDefs m s
            ss := rest
            n := n + 1
        | [] => more := false
    | _ =>
      ss := ss.drop 1
      n := 1
    cuts := cuts.push n
    ks := ks.push K
  return (cuts.toList, ks.toList)

deriving instance Lean.ToExpr for SphName

open Lean Elab Term

/-- The map, inferred. -/
def sphMapOf : MetaM (Map SphName × Fn) := do
  let f ← Ref.Elab.decFn ``Fn.«verify_sig_lean_sphincs».core
  return (inferSeg f sphincsRef, f)

/-- `sph_map%`: `inferSeg` of `verify_sig_lean_sphincs`'s core function and `sphincsRef`, as a
literal map. -/
syntax (name := sphMapStx) "sph_map%" : term

def elabSphMap : TermElab := fun _ _ => do
  return Ref.Elab.mapE (← sphMapOf).1

/-- `sph_cuts%`: the body's cuts. -/
syntax (name := sphCutsStx) "sph_cuts%" : term

def elabSphCuts : TermElab := fun _ _ => do
  let (m, f) ← sphMapOf
  return toExpr (sphWalk m f (segPieces sphincsRef.segs sphSegCuts)).1

/-- `sph_ks%`: the values known before each piece. -/
syntax (name := sphKsStx) "sph_ks%" : term

def elabSphKs : TermElab := fun _ _ => do
  let (m, f) ← sphMapOf
  return toExpr (sphWalk m f (segPieces sphincsRef.segs sphSegCuts)).2

/-- The term of a segment. -/
def segE (q : Seg SphName) : Expr :=
  let ty := toTypeExpr SphName
  let tmTy := mkApp (mkConst ``Tm) ty
  match q with
  | .cmds cs => mkApp2 (mkConst ``LeanVM.Guest.Ref.Seg.cmds) ty
      (Ref.Elab.listE (mkApp (mkConst ``Cmd) ty) (cs.map Ref.Elab.cmdE))
  | .call f a r => mkApp4 (mkConst ``LeanVM.Guest.Ref.Seg.call) ty (mkNatLit f)
      (Ref.Elab.listE tmTy (a.map Ref.Elab.tmE)) (Ref.Elab.listE ty (r.map toExpr))
  | .inK a b => mkApp3 (mkConst ``LeanVM.Guest.Ref.Seg.inK) ty (Ref.Elab.tmE a) (Ref.Elab.tmE b)

/-- `sph_ref_pieces%`: the reference function's pieces, as a literal. -/
syntax (name := sphRefPiecesStx) "sph_ref_pieces%" : term

def elabSphRefPieces : TermElab := fun _ _ => do
  return Ref.Elab.listE (mkApp (mkConst ``LeanVM.Guest.Ref.Seg) (toTypeExpr SphName))
    ((segPieces sphincsRef.segs sphSegCuts).map segE)

/-- `sph_positions%`: the values owning the names the signature's decoder reads, in chunks of
`256` joined by `flatR`. -/
syntax (name := sphPositionsStx) "sph_positions%" : term

def elabSphPositions : TermElab := fun _ _ => do
  let (m, _) ← sphMapOf
  let pos := m.ent.zipIdx.filterMap fun ((t, b), k) => match t, b with
    | .v x, true => match x with
      | .rand .. | .fwin .. | .fsec .. | .fsib .. | .ctr .. | .lwin .. | .lsib .. | .unMark =>
          some (k, x)
      | _ => none
    | _, _ => none
  let ty := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Nat) (toTypeExpr SphName)
  let es := pos.map fun (k, x) =>
    mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``Nat) (toTypeExpr SphName) (mkNatLit k)
      (toExpr x)
  let chunks := (List.range ((es.length + 255) / 256)).map fun j => (es.drop (256 * j)).take 256
  return mkApp2 (mkConst ``Core.flatR [.zero]) ty
    (Ref.Elab.listE (mkApp (mkConst ``List [.zero]) ty) (chunks.map (Ref.Elab.listE ty)))

end

attribute [local term_elab sphMapStx] elabSphMap
attribute [local term_elab sphCutsStx] elabSphCuts
attribute [local term_elab sphKsStx] elabSphKs
attribute [local term_elab sphRefPiecesStx] elabSphRefPieces
attribute [local term_elab sphPositionsStx] elabSphPositions

@[expose] public section

/-- `verify_sig_lean_sphincs`'s map, computed at elaboration. -/
noncomputable def sphMap : Map SphName := sph_map%

/-- The body's cuts, computed at elaboration. -/
def sphCuts : List ℕ := sph_cuts%

/-- The values known before each piece, computed at elaboration. -/
def sphKs : List ℕ := sph_ks%

/-- The number of pieces but the last. -/
def sphN : ℕ := sphCuts.length

/-- Piece `i` of the body. -/
noncomputable def sphP (i : ℕ) : List Stmt := (cutAt sphCuts Fn.«verify_sig_lean_sphincs».core.body).getD i []

/-- The reference function's pieces, as literals. -/
noncomputable def sphQs : List (Seg SphName) := sph_ref_pieces%

/-- Piece `i`'s check against the segment `q`. -/
noncomputable def sphPieceQ (i : ℕ) (q : Seg SphName) : Bool :=
  sphMap.pieceOk (sphKs.getD i 0) (sphKs.getD (i + 1) 0) (sphP i) q

/-- Piece `i`'s check. -/
noncomputable def sphPiece (i : ℕ) : Bool := sphPieceQ i (sphQ i)

/-- The last piece's check against the segment `q`: the root's check and the return. -/
noncomputable def sphPieceLastQ (q : Seg SphName) : Bool :=
  match q with
  | .cmds rs => sphMap.body (sphKs.getD sphN 0) (sphP sphN) rs sphincsRef.rets
  | _ => false

/-- The last piece's check. -/
noncomputable def sphPieceLast : Bool := sphPieceLastQ (sphQ sphN)

theorem sphPieceLast_of (hq : sphQ sphN = (sfx sphQs sphN).headD (.cmds []))
    (h : sphPieceLastQ ((sfx sphQs sphN).headD (.cmds [])) = true) :
    sphPieceLast = true := by
  rw [sphPieceLast, hq, h]

theorem sphPiece_of {i : ℕ} (hq : sphQ i = (sfx sphQs i).headD (.cmds []))
    (h : sphPieceQ i ((sfx sphQs i).headD (.cmds [])) = true) :
    sphPiece i = true := by
  rw [sphPiece, hq, h]

/-- The values the signature's decoder reads and the names they own. -/
noncomputable def sphPositions : List (ℕ × SphName) := sph_positions%

end
end LeanVM.Guest.B1.Sig
