/-
  LeanVM.Guest.B1.Sig.SpWotsLinks

  `sp_wots`'s link, in pieces: the map, the cuts and each piece's check.
-/

module

public import LeanVM.Guest.B1.Sig.SpWotsRef
public import LeanVM.Guest.Pack.sp_wots.Core
public import LeanVM.KernelRfl
meta import LeanVM.Guest.Ref.Elab
meta import LeanVM.Guest.B1.Sig.SpWotsRef

/-!
# `sp_wots`, linked in pieces

The link check (`LeanVM.Guest.Ref.Link`) of `sp_wots` against `spWotsRef`, too large for one kernel
evaluation, in pieces (`Map.Pieces`): the body cut before each digit group's hint (`spCuts`), the
commands before each group's range check (`spRefCuts`), all against one map, `spMap`. The map is
computed when this module is elaborated (`sp_wots_map%`: the inference `infer` run on the core
function read off its definition, `LeanVM.Guest.Ref.Elab`), unverified: a wrong entry can only make
a piece's check fail. Each piece but the first starts from the values every group reads known
(`spKc`: the parameters, the padding run, the powers and the zero cells, set before the first
`match`). A piece's check is `spPiece`, the last one's `spPieceLast`; each is decided against the
piece's commands as a literal (`spQs`, written at elaboration, `sp_ref_pieces%`), which `spPiece_of`
and `spPieceLast_of` tie to the reference function by a definitional equality the kernel checks
(`kernel_rfl`): the kernel evaluates the reference function's template once, outside the check.
`SpWotsLinks0` to `SpWotsLinks4` check the pieces, one declaration each; `SpWotsLinksAll`
assembles them.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

meta section

deriving instance Lean.ToExpr for SpName

/-- `sp_ref_pieces%`: `spWotsRef`'s commands in their pieces, as a literal. -/
syntax (name := spRefPiecesStx) "sp_ref_pieces%" : term

open Lean Elab Term in
def elabSpRefPieces : TermElab := fun _ _ => do
  let ty := mkApp (mkConst ``Cmd) (toTypeExpr SpName)
  return Ref.Elab.listE (mkApp (mkConst ``List [.zero]) ty)
    ((cutAt spRefCuts spWotsRef.body).map fun q => Ref.Elab.listE ty (q.map Ref.Elab.cmdE))

/-- `sp_wots_map%`: `infer` of `sp_wots`'s core function and `spWotsRef`, as a literal map. -/
syntax (name := spWotsMapStx) "sp_wots_map%" : term

open Lean Elab Term in
def elabSpWotsMap : TermElab := fun _ _ => do
  return Ref.Elab.mapE (infer (← Ref.Elab.decFn ``Fn.«sp_wots».core) spWotsRef)

/-- `sp_positions%`: the values owning the names the signature's decoder reads, each group's
word and each arm's chain starts, as `infer` names them, in chunks of `256` joined by `flatR`. -/
syntax (name := spPositionsStx) "sp_positions%" : term

open Lean Elab Term in
def elabSpPositions : TermElab := fun _ _ => do
  let m := infer (← Ref.Elab.decFn ``Fn.«sp_wots».core) spWotsRef
  let pos := m.ent.zipIdx.filterMap fun ((t, b), k) => match t, b with
    | .v (.group p), true => some (k, SpName.group p)
    | .v (.start i a j), true => some (k, SpName.start i a j)
    | _, _ => none
  let ty := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Nat) (toTypeExpr SpName)
  let es := pos.map fun (k, x) =>
    mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``Nat) (toTypeExpr SpName) (mkNatLit k)
      (toExpr x)
  let chunks := (List.range ((es.length + 255) / 256)).map fun j => (es.drop (256 * j)).take 256
  return mkApp2 (mkConst ``Core.flatR [.zero]) ty
    (Ref.Elab.listE (mkApp (mkConst ``List [.zero]) ty) (chunks.map (Ref.Elab.listE ty)))

end

attribute [local term_elab spPositionsStx] elabSpPositions
attribute [local term_elab spWotsMapStx] elabSpWotsMap
attribute [local term_elab spRefPiecesStx] elabSpRefPieces

@[expose] public section

/-- `sp_wots`'s map, computed at elaboration. -/
noncomputable def spMap : Map SpName := sp_wots_map%

/-- The body's pieces: the first group with what precedes it, each other group, the rest. -/
def spCuts : List ℕ := 25 :: List.replicate 23 5

/-- The values every group reads known: the first `32`. -/
def spKc : ℕ := 2 ^ 32 - 1

/-- The known values after the parameters. -/
noncomputable def spK0 : ℕ := (spMap.uses 0 Fn.«sp_wots».core.params).getD 0

/-- Piece `i` of the body. -/
noncomputable def spP (i : ℕ) : List Stmt := (cutAt spCuts Fn.«sp_wots».core.body).getD i []

/-- Piece `i` of the commands. -/
def spQ (i : ℕ) : List (Cmd SpName) := (cutAt spRefCuts spWotsRef.body).getD i []

/-- The commands' pieces, as literals. -/
noncomputable def spQs : List (List (Cmd SpName)) := sp_ref_pieces%

/-- Piece `i`'s check against the commands `q`, `i < 24`. -/
noncomputable def spPieceQ (i : ℕ) (q : List (Cmd SpName)) : Bool :=
  spMap.segOk (if i = 0 then spK0 else spKc) spKc (spP i) q

/-- Piece `i`'s check, `i < 24`. -/
noncomputable def spPiece (i : ℕ) : Bool := spPieceQ i (spQ i)

/-- The last piece's check against the commands `q`: the codeword's checks and the leaf. -/
noncomputable def spPieceLastQ (q : List (Cmd SpName)) : Bool :=
  spMap.body spKc (spP 24) q spWotsRef.rets

/-- The last piece's check. -/
noncomputable def spPieceLast : Bool := spPieceLastQ (spQ 24)

/-- The values the signature's decoder reads and the names they own: each group's word, and in
each arm each chain's start. -/
noncomputable def spPositions : List (ℕ × SpName) := sp_positions%

theorem spPiece_of {i : ℕ} (hq : spQ i = (sfx spQs i).headD [])
    (h : spPieceQ i ((sfx spQs i).headD []) = true) :
    spPiece i = true := by
  rw [spPiece, hq, h]

theorem spPieceLast_of (hq : spQ 24 = (sfx spQs 24).headD [])
    (h : spPieceLastQ ((sfx spQs 24).headD []) = true) :
    spPieceLast = true := by
  rw [spPieceLast, hq, h]

end
end LeanVM.Guest.B1.Sig
