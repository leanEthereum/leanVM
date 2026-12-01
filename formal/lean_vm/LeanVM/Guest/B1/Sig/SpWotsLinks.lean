/-
  LeanVM.Guest.B1.Sig.SpWotsLinks

  `sp_wots`'s link, in pieces: the map, the cuts and each piece's check.
-/

module

public import LeanVM.Guest.B1.Sig.SpWotsRef
public import LeanVM.Guest.Pack.sp_wots.Core
public import LeanVM.Guest.Fast.SpWotsTables
public import LeanVM.Guest.Fast.Numbers
public import LeanVM.Guest.KernelRfl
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
(`spKc`: the parameters, `at`, `powers`, the first group's word, its range check, the padding run
and the constant set before the first `match`). A piece's check is `spPiece`, the last one's
`spPieceLast`; each is decided against the piece's commands as a literal (`spQs`, written at
elaboration, `sp_ref_pieces%`), which `spPiece_of` and `spPieceLast_of` tie to the reference
function by a definitional equality the kernel checks (`kernel_rfl`): the kernel evaluates the
reference function's template once, outside the check.

`spPositions` are the values the decoder reads (each group's digit word at `spDg + p`, each arm's
chains' starts at the group's base `spBase` plus `spOff`, as `Guest/Fast/` reads them), which own
the names of the reference function's hints there. `SpWotsLinks0` to `SpWotsLinks2` check the
pieces, one declaration each, and the owners; `SpWotsLinksAll` assembles them.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Guest.Ref
open LeanVM.Guest.Fast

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

end

attribute [local term_elab spWotsMapStx] elabSpWotsMap
attribute [local term_elab spRefPiecesStx] elabSpRefPieces

@[expose] public section

/-- `sp_wots`'s map, computed at elaboration. -/
noncomputable def spMap : Map SpName := sp_wots_map%

/-- The body's pieces: what precedes the dispatches with the first group's, each other group's,
the rest: the copies (`2`), the powers (`10`), the hints (`22`), the range checks (`2` each), the
padding run (`5`), the hoisted constant and the first `match`. -/
def spCuts : List ℕ := 85 :: List.replicate 21 1

/-- The values every group reads known: the first `27`. -/
def spKc : ℕ := 2 ^ 27 - 1

/-- The known values after the parameters. -/
noncomputable def spK0 : ℕ := (spMap.uses 0 Fn.«sp_wots».core.params).getD 0

/-- Piece `i` of the body. -/
noncomputable def spP (i : ℕ) : List Stmt := (cutAt spCuts Fn.«sp_wots».core.body).getD i []

/-- Piece `i` of the commands. -/
def spQ (i : ℕ) : List (Cmd SpName) := (cutAt spRefCuts spWotsRef.body).getD i []

/-- The commands' pieces, as literals. -/
noncomputable def spQs : List (List (Cmd SpName)) := sp_ref_pieces%

/-- Piece `i`'s check against the commands `q`, `i < 22`. -/
noncomputable def spPieceQ (i : ℕ) (q : List (Cmd SpName)) : Bool :=
  spMap.segOk (if i = 0 then spK0 else spKc) spKc (spP i) q

/-- Piece `i`'s check, `i < 22`. -/
noncomputable def spPiece (i : ℕ) : Bool := spPieceQ i (spQ i)

/-- The last piece's check against the commands `q`: the codeword's checks and the leaf. -/
noncomputable def spPieceLastQ (q : List (Cmd SpName)) : Bool :=
  spMap.body spKc (spP 22) q spWotsRef.rets

/-- The last piece's check. -/
noncomputable def spPieceLast : Bool := spPieceLastQ (spQ 22)

theorem spPiece_of {i : ℕ} (hq : spQ i = (sfx spQs i).headD [])
    (h : spPieceQ i ((sfx spQs i).headD []) = true) :
    spPiece i = true := by
  rw [spPiece, hq, h]

theorem spPieceLast_of (hq : spQ 22 = (sfx spQs 22).headD [])
    (h : spPieceLastQ ((sfx spQs 22).headD []) = true) :
    spPieceLast = true := by
  rw [spPieceLast, hq, h]

/-- The values the signature's decoder reads and the names they own: group `p`'s digit word, and
in each of its `64` arms `k` each chain's start. -/
def spPositions : List (ℕ × SpName) :=
  (List.range 22).flatMap fun p => (spDg + p, .group p) ::
    (List.range 64).flatMap fun k => (List.range (spN p)).map fun r =>
      (spBase.getD p 0 + spOff p r k, spStartN (3 * p + r) k)

end
end LeanVM.Guest.B1.Sig
