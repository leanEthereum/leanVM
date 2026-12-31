/-
  LeanVM.Guest.B1.Sig.SpLayerLinks

  `sp_layer`'s link, in pieces: the map, the cuts and each piece's check.
-/

module

public import LeanVM.Guest.B1.Sig.SpLayerRef
public import LeanVM.Guest.B1.Sig.SpNameToExpr
public import LeanVM.Guest.Ref.Link
public import LeanVM.Guest.Pack.sp_layer.Core
public import LeanVM.KernelRfl
meta import LeanVM.Guest.Ref.Elab
meta import LeanVM.Guest.B1.Sig.XmssInfer
meta import LeanVM.Guest.B1.Sig.SpLayerRef
meta import LeanVM.Guest.B1.Sig.SpNameToExpr

/-!
# `sp_layer`, linked in pieces

The link check (`LeanVM.Guest.Ref.Link`) of `sp_layer` against `spLayerRef`, too large for one
kernel evaluation, in pieces (`Map.Pieces`): the prologue with the first four digits' `match`es,
then four digits a piece, the unread constant the compiler leaves before digit `32` with the four
after it, and the rest (`slCuts`), the commands likewise (`slRefCuts`), all against one map, `slMap`.
The map is computed when this module is elaborated (`sp_layer_map%`: the inference `inferA` on the
core function read off its definition), unverified: a wrong entry can only make a piece's check
fail. Each piece but the first starts from the values the first leaves known (`slKc`,
`sp_layer_kc%`). A piece's check is `slPiece`, the last one's `slPieceLast`, each with the
commands' having no call; each is decided against the piece's commands as a literal (`slQs`,
`sp_layer_ref_pieces%`), which `slPiece_of` and `slPieceLast_of` tie to the reference function by
a definitional equality the kernel checks (`kernel_rfl`). The owners are distinct by their names'
numbers ascending (`LeanVM.Guest.Ref.ascending`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref

meta section

/-- The body's cuts (`slCuts`). -/
def slCutsM : List Nat := 141 :: List.replicate 7 4 ++ [5, 4]

/-- The commands' cuts (`slRefCuts`). -/
def slRefCutsM : List Nat := 85 :: List.replicate 7 4 ++ [4, 4]

/-- `sp_layer_map%`: `inferA` of `sp_layer`'s core function and `spLayerRef`, as a literal map. -/
syntax (name := spLayerMapStx) "sp_layer_map%" : term

open Lean Elab Term in
def elabSpLayerMap : TermElab := fun _ _ => do
  return Ref.Elab.mapE (inferA (← Ref.Elab.decFn ``Fn.«sp_layer».core) spLayerRef)

/-- `sp_layer_ref_pieces%`: `spLayerRef`'s commands cut at `slRefCutsM`, as a literal. -/
syntax (name := spLayerRefPiecesStx) "sp_layer_ref_pieces%" : term

open Lean Elab Term in
def elabSpLayerRefPieces : TermElab := fun _ _ => do
  let ty := mkApp (mkConst ``Cmd) (toTypeExpr LName)
  return Ref.Elab.listE (mkApp (mkConst ``List [.zero]) ty)
    ((cutAt slRefCutsM spLayerRef.body).map fun q => Ref.Elab.listE ty (q.map Ref.Elab.cmdE))

/-- `sp_layer_kc%`: the values known after the first piece, as a literal. -/
syntax (name := spLayerKcStx) "sp_layer_kc%" : term

open Lean Elab Term in
def elabSpLayerKc : TermElab := fun _ _ => do
  let f ← Ref.Elab.decFn ``Fn.«sp_layer».core
  let A := (inferA f spLayerRef).arr
  let some K0 := usesA A 0 f.params | throwError "sp_layer_kc%: the parameters"
  match stmtsA A K0 ((cutAt slCutsM f.body).headD []) ((cutAt slRefCutsM spLayerRef.body).headD []) with
  | some (K, []) => return mkNatLit K
  | _ => throwError "sp_layer_kc%: the first piece fails"

end

attribute [local term_elab spLayerMapStx] elabSpLayerMap
attribute [local term_elab spLayerRefPiecesStx] elabSpLayerRefPieces
attribute [local term_elab spLayerKcStx] elabSpLayerKc

@[expose] public section

/-- `sp_layer`'s map, computed at elaboration. -/
noncomputable def slMap : Map LName := sp_layer_map%

/-- The body's pieces: the encoding, the hints and the digits' range checks with the first four digits;
four digits a piece, the constant the compiler leaves unread before digit `32` with the four after it;
the rest, the encoding's word and the key's blocks. -/
def slCuts : List ℕ := 141 :: List.replicate 7 4 ++ [5, 4]

/-- The commands' pieces, cut as the body. -/
def slRefCuts : List ℕ := 85 :: List.replicate 7 4 ++ [4, 4]

/-- The values every piece after the first reads known: the first's, computed at elaboration. -/
def slKc : ℕ := sp_layer_kc%

/-- The known values after the parameters. -/
noncomputable def slK0 : ℕ := (slMap.uses 0 Fn.«sp_layer».core.params).getD 0

/-- Piece `i` of the body. -/
noncomputable def slP (i : ℕ) : List Stmt := (cutAt slCuts Fn.«sp_layer».core.body).getD i []

/-- Piece `i` of the commands. -/
def slQ (i : ℕ) : List (Cmd LName) := (cutAt slRefCuts spLayerRef.body).getD i []

/-- The commands' pieces, as literals. -/
noncomputable def slQs : List (List (Cmd LName)) := sp_layer_ref_pieces%

/-- Piece `i`'s check against the commands `q`, `i < 10`, which call nothing. -/
noncomputable def slPieceQ (i : ℕ) (q : List (Cmd LName)) : Bool :=
  slMap.segOk (if i = 0 then slK0 else slKc) slKc (slP i) q && Cmd.noCalls q

/-- Piece `i`'s check, `i < 10`. -/
noncomputable def slPiece (i : ℕ) : Bool := slPieceQ i (slQ i)

/-- The last piece's check against the commands `q`, which call nothing: the key and the returned
words. -/
noncomputable def slPieceLastQ (q : List (Cmd LName)) : Bool :=
  slMap.body slKc (slP 10) q spLayerRef.rets && Cmd.noCalls q

/-- The last piece's check. -/
noncomputable def slPieceLast : Bool := slPieceLastQ (slQ 10)

theorem slPiece_of {i : ℕ} (hq : slQ i = (sfx slQs i).headD [])
    (h : slPieceQ i ((sfx slQs i).headD []) = true) : slPiece i = true := by
  rw [slPiece, hq, h]

/-- A piece's check, in its parts (unfolded by rewriting: the kernel would evaluate the check). -/
theorem slPiece_parts {i : ℕ} (h : slPiece i = true) :
    slMap.segOk (if i = 0 then slK0 else slKc) slKc (slP i) (slQ i) = true ∧ Cmd.noCalls (slQ i) = true := by
  rwa [slPiece, slPieceQ, Bool.and_eq_true] at h

/-- The last piece's check, in its parts. -/
theorem slPieceLast_parts (h : slPieceLast = true) :
    slMap.body slKc (slP 10) (slQ 10) spLayerRef.rets = true ∧ Cmd.noCalls (slQ 10) = true := by
  rwa [slPieceLast, slPieceLastQ, Bool.and_eq_true] at h

theorem slPieceLast_of (hq : slQ 10 = (sfx slQs 10).headD [])
    (h : slPieceLastQ ((sfx slQs 10).headD []) = true) : slPieceLast = true := by
  rw [slPieceLast, hq, h]

end
end LeanVM.Guest.B1.Sig
