/-
  LeanVM.Guest.B1.Sig.XmssLinks

  `verify_lean_xmss`'s link, in pieces: its statements in `main_loop3`, the map, the cuts and each
  piece's check.
-/

module

public import LeanVM.Guest.B1.Sig.XmssRef
public import LeanVM.Guest.Ref.Link
public import LeanVM.Guest.B1.Sig.Owners
public import LeanVM.Guest.B1.Sig.XmssSeg
public import LeanVM.Guest.Pack.main_loop3.Core
public import LeanVM.KernelRfl
meta import LeanVM.Guest.Ref.Elab
meta import LeanVM.Guest.B1.Sig.XmssInfer
meta import LeanVM.Guest.B1.Sig.XmssRef
meta import LeanVM.Guest.B1.Sig.Owners
meta import LeanVM.Guest.B1.Sig.XmssSeg
meta import LeanVM.Guest.B1.Sig.XNameToExpr

/-!
# `verify_lean_xmss`, linked in pieces

`verify_lean_xmss(signer)` is inline in `main_loop3`: its statements `xSeg`, from the claim's
cells' hint to the last window's dispatch, read the values defined before them that `xPre` lists (`XmssSeg`). The link
check (`LeanVM.Guest.Ref.Link`) of `xSeg` against `xmssRef` is too large for one kernel evaluation,
so it is checked in pieces (`Map.segOk`): the statements cut after the digest, before each digit
group's `match`, before the one-time key's blocks and before each window (`xCuts`); the commands
likewise (`xRefCuts`), all against one map, `xMap`. The map is computed when this module is elaborated
(`xmss_map%`: the inference `inferA` run on the statements read off `main_loop3`'s definition, as a
function of the values `xPre`), unverified: a wrong entry can only make a piece's check fail. Piece
`i` starts from the values `xKs[i]` known and leaves those of `xKs[i + 1]` known (`xmss_ks%`, the
values each piece leaves known, computed at elaboration). A piece's check is `xPiece`; each is
decided against the piece's commands as a literal (`xQs`, `xmss_ref_pieces%`), which `xPiece_of`
ties to the reference commands by a definitional equality the kernel checks (`kernel_rfl`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref

meta section

/-- `xSeg`, read off `main_loop3`'s definition. -/
def xSegM : Lean.MetaM (List Stmt) := do
  let f ← Ref.Elab.decFn ``Fn.«main_loop3».core
  return (f.body.drop xPP).take (xEndPos - xPP)

/-- The function of the segment: the values it starts from its parameters. -/
def xFnOf (ss : List Stmt) : Fn := ⟨43, xPre, ss ++ [.ret []]⟩

/-- The reference commands as a function of those words. -/
def xFuncM : Func XName := ⟨xPreNames, xmssRef, []⟩

syntax (name := xmssMapStx) "xmss_map%" : term

open Lean Elab Term in
def elabXmssMap : TermElab := fun _ _ => do
  return Ref.Elab.mapE (inferA (xFnOf (← xSegM)) xFuncM)

/-- `xmss_ref_pieces%`: `xmssRef`'s commands cut at `xRefCuts`, as a literal. -/
syntax (name := xmssRefPiecesStx) "xmss_ref_pieces%" : term

open Lean Elab Term in
def elabXmssRefPieces : TermElab := fun _ _ => do
  let ty := mkApp (mkConst ``Cmd) (toTypeExpr XName)
  return Ref.Elab.listE (mkApp (mkConst ``List [.zero]) ty)
    ((cutAt xRefCuts xmssRef).map fun q => Ref.Elab.listE ty (q.map Ref.Elab.cmdE))

/-- `xmss_ks%`: the values known before each piece and after the last, as a literal. -/
syntax (name := xmssKsStx) "xmss_ks%" : term

open Lean Elab Term in
def elabXmssKs : TermElab := fun _ _ => do
  let ss ← xSegM
  let A := (inferA (xFnOf ss) xFuncM).arr
  let some K0 := usesA A 0 xPre | throwError "xmss_ks%: the starting values"
  let mut Ks : Array Nat := #[K0]
  for (p, q) in (cutAt xCuts ss).zip (cutAt xRefCuts xmssRef) do
    match stmtsA A Ks.back! p q with
    | some (K, []) => Ks := Ks.push K
    | _ => throwError "xmss_ks%: piece {Ks.size - 1} fails"
  return Ref.Elab.listE (mkConst ``Nat) (Ks.toList.map mkNatLit)

end

attribute [local term_elab xmssMapStx] elabXmssMap
attribute [local term_elab xmssRefPiecesStx] elabXmssRefPieces
attribute [local term_elab xmssKsStx] elabXmssKs

@[expose] public section

/-- **`verify_lean_xmss`'s statements in `main_loop3`.** -/
noncomputable def xSeg : List Stmt := ((Fn.«main_loop3».core).body.drop xPP).take (xEndPos - xPP)

/-- The map, computed at elaboration. -/
noncomputable def xMap : Map XName := xmss_map%

/-- The values known before each piece and after the last, computed at elaboration. -/
def xKs : List ℕ := xmss_ks%

/-- The known values from those. -/
def xK0 : ℕ := xKs.getD 0 0

/-- Piece `i` of the statements. -/
noncomputable def xSP (i : ℕ) : List Stmt := (cutAt xCuts xSeg).getD i []

/-- Piece `i` of the commands. -/
def xCmds (i : ℕ) : List (Cmd XName) := (cutAt xRefCuts xmssRef).getD i []

/-- The commands' pieces, as literals. -/
noncomputable def xQs : List (List (Cmd XName)) := xmss_ref_pieces%

/-- Piece `i`'s check against the commands `q`, `i < 27`, which call nothing. -/
noncomputable def xPieceQ (i : ℕ) (q : List (Cmd XName)) : Bool :=
  xMap.segOk (xKs.getD i 0) (xKs.getD (i + 1) 0) (xSP i) q && Cmd.noCalls q

/-- Piece `i`'s check. -/
noncomputable def xPiece (i : ℕ) : Bool := xPieceQ i (xCmds i)

/-- The owner each starting value is of its name. -/
noncomputable def xPreOwners : List (ℕ × XName) := xPre.zip xPreNames |>.map fun p => (p.1.idx, p.2)

theorem xPiece_of {i : ℕ} (hq : xCmds i = (sfx xQs i).headD [])
    (h : xPieceQ i ((sfx xQs i).headD []) = true) : xPiece i = true := by
  rw [xPiece, hq, h]

end
end LeanVM.Guest.B1.Sig
