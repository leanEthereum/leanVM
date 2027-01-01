/-
  LeanVM.Guest.B1.Sig.SphincsLinks

  `verify_lean_sphincs`'s link, in pieces: its statements in `main_loop4`, the map, the cuts and
  each piece's check.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsRef
public import LeanVM.Guest.B1.Sig.SpNameToExpr
public import LeanVM.Guest.Ref.Link
public import LeanVM.Guest.B1.Sig.SphincsSeg
public import LeanVM.Guest.Pack.main_loop4.Core
public import LeanVM.KernelRfl
meta import LeanVM.Guest.Ref.Elab
meta import LeanVM.Guest.B1.Sig.XmssInfer
meta import LeanVM.Guest.B1.Sig.SphincsRef
meta import LeanVM.Guest.B1.Sig.SphincsSeg
meta import LeanVM.Guest.B1.Sig.SpNameToExpr

/-!
# `verify_lean_sphincs`, linked in pieces

`verify_lean_sphincs(signer, tabs)` is inline in `main_loop4`: its statements `sphSeg`, from the
claim's hint to the loop counter's step, read the values `sphPre` lists (`SphincsSeg`): the claim's pointer, the
window table, and the hints a definition reads before any command names them (the index's pieces,
which the hashes' word `1` sums; each FORS tree's `fq` and the top windows' `q` cells, which the
address words sum). The
link check (`LeanVM.Guest.Ref.Link`) of `sphSeg`
against `sphincsRef` is too large for one kernel evaluation, so it is checked in pieces
(`Map.segOk`): the prologue with the first FORS tree, three trees a piece, the last tree with the
FORS key, the bottom layer, the middle layer, the top layer's call with its first window, its second
window, its third with the digest's cells (`sphCuts`); the commands likewise (`sphRefCuts`), all against one
map, `sphMap`. The map is computed when this module is elaborated (`sphincs_map%`: the inference
`inferA` run on the statements read off `main_loop4`'s definition, as a function of the values
`sphPre`), unverified: a wrong entry can only make a piece's check fail. Piece `i` starts from the
values `sphKs[i]` known and leaves those of `sphKs[i + 1]` known (`sphincs_ks%`, computed at
elaboration). A piece's check is `sphPiece`, decided against the piece's commands as a literal
(`sphQs`, `sphincs_ref_pieces%`, a call's relation the constant `spLayerR`), which `sphPiece_of`
ties to the reference commands by a definitional equality the kernel checks (`kernel_rfl`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref

meta section

/-- `sphSeg`, read off `main_loop4`'s definition. -/
def sphSegM : Lean.MetaM (List Stmt) := do
  let f ← Ref.Elab.decFn ``Fn.«main_loop4».core
  return (f.body.drop sphPP).take (sphEndPos - sphPP)

/-- The function of the segment: the values it starts from its parameters. -/
def sphFnOf (ss : List Stmt) : Fn := ⟨43, sphPre, ss ++ [.ret []]⟩

/-- The reference commands as a function of those words. -/
def sphFuncM : Func SphName := ⟨spPreNames, sphincsRef, []⟩

/-- A command's literal; a call's relation is `spLayerR`, the only one the commands call. -/
def sphCmdE (c : Cmd SphName) : Lean.Expr :=
  match c with
  | .call f _ args rets =>
    let tmTy := Lean.mkApp (Lean.mkConst ``Tm) (Lean.toTypeExpr SphName)
    Lean.mkAppN (Lean.mkConst ``Cmd.call) #[Lean.toTypeExpr SphName, Lean.mkNatLit f,
      Lean.mkConst ``spLayerR, Ref.Elab.listE tmTy (args.map Ref.Elab.tmE),
      Ref.Elab.listE tmTy (rets.map Ref.Elab.tmE)]
  | c => Ref.Elab.cmdE c

syntax (name := sphincsMapStx) "sphincs_map%" : term

open Lean Elab Term in
def elabSphincsMap : TermElab := fun _ _ => do
  return Ref.Elab.mapE (inferA (sphFnOf (← sphSegM)) sphFuncM)

/-- `sphincs_ref_pieces%`: `sphincsRef`'s commands cut at `sphRefCuts`, as a literal. -/
syntax (name := sphincsRefPiecesStx) "sphincs_ref_pieces%" : term

open Lean Elab Term in
def elabSphincsRefPieces : TermElab := fun _ _ => do
  let ty := mkApp (mkConst ``Cmd) (toTypeExpr SphName)
  return Ref.Elab.listE (mkApp (mkConst ``List [.zero]) ty)
    ((cutAt sphRefCuts sphincsRef).map fun q => Ref.Elab.listE ty (q.map sphCmdE))

/-- `sphincs_ks%`: the values known before each piece and after the last, as a literal. -/
syntax (name := sphincsKsStx) "sphincs_ks%" : term

open Lean Elab Term in
def elabSphincsKs : TermElab := fun _ _ => do
  let ss ← sphSegM
  let A := (inferA (sphFnOf ss) sphFuncM).arr
  let some K0 := usesA A 0 sphPre | throwError "sphincs_ks%: the starting values"
  let mut Ks : Array Nat := #[K0]
  for (p, q) in (cutAt sphCuts ss).zip (cutAt sphRefCuts sphincsRef) do
    match stmtsA A Ks.back! p q with
    | some (K, []) => Ks := Ks.push K
    | _ => throwError "sphincs_ks%: piece {Ks.size - 1} fails"
  return Ref.Elab.listE (mkConst ``Nat) (Ks.toList.map mkNatLit)

end

attribute [local term_elab sphincsMapStx] elabSphincsMap
attribute [local term_elab sphincsRefPiecesStx] elabSphincsRefPieces
attribute [local term_elab sphincsKsStx] elabSphincsKs

@[expose] public section

/-- **`verify_lean_sphincs`'s statements in `main_loop4`.** -/
noncomputable def sphSeg : List Stmt := ((Fn.«main_loop4».core).body.drop sphPP).take (sphEndPos - sphPP)

/-- The map, computed at elaboration. -/
noncomputable def sphMap : Map SphName := sphincs_map%

/-- The number of pieces. -/
abbrev sphN : ℕ := 12

/-- The values known before each piece and after the last, computed at elaboration. -/
def sphKs : List ℕ := sphincs_ks%

/-- Piece `i` of the statements. -/
noncomputable def sphP (i : ℕ) : List Stmt := (cutAt sphCuts sphSeg).getD i []

/-- Piece `i` of the commands. -/
def sphQ (i : ℕ) : List (Cmd SphName) := (cutAt sphRefCuts sphincsRef).getD i []

/-- The commands' pieces, as literals. -/
noncomputable def sphQs : List (List (Cmd SphName)) := sphincs_ref_pieces%

/-- Piece `i`'s check against the commands `q`. -/
noncomputable def sphPieceQ (i : ℕ) (q : List (Cmd SphName)) : Bool :=
  sphMap.segOk (sphKs.getD i 0) (sphKs.getD (i + 1) 0) (sphP i) q

/-- Piece `i`'s check. -/
noncomputable def sphPiece (i : ℕ) : Bool := sphPieceQ i (sphQ i)

/-- The owner each starting value is of its name. -/
noncomputable def sphPreOwners : List (ℕ × SphName) := sphPre.zip spPreNames |>.map fun p => (p.1.idx, p.2)

theorem sphPiece_of {i : ℕ} (hq : sphQ i = (sfx sphQs i).headD [])
    (h : sphPieceQ i ((sfx sphQs i).headD []) = true) : sphPiece i = true := by
  rw [sphPiece, hq, h]

end
end LeanVM.Guest.B1.Sig
