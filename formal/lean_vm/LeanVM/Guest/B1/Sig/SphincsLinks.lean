/-
  LeanVM.Guest.B1.Sig.SphincsLinks

  `verify_lean_sphincs`'s link, in pieces: its statements in `main_loop3`, the map, the cuts and
  each piece's check.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsRef
public import LeanVM.Guest.Ref.Link
public import LeanVM.Guest.Pack.main_loop3.Core
public import LeanVM.KernelRfl
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop3
meta import LeanVM.Guest.Ref.Elab
meta import LeanVM.Guest.B1.Sig.XmssInfer
meta import LeanVM.Guest.B1.Sig.SphincsRef

/-!
# `verify_lean_sphincs`, linked in pieces

`verify_lean_sphincs(signer, byte_bits)` is inline in `main_loop3`: its statements `sphSeg`, from
the claim's hint to the loop counter's step, read values defined before them, the claim's pointer
and the byte table's, and the index's and the FORS trees' hinted pieces (`sphPre`), which
definitions read before any command names them. The link check (`LeanVM.Guest.Ref.Link`) of
`sphSeg` against `sphincsRef` is checked in pieces (`Map.segOk`): the prologue with the first FORS
tree, three trees a piece, and the FORS key with the layers, the top window and the digest; the
commands likewise (`sphRefCuts`), all against one map, `sphMap`, computed when this module is
elaborated (`sphincs_map%`: the inference `inferA` run on the statements read off `main_loop3`'s
definition), unverified: a wrong entry can only make a piece's check fail. Each piece but the first
starts from the values the first leaves known (`sphKc`). A piece's check is `sphPiece`, decided
against the piece's commands as a literal (`sphQs`, `sphincs_ref_pieces%`, a call's relation the
constant `spLayerR`), which `sphPiece_of` ties to the reference commands by a definitional equality
the kernel checks (`kernel_rfl`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

meta section

deriving instance Lean.ToExpr for SphName

/-- The statements of `main_loop3` from `a` to `b`. -/
def sphSegOfM (a b : Nat) : Lean.MetaM (List Stmt) := do
  let f ← Ref.Elab.decFn ``Fn.«main_loop3».core
  return (f.body.drop a).take (b - a)

/-- The values the segment's names start from (`sphPre`). -/
def sphPreM : List V :=
  [.n 16, .n 6] ++ (List.range 5).map (fun j => .n (33 + j)) ++ (List.range 28).map fun c => .n (366 + c)

/-- The function of the segment: the values it starts from its parameters. -/
def sphFnOf (ss : List Stmt) : Fn := ⟨44, sphPreM, ss ++ [.ret []]⟩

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

syntax (name := sphincsMapStx) "sphincs_map%" num num : term

open Lean Elab Term in
def elabSphincsMap : TermElab := fun stx _ => do
  let a := stx[1].isNatLit?.getD 0
  let b := stx[2].isNatLit?.getD 0
  return Ref.Elab.mapE (inferA (sphFnOf (← sphSegOfM a b)) sphFuncM)

/-- The commands' cuts (`sphRefCuts`). -/
def sphRefCutsM : List Nat := 72 :: List.replicate 9 6

/-- The statements' cuts (`sphCuts`). -/
def sphCutsM : List Nat := 169 :: List.replicate 9 33

/-- `sphincs_ref_pieces%`: `sphincsRef`'s commands cut at `sphRefCutsM`, as a literal. -/
syntax (name := sphincsRefPiecesStx) "sphincs_ref_pieces%" : term

open Lean Elab Term in
def elabSphincsRefPieces : TermElab := fun _ _ => do
  let ty := mkApp (mkConst ``Cmd) (toTypeExpr SphName)
  return Ref.Elab.listE (mkApp (mkConst ``List [.zero]) ty)
    ((cutAt sphRefCutsM sphincsRef).map fun q => Ref.Elab.listE ty (q.map sphCmdE))

/-- `sphincs_kc% a b`: the values known after the first piece, as a literal. -/
syntax (name := sphincsKcStx) "sphincs_kc%" num num : term

open Lean Elab Term in
def elabSphincsKc : TermElab := fun stx _ => do
  let a := stx[1].isNatLit?.getD 0
  let b := stx[2].isNatLit?.getD 0
  let ss ← sphSegOfM a b
  let m := inferA (sphFnOf ss) sphFuncM
  let A := m.arr
  let some K0 := usesA A 0 sphPreM | throwError "sphincs_kc%: the starting values"
  let p0 := (cutAt sphCutsM ss).headD []
  let q0 := (cutAt sphRefCutsM sphincsRef).headD []
  match stmtsA A K0 p0 q0 with
  | some (K, []) => return mkNatLit K
  | _ => throwError "sphincs_kc%: the first piece fails"

end

attribute [local term_elab sphincsMapStx] elabSphincsMap
attribute [local term_elab sphincsRefPiecesStx] elabSphincsRefPieces
attribute [local term_elab sphincsKcStx] elabSphincsKc

@[expose] public section

/-- Where the check starts: the claim's hint. -/
def sphPP : ℕ := pos% «main_loop3» "s3.i2:verify_lean_sphincs.s0#0"

/-- Where it ends: the counter's step. -/
def sphEndPos : ℕ := pos% «main_loop3» "s5#0"

/-- **`verify_lean_sphincs`'s statements in `main_loop3`.** -/
noncomputable def sphSeg : List Stmt := ((Fn.«main_loop3».core).body.drop sphPP).take (sphEndPos - sphPP)

/-- The claim's pointer, an entry of the coverage table. -/
def sphSigner : V := .n (val% «main_loop3» "s3#1")

/-- The byte table's pointer. -/
def sphBb : V := .n (val% «main_loop3» "byte_bits")

/-- The positions the elaborators below read the statements at. -/
theorem sphPP_eq : sphPP = 9 ∧ sphEndPos = 539 := ⟨rfl, rfl⟩

/-- The map, computed at elaboration. -/
noncomputable def sphMap : Map SphName := sphincs_map% 9 539

/-- The statements' pieces: the prologue with the first FORS tree, three trees a piece, the FORS key
with the layers, the top window and the digest. -/
def sphCuts : List ℕ := 169 :: List.replicate 9 33

/-- The commands' pieces, likewise. -/
def sphRefCuts : List ℕ := 72 :: List.replicate 9 6

/-- The number of pieces. -/
abbrev sphN : ℕ := 11

/-- The values every piece after the first reads known: the first's, computed at elaboration. -/
def sphKc : ℕ := sphincs_kc% 9 539

/-- The values the check starts from: the pointers, the index's pieces and the FORS trees' high
halves. -/
def sphPre : List V :=
  [sphSigner, sphBb] ++
    (List.range 5).map (fun j => .n (val% «main_loop3» "s3.i2:verify_lean_sphincs.s12#0" + j)) ++
    (List.range 28).map fun c => .n (val% «main_loop3» "s3.i2:verify_lean_sphincs.s30#0" + c)

/-- The known values from those. -/
noncomputable def sphK0 : ℕ := (sphMap.uses 0 sphPre).getD 0

/-- Piece `i` of the statements. -/
noncomputable def sphP (i : ℕ) : List Stmt := (cutAt sphCuts sphSeg).getD i []

/-- Piece `i` of the commands. -/
def sphQ (i : ℕ) : List (Cmd SphName) := (cutAt sphRefCuts sphincsRef).getD i []

/-- The commands' pieces, as literals. -/
noncomputable def sphQs : List (List (Cmd SphName)) := sphincs_ref_pieces%

/-- Piece `i`'s check against the commands `q`. -/
noncomputable def sphPieceQ (i : ℕ) (q : List (Cmd SphName)) : Bool :=
  sphMap.segOk (if i = 0 then sphK0 else sphKc) sphKc (sphP i) q

/-- Piece `i`'s check. -/
noncomputable def sphPiece (i : ℕ) : Bool := sphPieceQ i (sphQ i)

/-- The values every owner of the starting names is. -/
noncomputable def sphPreOwners : List (ℕ × SphName) := sphPre.zip spPreNames |>.map fun p => (p.1.idx, p.2)

theorem sphPiece_of {i : ℕ} (hq : sphQ i = (sfx sphQs i).headD [])
    (h : sphPieceQ i ((sfx sphQs i).headD []) = true) : sphPiece i = true := by
  rw [sphPiece, hq, h]

end
end LeanVM.Guest.B1.Sig
