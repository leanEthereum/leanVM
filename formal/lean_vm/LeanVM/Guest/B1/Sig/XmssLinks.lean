/-
  LeanVM.Guest.B1.Sig.XmssLinks

  `verify_lean_xmss`'s link, in pieces: its statements in `main_loop2`, the map, the cuts and each
  piece's check.
-/

module

public import LeanVM.Guest.B1.Sig.XmssRef
public import LeanVM.Guest.Ref.Link
public import LeanVM.Guest.Pack.main_loop2.Core
public import LeanVM.KernelRfl
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop2
meta import LeanVM.Guest.Ref.Elab
meta import LeanVM.Guest.B1.Sig.XmssInfer
meta import LeanVM.Guest.B1.Sig.XmssRef
meta import LeanVM.Guest.B1.Sig.XNameToExpr

/-!
# `verify_lean_xmss`, linked in pieces

`verify_lean_xmss(signer)` is inline in `main_loop2`: its statements `xSeg`, from the claim's cells'
hint to the counter's step, read one value defined before them, the claim's pointer
`xSigner`. The link check (`LeanVM.Guest.Ref.Link`) of `xSeg` against `xmssRef` is too large for one
kernel evaluation, so it is checked in pieces (`Map.segOk`): the statements cut before each digit
group's `match` after the first (`xCuts`), and before the digest's checks and each window;
the commands likewise (`xRefCuts`), all against one map, `xMap`. The map is computed when this
module is elaborated (`xmss_map%`: the inference `infer` run on the statements read off
`main_loop2`'s definition, as a function of the pointer alone), unverified: a wrong entry can only
make a piece's check fail. Each piece but the first starts from the values the first leaves known
(`xKc`). A piece's check is `xPiece`; each is decided against the piece's commands as a literal
(`xQs`, `xmss_ref_pieces%`), which `xPiece_of` ties to the reference commands by a definitional
equality the kernel checks (`kernel_rfl`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

meta section

/-- The statements of `main_loop2` from `a` to `b`. -/
def xSegOfM (a b : Nat) : Lean.MetaM (List Stmt) := do
  let f ← Ref.Elab.decFn ``Fn.«main_loop2».core
  return (f.body.drop a).take (b - a)

/-- The statements' cuts (`xCuts`). -/
def xCutsM : List Nat := 99 :: List.replicate 15 1 ++ [2, 1, 97, 8, 8, 8]

/-- The values the segment's names start from (`xPre`). -/
def xPreM : List V := [.n 13, .n 35, .n 36, .n 37, .n 38]

/-- The function of the segment: the pointer and the hints its definitions read first its
parameters. -/
def xFnOf (ss : List Stmt) : Fn := ⟨43, xPreM, ss ++ [.ret []]⟩

/-- The reference commands as a function of those words. -/
def xFuncM : Func XName := ⟨xPreNames, xmssRef, []⟩

syntax (name := xmssMapStx) "xmss_map%" num num : term

open Lean Elab Term in
def elabXmssMap : TermElab := fun stx _ => do
  let a := stx[1].isNatLit?.getD 0
  let b := stx[2].isNatLit?.getD 0
  return Ref.Elab.mapE (inferA (xFnOf (← xSegOfM a b)) xFuncM)

/-- `xmss_ref_pieces% c`: `xmssRef`'s commands cut at `xRefCutsM`, as a literal. -/
syntax (name := xmssRefPiecesStx) "xmss_ref_pieces%" : term

/-- The commands' cuts (`xRefCuts`). -/
def xRefCutsM : List Nat := 25 :: List.replicate 15 1 ++ [1, 1, 13, 2, 2, 2]

open Lean Elab Term in
def elabXmssRefPieces : TermElab := fun _ _ => do
  let ty := mkApp (mkConst ``Cmd) (toTypeExpr XName)
  return Ref.Elab.listE (mkApp (mkConst ``List [.zero]) ty)
    ((cutAt xRefCutsM xmssRef).map fun q => Ref.Elab.listE ty (q.map Ref.Elab.cmdE))

/-- `xmss_kc% a b`: the values known after the first piece, as a literal. -/
syntax (name := xmssKcStx) "xmss_kc%" num num : term

open Lean Elab Term in
def elabXmssKc : TermElab := fun stx _ => do
  let a := stx[1].isNatLit?.getD 0
  let b := stx[2].isNatLit?.getD 0
  let ss ← xSegOfM a b
  let m := inferA (xFnOf ss) xFuncM
  let A := m.arr
  let some K0 := usesA A 0 xPreM | throwError "xmss_kc%: the pointer"
  let p0 := (cutAt xCutsM ss).headD []
  let q0 := (cutAt xRefCutsM xmssRef).headD []
  match stmtsA A K0 p0 q0 with
  | some (K, []) => return mkNatLit K
  | _ => throwError "xmss_kc%: the first piece fails"

end

attribute [local term_elab xmssMapStx] elabXmssMap
attribute [local term_elab xmssRefPiecesStx] elabXmssRefPieces
attribute [local term_elab xmssKcStx] elabXmssKc

@[expose] public section

/-- Where the check starts: the claim's cells' hint. -/
def xPP : ℕ := pos% «main_loop2» "s3.i2:verify_lean_xmss.s0#0"

/-- Where it ends: the counter's step. -/
def xEndPos : ℕ := pos% «main_loop2» "s5#0"

/-- **`verify_lean_xmss`'s statements in `main_loop2`.** -/
noncomputable def xSeg : List Stmt := ((Fn.«main_loop2».core).body.drop xPP).take (xEndPos - xPP)

/-- The claim's pointer, an entry of the coverage table. -/
def xSigner : V := .n (val% «main_loop2» "s3#1")

/-- The positions the elaborators below read the statements at. -/
theorem xPP_eq : xPP = 8 ∧ xEndPos = 250 := ⟨rfl, rfl⟩

/-- The map, computed at elaboration. -/
noncomputable def xMap : Map XName := xmss_map% 8 250

/-- The statements' pieces: the prologue with the first group, each other group (the seventeenth
with the constant before it), the digest's checks with the leaf, each window. -/
def xCuts : List ℕ := 99 :: List.replicate 15 1 ++ [2, 1, 97, 8, 8, 8]

/-- The commands' pieces, likewise. -/
def xRefCuts : List ℕ := 25 :: List.replicate 15 1 ++ [1, 1, 13, 2, 2, 2]

/-- The values every piece after the first reads known: the first's, computed at elaboration. -/
def xKc : ℕ := xmss_kc% 8 250

/-- The values the check starts from: the pointer, and the index's hints, which the digest's cell
`7` reads before any command names them. -/
def xPre : List V :=
  [xSigner, .n (val% «main_loop2» "s3.i2:verify_lean_xmss.s12#0"),
    .n (val% «main_loop2» "s3.i2:verify_lean_xmss.s12#0[1]"),
    .n (val% «main_loop2» "s3.i2:verify_lean_xmss.s12#0[2]"),
    .n (val% «main_loop2» "s3.i2:verify_lean_xmss.s12#0[3]")]

/-- The known values from those. -/
noncomputable def xK0 : ℕ := (xMap.uses 0 xPre).getD 0

/-- Piece `i` of the statements. -/
noncomputable def xP (i : ℕ) : List Stmt := (cutAt xCuts xSeg).getD i []

/-- Piece `i` of the commands. -/
def xQ (i : ℕ) : List (Cmd XName) := (cutAt xRefCuts xmssRef).getD i []

/-- The commands' pieces, as literals. -/
noncomputable def xQs : List (List (Cmd XName)) := xmss_ref_pieces%

/-- Piece `i`'s check against the commands `q`, `i < 23`, which call nothing. -/
noncomputable def xPieceQ (i : ℕ) (q : List (Cmd XName)) : Bool :=
  xMap.segOk (if i = 0 then xK0 else xKc) xKc (xP i) q && Cmd.noCalls q

/-- Piece `i`'s check. -/
noncomputable def xPiece (i : ℕ) : Bool := xPieceQ i (xQ i)

/-- The values every owner of the starting names is. -/
noncomputable def xPreOwners : List (ℕ × XName) := xPre.zip xPreNames |>.map fun p => (p.1.idx, p.2)

theorem xPiece_of {i : ℕ} (hq : xQ i = (sfx xQs i).headD [])
    (h : xPieceQ i ((sfx xQs i).headD []) = true) : xPiece i = true := by
  rw [xPiece, hq, h]

end
end LeanVM.Guest.B1.Sig
