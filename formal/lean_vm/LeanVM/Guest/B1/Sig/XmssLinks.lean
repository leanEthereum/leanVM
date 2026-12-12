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

`verify_lean_xmss(signer, tabs)` is inline in `main_loop2`: its statements `xSeg`, from the claim's
cells' hint to the counter's step, read the values defined before them that `xPre` lists. The link
check (`LeanVM.Guest.Ref.Link`) of `xSeg` against `xmssRef` is too large for one kernel evaluation,
so it is checked in pieces (`Map.segOk`): the statements cut before each digit group's `match` after
the first (`xCuts`), before the digest's checks and before each window; the commands likewise
(`xRefCuts`), all against one map, `xMap`. The map is computed when this module is elaborated
(`xmss_map%`: the inference `inferA` run on the statements read off `main_loop2`'s definition, as a
function of the values `xPre`), unverified: a wrong entry can only make a piece's check fail. Piece
`i` starts from the values `xKs[i]` known and leaves those of `xKs[i + 1]` known (`xmss_ks%`, the
values each piece leaves known, computed at elaboration). A piece's check is `xPiece`; each is
decided against the piece's commands as a literal (`xQs`, `xmss_ref_pieces%`), which `xPiece_of`
ties to the reference commands by a definitional equality the kernel checks (`kernel_rfl`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

meta section

/-- The statements of `main_loop2` from `a` to `b`. -/
def xSegOfM (a b : Nat) : Lean.MetaM (List Stmt) := do
  let f ← Ref.Elab.decFn ``Fn.«main_loop2».core
  return (f.body.drop a).take (b - a)

/-- The statements' cuts (`xCuts`). -/
def xCutsM : List Nat := 176 :: List.replicate 15 1 ++ [2, 1, 145, 4, 4, 4]

/-- The values the segment's names start from (`xPre`): the pointer, the window table, the index's
hints, the windows' `q` cells and the claim's hint `c[12]`. -/
def xPreM : List V :=
  [.n (val% «main_loop2» "s3#3"), .n (val% «main_loop2» "tabs")] ++
    (List.range 4).map (fun w => .n (val% «main_loop2» "his[0]" + w)) ++
    (List.range 24).map (fun k => .n (val% «main_loop2» "q[0]" + k)) ++
    [.n (val% «main_loop2» "s3.i4:verify_lean_xmss.s0#0[12]")]

/-- The function of the segment: the values it starts from its parameters. -/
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
def xRefCutsM : List Nat := 37 :: List.replicate 15 1 ++ [1, 1, 13, 2, 2, 2]

open Lean Elab Term in
def elabXmssRefPieces : TermElab := fun _ _ => do
  let ty := mkApp (mkConst ``Cmd) (toTypeExpr XName)
  return Ref.Elab.listE (mkApp (mkConst ``List [.zero]) ty)
    ((cutAt xRefCutsM xmssRef).map fun q => Ref.Elab.listE ty (q.map Ref.Elab.cmdE))

/-- `xmss_ks% a b`: the values known before each piece and after the last, as a literal. -/
syntax (name := xmssKsStx) "xmss_ks%" num num : term

open Lean Elab Term in
def elabXmssKs : TermElab := fun stx _ => do
  let a := stx[1].isNatLit?.getD 0
  let b := stx[2].isNatLit?.getD 0
  let ss ← xSegOfM a b
  let A := (inferA (xFnOf ss) xFuncM).arr
  let some K0 := usesA A 0 xPreM | throwError "xmss_ks%: the starting values"
  let mut Ks : Array Nat := #[K0]
  for (p, q) in (cutAt xCutsM ss).zip (cutAt xRefCutsM xmssRef) do
    match stmtsA A Ks.back! p q with
    | some (K, []) => Ks := Ks.push K
    | _ => throwError "xmss_ks%: piece {Ks.size - 1} fails"
  return Ref.Elab.listE (mkConst ``Nat) (Ks.toList.map mkNatLit)

end

attribute [local term_elab xmssMapStx] elabXmssMap
attribute [local term_elab xmssRefPiecesStx] elabXmssRefPieces
attribute [local term_elab xmssKsStx] elabXmssKs

@[expose] public section

/-- Where the check starts: the claim's cells' hint. -/
def xPP : ℕ := pos% «main_loop2» "s3.i4:verify_lean_xmss.s0#0"

/-- Where it ends: the counter's step. -/
def xEndPos : ℕ := pos% «main_loop2» "s5#0"

/-- **`verify_lean_xmss`'s statements in `main_loop2`.** -/
noncomputable def xSeg : List Stmt := ((Fn.«main_loop2».core).body.drop xPP).take (xEndPos - xPP)

/-- The claim's pointer, an entry of the coverage table. -/
abbrev xSigner : V := .n (val% «main_loop2» "s3#3")

/-- The window table `tabs`, `main`'s. -/
abbrev xBb : V := .n (val% «main_loop2» "tabs")

/-- The positions the elaborators below read the statements at. -/
theorem xPP_eq : xPP = 10 ∧ xEndPos = 365 := ⟨rfl, rfl⟩

/-- The map, computed at elaboration. -/
noncomputable def xMap : Map XName := xmss_map% 10 365

/-- The statements' pieces: the prologue with the first group, each other group (the seventeenth
with the constant before it), the digest's checks with the leaf and the windows' sums, each
window. -/
def xCuts : List ℕ := 176 :: List.replicate 15 1 ++ [2, 1, 145, 4, 4, 4]

/-- The commands' pieces, likewise. -/
def xRefCuts : List ℕ := 37 :: List.replicate 15 1 ++ [1, 1, 13, 2, 2, 2]

/-- The values known before each piece and after the last, computed at elaboration. -/
def xKs : List ℕ := xmss_ks% 10 365

/-- The values the check starts from: the pointer, the window table, and the hints a definition reads
before any command names them, the index's (the T cells and the digest's cell `7`), the windows'
`q` cells (the nodes' address words) and the claim's hint `c[12]` (`c[4]`'s rebuild). -/
def xPre : List V :=
  [xSigner, xBb] ++ (List.range 4).map (fun w => .n (val% «main_loop2» "his[0]" + w)) ++
    (List.range 24).map (fun k => .n (val% «main_loop2» "q[0]" + k)) ++
    [.n (val% «main_loop2» "s3.i4:verify_lean_xmss.s0#0[12]")]

/-- The known values from those. -/
def xK0 : ℕ := xKs.getD 0 0

/-- Piece `i` of the statements. -/
noncomputable def xSP (i : ℕ) : List Stmt := (cutAt xCuts xSeg).getD i []

/-- Piece `i` of the commands. -/
def xQ (i : ℕ) : List (Cmd XName) := (cutAt xRefCuts xmssRef).getD i []

/-- The commands' pieces, as literals. -/
noncomputable def xQs : List (List (Cmd XName)) := xmss_ref_pieces%

/-- Piece `i`'s check against the commands `q`, `i < 23`, which call nothing. -/
noncomputable def xPieceQ (i : ℕ) (q : List (Cmd XName)) : Bool :=
  xMap.segOk (xKs.getD i 0) (xKs.getD (i + 1) 0) (xSP i) q && Cmd.noCalls q

/-- Piece `i`'s check. -/
noncomputable def xPiece (i : ℕ) : Bool := xPieceQ i (xQ i)

/-- The owner each starting value is of its name. -/
noncomputable def xPreOwners : List (ℕ × XName) := xPre.zip xPreNames |>.map fun p => (p.1.idx, p.2)

theorem xPiece_of {i : ℕ} (hq : xQ i = (sfx xQs i).headD [])
    (h : xPieceQ i ((sfx xQs i).headD []) = true) : xPiece i = true := by
  rw [xPiece, hq, h]

end
end LeanVM.Guest.B1.Sig
