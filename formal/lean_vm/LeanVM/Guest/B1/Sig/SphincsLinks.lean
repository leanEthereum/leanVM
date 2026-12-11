/-
  LeanVM.Guest.B1.Sig.SphincsLinks

  `verify_lean_sphincs`'s link, in pieces: its statements in `main_loop3`, the map, the cuts and
  each piece's check.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsRef
public import LeanVM.Guest.B1.Sig.SpNameToExpr
public import LeanVM.Guest.Ref.Link
public import LeanVM.Guest.Pack.main_loop3.Core
public import LeanVM.KernelRfl
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop3
meta import LeanVM.Guest.Ref.Elab
meta import LeanVM.Guest.B1.Sig.XmssInfer
meta import LeanVM.Guest.B1.Sig.SphincsRef
meta import LeanVM.Guest.B1.Sig.SpNameToExpr

/-!
# `verify_lean_sphincs`, linked in pieces

`verify_lean_sphincs(signer, tabs)` is inline in `main_loop3`: its statements `sphSeg`, from the
claim's hint to the loop counter's step, read the values `sphPre` lists: the claim's pointer, the
window table, and the hints a definition reads before any command names them (the index's pieces
and the top windows' parts, which the key cells sum; each FORS tree's `fq` and the top layer's
`qt` cells, which the address words sum; the claim's `c[12]`, which `c[4]`'s rebuild reads). The
link check (`LeanVM.Guest.Ref.Link`) of `sphSeg`
against `sphincsRef` is too large for one kernel evaluation, so it is checked in pieces
(`Map.segOk`): the prologue with the first FORS tree, three trees a piece, the FORS key with the
bottom layer, the middle layer, the top layer's call with its first window, its second window, its
third with the digest's cells (`sphCuts`); the commands likewise (`sphRefCuts`), all against one
map, `sphMap`. The map is computed when this module is elaborated (`sphincs_map%`: the inference
`inferA` run on the statements read off `main_loop3`'s definition, as a function of the values
`sphPre`), unverified: a wrong entry can only make a piece's check fail. Piece `i` starts from the
values `sphKs[i]` known and leaves those of `sphKs[i + 1]` known (`sphincs_ks%`, computed at
elaboration). A piece's check is `sphPiece`, decided against the piece's commands as a literal
(`sphQs`, `sphincs_ref_pieces%`, a call's relation the constant `spLayerR`), which `sphPiece_of`
ties to the reference commands by a definitional equality the kernel checks (`kernel_rfl`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

meta section

/-- The statements of `main_loop3` from `a` to `b`. -/
def sphSegOfM (a b : Nat) : Lean.MetaM (List Stmt) := do
  let f ← Ref.Elab.decFn ``Fn.«main_loop3».core
  return (f.body.drop a).take (b - a)

/-- Each FORS tree's first `fq` value (`sphFq0`). -/
def sphFq0M : List Nat :=
  [val% «main_loop3» "fq[0]@1", val% «main_loop3» "fq[0]@2", val% «main_loop3» "fq[0]@3",
    val% «main_loop3» "fq[0]@4", val% «main_loop3» "fq[0]@5", val% «main_loop3» "fq[0]@6",
    val% «main_loop3» "fq[0]@7", val% «main_loop3» "fq[0]@8", val% «main_loop3» "fq[0]@9",
    val% «main_loop3» "fq[0]@10", val% «main_loop3» "fq[0]@11", val% «main_loop3» "fq[0]@12",
    val% «main_loop3» "fq[0]@13", val% «main_loop3» "fq[0]@14", val% «main_loop3» "fq[0]@15",
    val% «main_loop3» "fq[0]@16"]

/-- The values the segment's names start from (`sphPre`). -/
def sphPreM : List V :=
  [.n (val% «main_loop3» "s3#3"), .n (val% «main_loop3» "tabs")] ++
    (List.range 5).map (fun j => .n (val% «main_loop3» "hx[0]" + j)) ++
    (List.range 3).map (fun j => .n (val% «main_loop3» "g[0]" + j)) ++
    ((List.range 16).flatMap fun ch => (List.range 6).map fun z => .n (sphFq0M.getD ch 0 + z)) ++
    (List.range 14).map (fun k => .n (val% «main_loop3» "qt[0]" + k)) ++ [.n (val% «main_loop3» "c[12]")]

/-- The function of the segment: the values it starts from its parameters. -/
def sphFnOf (ss : List Stmt) : Fn := ⟨43, sphPreM, ss ++ [.ret []]⟩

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

/-- The statements' cuts (`sphCuts`). -/
def sphCutsM : List Nat := 172 :: List.replicate 5 21 ++ [34, 13, 16, 2]

/-- The commands' cuts (`sphRefCuts`). -/
def sphRefCutsM : List Nat := 55 :: List.replicate 5 6 ++ [5, 2, 2, 1]

/-- `sphincs_ref_pieces%`: `sphincsRef`'s commands cut at `sphRefCutsM`, as a literal. -/
syntax (name := sphincsRefPiecesStx) "sphincs_ref_pieces%" : term

open Lean Elab Term in
def elabSphincsRefPieces : TermElab := fun _ _ => do
  let ty := mkApp (mkConst ``Cmd) (toTypeExpr SphName)
  return Ref.Elab.listE (mkApp (mkConst ``List [.zero]) ty)
    ((cutAt sphRefCutsM sphincsRef).map fun q => Ref.Elab.listE ty (q.map sphCmdE))

/-- `sphincs_ks% a b`: the values known before each piece and after the last, as a literal. -/
syntax (name := sphincsKsStx) "sphincs_ks%" num num : term

open Lean Elab Term in
def elabSphincsKs : TermElab := fun stx _ => do
  let a := stx[1].isNatLit?.getD 0
  let b := stx[2].isNatLit?.getD 0
  let ss ← sphSegOfM a b
  let A := (inferA (sphFnOf ss) sphFuncM).arr
  let some K0 := usesA A 0 sphPreM | throwError "sphincs_ks%: the starting values"
  let mut Ks : Array Nat := #[K0]
  for (p, q) in (cutAt sphCutsM ss).zip (cutAt sphRefCutsM sphincsRef) do
    match stmtsA A Ks.back! p q with
    | some (K, []) => Ks := Ks.push K
    | _ => throwError "sphincs_ks%: piece {Ks.size - 1} fails"
  return Ref.Elab.listE (mkConst ``Nat) (Ks.toList.map mkNatLit)

end

attribute [local term_elab sphincsMapStx] elabSphincsMap
attribute [local term_elab sphincsRefPiecesStx] elabSphincsRefPieces
attribute [local term_elab sphincsKsStx] elabSphincsKs

@[expose] public section

/-- Where the check starts: the claim's hint, after `main_loop3`'s eleven statements of prelude. -/
def sphPP : ℕ := 11

/-- Where it ends: the counter's step. -/
def sphEndPos : ℕ := pos% «main_loop3» "s5#0"

/-- **`verify_lean_sphincs`'s statements in `main_loop3`.** -/
noncomputable def sphSeg : List Stmt := ((Fn.«main_loop3».core).body.drop sphPP).take (sphEndPos - sphPP)

/-- The claim's pointer, an entry of the coverage table. -/
abbrev sphSigner : V := .n (val% «main_loop3» "s3#3")

/-- The window table `tabs`, `main`'s. -/
abbrev sphBb : V := .n (val% «main_loop3» "tabs")

/-- The positions the elaborators below read the statements at. -/
theorem sphPP_eq : sphPP = pos% «main_loop3» "s3.i4:verify_lean_sphincs.s0#0" ∧ sphEndPos = 361 :=
  ⟨rfl, rfl⟩

/-- The map, computed at elaboration. -/
noncomputable def sphMap : Map SphName := sphincs_map% 11 361

/-- The statements' pieces: the prologue with the first FORS tree, three trees a piece, the FORS key
with the bottom layer, the middle layer, the top layer's call with its first window, its second
window, its third with the digest's cells. -/
def sphCuts : List ℕ := 172 :: List.replicate 5 21 ++ [34, 13, 16, 2]

/-- The commands' pieces, likewise. -/
def sphRefCuts : List ℕ := 55 :: List.replicate 5 6 ++ [5, 2, 2, 1]

/-- The number of pieces. -/
abbrev sphN : ℕ := 11

/-- The values known before each piece and after the last, computed at elaboration. -/
def sphKs : List ℕ := sphincs_ks% 11 361

/-- Each FORS tree's first `fq` value. -/
def sphFq0 : List ℕ :=
  [val% «main_loop3» "fq[0]@1", val% «main_loop3» "fq[0]@2", val% «main_loop3» "fq[0]@3",
    val% «main_loop3» "fq[0]@4", val% «main_loop3» "fq[0]@5", val% «main_loop3» "fq[0]@6",
    val% «main_loop3» "fq[0]@7", val% «main_loop3» "fq[0]@8", val% «main_loop3» "fq[0]@9",
    val% «main_loop3» "fq[0]@10", val% «main_loop3» "fq[0]@11", val% «main_loop3» "fq[0]@12",
    val% «main_loop3» "fq[0]@13", val% «main_loop3» "fq[0]@14", val% «main_loop3» "fq[0]@15",
    val% «main_loop3» "fq[0]@16"]

/-- The values the check starts from: the pointer, the window table, and the hints a definition
reads before any command names them: the index's pieces, the top windows' parts, each FORS tree's
`fq` cells, the top layer's `qt` cells, and the claim's `c[12]`, which `c[4]`'s rebuild reads. -/
def sphPre : List V :=
  [sphSigner, sphBb] ++ (List.range 5).map (fun j => .n (val% «main_loop3» "hx[0]" + j)) ++
    (List.range 3).map (fun j => .n (val% «main_loop3» "g[0]" + j)) ++
    ((List.range 16).flatMap fun ch => (List.range 6).map fun z => .n (sphFq0.getD ch 0 + z)) ++
    (List.range 14).map (fun k => .n (val% «main_loop3» "qt[0]" + k)) ++ [.n (val% «main_loop3» "c[12]")]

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
