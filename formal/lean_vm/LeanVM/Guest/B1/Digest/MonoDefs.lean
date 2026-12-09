/-
  LeanVM.Guest.B1.Digest.MonoDefs

  The checks `child_claim_list_mono`'s proof evaluates: a claim of the
  gap walk (`child_claims_mono`), the walk's records, the frame loops' bodies, the specializations
  `child_claim_list_mono_last__L{k}`, and the atoms and index of the 96-block frame loop
  `child_claim_list_mono_loop0`.
-/

module

public import LeanVM.Guest.B1.Digest.ChildListDefs
import LeanVM.Guest.ValRef
import LeanVM.Guest.KernelLit
meta import LeanVM.Guest.B1.Digest.AtomsLit
import LeanVM.Guest.Data.ValNames.«child_claim_list_mono_last__L»
import LeanVM.Guest.Data.ValNames.«child_claim_list_mono_loop0»
public import LeanVM.Guest.Data.NameStrings

/-!
# `child_claim_list_mono`: the checks

`child_claims_mono` walks a list by hinted gaps: claim `j`'s gap `g^e` is a power
of `g` (`assert_gpow`, a touch through it), the coverage pointer moves on to `cov · g^e` and the
table pointer to `ent · g^(6e)`, the mark is written at `cov · g^j` and the six cells read at
`ent · g^(6j + c)`. Its fourteen atoms sit at `p0 + 14 j` with the gap at `.n (g0 + 13 j)`
(`monoClaimOk`, checked on its window `monoWin`, `monoRecs`). A frame loop's record (`MONO_REC`
= 15 cells: the sponge state, the coverage pointer at 13, the table pointer at 14) is at
`chain · x^15` (`.n 10`); the frame writes the next record at offset 15 (`monoOk`). The last
`k < 17` claims (`mlOk`) end with the bound: the walk's end pointer `cov_end = t · region` with
`t` range-checked against `limit`.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value

@[expose] public section

/-! ## A claim of the gap walk -/

/-- Some touch cell is loaded through `p` (`assert_gpow`). -/
def isDerefOf (p : V) : Atom → Bool
  | .touch _ q => decide (q = p)
  | _ => false

/-- The coverage pointer before claim `j`: `.n cov0`, else the previous claim's. -/
def mCov (g0 cov0 j : ℕ) : ℕ := if j = 0 then cov0 else g0 + 13 * (j - 1) + 2

/-- The table pointer before claim `j`: `.n ent0`, else the previous claim's. -/
def mEnt (g0 ent0 j : ℕ) : ℕ := if j = 0 then ent0 else g0 + 13 * (j - 1) + 6

/-- **Claim `j` of the walk**, its gap at `.n gap` (`gap = g0 + 13 j`): the gap dereferenced,
`cov = pc · gap` (`.n (gap + 2)`), `ent = pe · ((gap² · gap)²)` (`.n (gap + 6)`), the mark loaded at
`cov · g^j`, the cells `.n (gap + 7 + c)` at `ent · g^(6j + c)`. -/
def monoClaimOk (atoms : List Atom) (j gap pc pe : ℕ) (mark : V) : Bool :=
  atoms.any (isDerefOf (.n gap)) &&
  decide (mulOf atoms (.n (gap + 2)) = some (.n pc, .n gap)) &&
  decide (mulOf atoms (.n (gap + 3)) = some (.n gap, .n gap)) &&
  decide (mulOf atoms (.n (gap + 4)) = some (.n (gap + 3), .n gap)) &&
  decide (mulOf atoms (.n (gap + 5)) = some (.n (gap + 4), .n (gap + 4))) &&
  decide (mulOf atoms (.n (gap + 6)) = some (.n pe, .n (gap + 5))) &&
  atoms.any (isLoadAt mark (.n (gap + 2)) j) &&
  (List.range 6).all fun c => atoms.any (isLoadAt (.n (gap + 7 + c)) (.n (gap + 6)) (6 * j + c))

/-- Claim `j`'s fourteen atoms, the first claim's at `p0`, reached by `dropR`. -/
noncomputable def monoWin (atoms : List Atom) (p0 j : ℕ) : List Atom :=
  (B2C.dropR atoms (p0 + 14 * j)).take 14

theorem monoWin_eq (atoms : List Atom) (p0 j : ℕ) :
    monoWin atoms p0 j = (atoms.drop (p0 + 14 * j)).take 14 := by
  rw [monoWin, B2C.dropR_eq]

/-- Claims `lo ≤ j < lo + w` of `n` (those from `n` on pass). -/
noncomputable def monoRecs (atoms : List Atom) (p0 g0 cov0 ent0 : ℕ) (mark : V) (n lo w : ℕ) : Bool :=
  (List.range' lo w).all fun j => decide (n ≤ j) ||
    monoClaimOk (monoWin atoms p0 j) j (g0 + 13 * j) (mCov g0 cov0 j) (mEnt g0 ent0 j) mark

/-- The message of `n` claims of the walk: their cells, in order. -/
def monoMsg (g0 n : ℕ) : List (Option V) :=
  (List.range (6 * n)).map fun i => some (.n (g0 + 13 * (i / 6) + 7 + i % 6))

/-- The value `.n o`, written at offset `off` of `rec`, is `.n last · c` with `c` the constant
`word w`. -/
def outOk (atoms : List Atom) (rec : V) (off o last w : ℕ) : Bool :=
  atoms.any (isLoadAt (.n o) rec off) &&
  match mulOf atoms (.n o) with
  | some (a, c) => decide (a = .n last) && atoms.any (isConstAt c w 0)
  | none => false

/-! ## The frame loops -/

/-- The chain of a frame loop of `m` claims: their cells, `final=0`, from the state `anySt st0`. -/
noncomputable def monoSpec (m st0 : ℕ) (atoms : List Atom) : ChainSpec :=
  ⟨monoMsg 13 m, 0, false, some (anySt st0), keccakBlocks atoms⟩

/-- `monoOk` but the chain's blocks and the claims. -/
noncomputable def monoHead (fn : Fn) (f : FnId) (m st0 cw ew : ℕ) : Bool :=
  loopShape fn f && decide (fn.params.length = 4) &&
    (monoSpec m st0 (loopAtoms fn)).shapeOk &&
    stLoadsOk (loopAtoms fn) (V.n 10) (anySt st0) 0 &&
    stLoadsOk (loopAtoms fn) (V.n 10)
      ((List.range 13).map ((monoSpec m st0 (loopAtoms fn)).outV
        ((monoSpec m st0 (loopAtoms fn)).nb - 1))) 15 &&
    monoIs (loopAtoms fn) (V.n 10) (V.n 2) (V.n 0) 15 &&
    (loopAtoms fn).any (isLoadAt (.n 11) (.n 10) 13) &&
    (loopAtoms fn).any (isLoadAt (.n 12) (.n 10) 14) &&
    outOk (loopAtoms fn) (.n 10) 28 (13 + 13 * m + 1) (mCov 13 11 m) cw &&
    outOk (loopAtoms fn) (.n 10) 29 (13 + 13 * m + 3) (mEnt 13 12 m) ew

/-- `outOk`, its searches on the index `T` (`outOk_eq`). -/
noncomputable def outOkK (T : Exec.Trie (List Atom)) (rec : V) (off o last w : ℕ) : Bool :=
  (bucket T (.n o)).any (isLoadAt (.n o) rec off) &&
  match mulOf (bucket T (.n o)) (.n o) with
  | some (a, c) => decide (a = .n last) && (bucket T c).any (isConstAt c w 0)
  | none => false

theorem outOk_eq (atoms : List Atom) (rec : V) (off o last w : ℕ) :
    outOk atoms rec off o last w = outOkK (atomIdx atoms) rec off o last w := by
  simp only [outOk, outOkK, any_isLoadAt, mulOf_cands, any_isConstAt]

/-- `monoHead`, its searches on the index `T` (`monoHead_eq`). -/
noncomputable def monoHeadK (T : Exec.Trie (List Atom)) (fn : Fn) (f : FnId) (m st0 cw ew : ℕ) : Bool :=
  loopShapeK T fn f && decide (fn.params.length = 4) &&
    (monoSpec m st0 (loopAtoms fn)).shapeOk &&
    stLoadsOkK T (V.n 10) (anySt st0) 0 &&
    stLoadsOkK T (V.n 10)
      ((List.range 13).map ((monoSpec m st0 (loopAtoms fn)).outV
        ((monoSpec m st0 (loopAtoms fn)).nb - 1))) 15 &&
    monoIsK T (V.n 10) (V.n 2) (V.n 0) 15 &&
    (bucket T (.n 11)).any (isLoadAt (.n 11) (.n 10) 13) &&
    (bucket T (.n 12)).any (isLoadAt (.n 12) (.n 10) 14) &&
    outOkK T (.n 10) 28 (13 + 13 * m + 1) (mCov 13 11 m) cw &&
    outOkK T (.n 10) 29 (13 + 13 * m + 3) (mEnt 13 12 m) ew

theorem monoHead_eq (fn : Fn) (f : FnId) (m st0 cw ew : ℕ) :
    monoHead fn f m st0 cw ew = monoHeadK (atomIdx (loopAtoms fn)) fn f m st0 cw ew := by
  simp only [monoHead, monoHeadK, loopShapeK_eq, stLoadsOkK_eq, monoIsK_eq, any_isLoadAt, outOk_eq]

/-- **A frame loop's body** `[x, N, chain, mark]`: the record at `chain · x^15` (`.n 10`), its
state, coverage pointer (`.n 11`) and table pointer (`.n 12`) loaded, `m` claims of the walk
from the hint at `p0`, the next record at offset 15 (state; pointers `cov · g^m` at 28,
`ent · g^(6m)` at 29, the constants `word cw`, `word ew`). -/
noncomputable def monoOk (fn : Fn) (f : FnId) (m p0 st0 cw ew : ℕ) : Bool :=
  monoHead fn f m st0 cw ew && (monoSpec m st0 (loopAtoms fn)).check (loopAtoms fn) &&
    monoRecs (loopAtoms fn) p0 13 11 12 (.n 3) m 0 m

/-- `monoOk`, its searches on the index `T` (`monoOk_eq`). -/
noncomputable def monoOkK (T : Exec.Trie (List Atom)) (fn : Fn) (f : FnId) (m p0 st0 cw ew : ℕ) : Bool :=
  monoHeadK T fn f m st0 cw ew && (monoSpec m st0 (loopAtoms fn)).checkK T &&
    monoRecs (loopAtoms fn) p0 13 11 12 (.n 3) m 0 m

theorem monoOk_eq (fn : Fn) (f : FnId) (m p0 st0 cw ew : ℕ) :
    monoOk fn f m p0 st0 cw ew = monoOkK (atomIdx (loopAtoms fn)) fn f m p0 st0 cw ew := by
  simp only [monoOk, monoOkK, monoHead_eq, ChainSpec.checkK_eq]

/-! ## `child_claim_list_mono_last__L{k}` -/

/-- The names of `child_claim_list_mono_last`'s specializations, `k ≤ 16`. -/
def mlNames : List FnId :=
  [fn_idx% «child_claim_list_mono_last__L0», fn_idx% «child_claim_list_mono_last__L1»,
   fn_idx% «child_claim_list_mono_last__L2», fn_idx% «child_claim_list_mono_last__L3»,
   fn_idx% «child_claim_list_mono_last__L4», fn_idx% «child_claim_list_mono_last__L5»,
   fn_idx% «child_claim_list_mono_last__L6», fn_idx% «child_claim_list_mono_last__L7»,
   fn_idx% «child_claim_list_mono_last__L8», fn_idx% «child_claim_list_mono_last__L9»,
   fn_idx% «child_claim_list_mono_last__L10», fn_idx% «child_claim_list_mono_last__L11»,
   fn_idx% «child_claim_list_mono_last__L12», fn_idx% «child_claim_list_mono_last__L13»,
   fn_idx% «child_claim_list_mono_last__L14», fn_idx% «child_claim_list_mono_last__L15»,
   fn_idx% «child_claim_list_mono_last__L16»]

/-- The state cells `child_claim_list_mono_last__L{k}` loads. -/
def mlSt (k : ℕ) : List V := anySt (if k = 0 then 4 else 13 * k + 10)

/-- The walk's end pointer of `child_claim_list_mono_last__L{k}`: `rec[13]` (`k = 0`), else
`cov · g^k`. -/
def mlEnd (k : ℕ) : ℕ := if k = 0 then 27 else 13 * k + 7

/-- The chain of `child_claim_list_mono_last__L{k}`: the `k` claims' cells, padded. -/
noncomputable def mlSpec (k : ℕ) (atoms : List Atom) : ChainSpec :=
  ⟨monoMsg 6 k, 96 * k, true, some (mlSt k), keccakBlocks atoms⟩

/-- The value `t` of the bound's `MUL`: `cov_end = t · region` (`.n 1`). -/
def endOf (atoms : List Atom) (ce : V) : Option V :=
  atoms.findSome? fun a => match a with
    | .mul d t r => if d = ce ∧ r = V.n (valf% «child_claim_list_mono_last» "region") then some t else none
    | _ => none

theorem endOf_cands {atoms : List Atom} (ce : V) : endOf (bucket (atomIdx atoms) ce) ce = endOf atoms ce :=
  findSome_cands fun a b h => by
    cases a <;> simp only [reduceCtorEq] at h
    split at h
    · rename_i hd; simp [searchKey, hd.1]
    · simp at h

/-- **`child_claim_list_mono_last__L{k}`'s body** `[rec, region, mark, limit]`: the state at
`rec`, the pointers at `rec · g^13` (`.n 4`) and `rec · g^14` (`.n 5`), `k` claims of the walk
from the hint at 2, the end pointer `cov · g^k` (or `rec[13]`), `t` with `cov_end = t · region`
range-checked against `limit`, the digest returned. -/
noncomputable def mlOk (k : ℕ) (f : Fn) : Bool :=
  decide (f.params = [V.n (valf% «child_claim_list_mono_last» "rec"), V.n (valf% «child_claim_list_mono_last» "region"), V.n (valf% «child_claim_list_mono_last» "mark"), V.n (valf% «child_claim_list_mono_last» "limit_g")]) &&
  match splitBody f.body with
  | some (atoms, [r0, r1]) =>
    (mlSpec k atoms).check atoms && retOk atoms (mlSpec k atoms) r0 r1 &&
      stLoadsOk atoms (V.n (valf% «child_claim_list_mono_last» "rec")) (mlSt k) 0 &&
      (if k = 0 then atoms.any (isLoadAt (.n 27) (.n (valf% «child_claim_list_mono_last» "rec")) 13) else
        atoms.any (isLoadAt (.n 4) (.n (valf% «child_claim_list_mono_last» "rec")) 13) && atoms.any (isLoadAt (.n 5) (.n (valf% «child_claim_list_mono_last» "rec")) 14) &&
        monoRecs atoms 2 6 4 5 (.n (valf% «child_claim_list_mono_last» "mark")) k 0 k &&
        (match mulOf atoms (.n (mlEnd k)) with
         | some (a, c) => decide (a = .n (mCov 6 4 k)) && atoms.any (isConstAt c (2 ^ k) 0)
         | none => false)) &&
      (match endOf atoms (.n (mlEnd k)) with
       | some t => decide (rcOf atoms t = some (.n (valf% «child_claim_list_mono_last» "limit_g")))
       | none => false)
  | _ => false

/-- `mlOk`, its searches on the index (`mlOk_eq`). -/
noncomputable def mlOkK (k : ℕ) (f : Fn) : Bool :=
  decide (f.params = [V.n (valf% «child_claim_list_mono_last» "rec"), V.n (valf% «child_claim_list_mono_last» "region"), V.n (valf% «child_claim_list_mono_last» "mark"), V.n (valf% «child_claim_list_mono_last» "limit_g")]) &&
  match splitBody f.body with
  | some (atoms, [r0, r1]) =>
    let T := atomIdx atoms
    (mlSpec k atoms).checkK T && retOkK T (mlSpec k atoms) r0 r1 &&
      stLoadsOkK T (V.n (valf% «child_claim_list_mono_last» "rec")) (mlSt k) 0 &&
      (if k = 0 then (bucket T (V.n 27)).any (isLoadAt (.n 27) (.n (valf% «child_claim_list_mono_last» "rec")) 13) else
        (bucket T (V.n 4)).any (isLoadAt (.n 4) (.n (valf% «child_claim_list_mono_last» "rec")) 13) &&
        (bucket T (V.n 5)).any (isLoadAt (.n 5) (.n (valf% «child_claim_list_mono_last» "rec")) 14) &&
        monoRecs atoms 2 6 4 5 (.n (valf% «child_claim_list_mono_last» "mark")) k 0 k &&
        (match mulOf (bucket T (V.n (mlEnd k))) (.n (mlEnd k)) with
         | some (a, c) => decide (a = .n (mCov 6 4 k)) && (bucket T c).any (isConstAt c (2 ^ k) 0)
         | none => false)) &&
      (match endOf (bucket T (V.n (mlEnd k))) (.n (mlEnd k)) with
       | some t => decide (rcOf (bucket T t) t = some (.n (valf% «child_claim_list_mono_last» "limit_g")))
       | none => false)
  | _ => false

theorem mlOk_eq (k : ℕ) (f : Fn) : mlOk k f = mlOkK k f := by
  unfold mlOk mlOkK
  rcases splitBody f.body with _ | ⟨atoms, _ | ⟨r0, _ | ⟨r1, _ | _⟩⟩⟩ <;> try rfl
  simp only [ChainSpec.checkK_eq, retOkK_eq, stLoadsOkK_eq, any_isLoadAt, any_isConstAt, mulOf_cands,
    endOf_cands, rcOf_cands]

/-! ## The big frame loop `child_claim_list_mono_loop0` (136 claims, 96 blocks) -/

/-- `child_claim_list_mono_loop0`'s atoms, a literal (`loop_atoms%`). -/
noncomputable def mono136Atoms : List Atom := loop_atoms% «child_claim_list_mono_loop0»

/-- `child_claim_list_mono_loop0`'s atoms are the literal. -/
kernel_rfl mono136Atoms_eq :
    loopAtoms (coreProgram.getD idx% «child_claim_list_mono_loop0» default) = mono136Atoms

/-- `child_claim_list_mono_loop0`'s index, a literal (`atom_idx%`). -/
noncomputable def mono136Idx : Exec.Trie (List Atom) := atom_idx% «child_claim_list_mono_loop0»

/-- `child_claim_list_mono_loop0`'s index is the literal. -/
kernel_rfl mono136Idx_eq : atomIdx mono136Atoms = mono136Idx

end
end LeanVM.Guest.B1.Digest
