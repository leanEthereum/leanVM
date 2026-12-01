/-
  LeanVM.Guest.B1.Digest.ChildListDefs

  The checks `child_claim_list_any`'s proof evaluates (TRIAGE #89): a claim record, the records'
  layout, `child_claim_list_last__L{k}`'s body, the frame loops' bodies, and the atoms and index of the
  64-block frame loop `child_claim_list_any_loop0`.
-/

module

public import LeanVM.Guest.B1.Digest.AtomIdx
meta import LeanVM.Guest.B1.Digest.AtomsLit
import LeanVM.Guest.KernelLit
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«child_claim_list_last__L»
public import LeanVM.Guest.Data.NameStrings

/-!
# `child_claim_list_any`: the checks

What the kernel evaluates for `child_claim_list_any` (`ChildList`): `claimOk` (one record),
`recordsOk` (the records at their layout), `cclOk` (`child_claim_list_last__L{k}`), `anyOk` (a
frame loop of `m` claims), each with its kernel form searching the atoms' index (`cclOkK`,
`anyOkK`); the big loop `child_claim_list_any_loop0`'s atoms and index as literals. Only
definitions, and `rcOf_sound`, what one record's atoms give, which `main`'s proofs read too.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value

@[expose] public section

/-- The bound of the first range check of `x`. -/
def rcOf (atoms : List Atom) (x : V) : Option V :=
  atoms.findSome? fun a => match a with
    | .rangeCheck x' _ _ _ k => if x' = x then some k else none
    | _ => none

/-- The pointer and offset of the first load into `x`. -/
def loadOf (atoms : List Atom) (x : V) : Option (V × ℕ) :=
  atoms.findSome? fun a => match a with
    | .load d p off => if d = x then some (p, off) else none
    | _ => none

theorem rcOf_cands {atoms : List Atom} (x : V) : rcOf (bucket (atomIdx atoms) x) x = rcOf atoms x :=
  findSome_cands fun a b h => by
    cases a <;> simp only [reduceCtorEq] at h
    split at h
    · rename_i hd; simp [searchKey, hd]
    · simp at h

theorem loadOf_cands {atoms : List Atom} (x : V) : loadOf (bucket (atomIdx atoms) x) x = loadOf atoms x :=
  findSome_cands fun a b h => by
    cases a <;> simp only [reduceCtorEq] at h
    split at h
    · rename_i hd; simp [searchKey, hd]
    · simp at h

/-- The values a claim record reads: the coverage region, the range check's bound `last`, the
table, the first mark. -/
structure ClaimVs where
  region : V
  last : V
  entries : V
  marks : V

/-- **Claim `j`'s record**: its slot `o` range-checked against `last`, its mark (`marks`, or the
previous claim's `prev · g`) loaded at `region · o`, its four cells loaded at `entries · o^4`. -/
def claimOk (atoms : List Atom) (P : ClaimVs) (j : ℕ) (o mark prev : V) (cells : List V) : Bool :=
  decide (rcOf atoms o = some P.last) &&
  (if j = 0 then decide (mark = P.marks) else
    (match mulOf atoms mark with
     | some (m, c) => decide (m = prev) && atoms.any (isConstAt c 2 0)
     | none => false)) &&
  (match loadOf atoms mark with
   | some (b, off) => off == 0 && (monoOf atoms 40 b).isPerm [P.region, o]
   | none => false) &&
  cells.length == 4 &&
  (List.range 4).all fun c => match loadOf atoms (cells.getD c default) with
    | some (p, off) => off == c && (monoOf atoms 40 p).isPerm (P.entries :: List.replicate 4 o)
    | none => false

/-- Claim `j`'s slot value, the first at `o0`. -/
def ccOV (o0 j : ℕ) : ℕ := if j = 0 then o0 else o0 + 12 + 14 * (j - 1)

/-- Claim `j`'s mark value (the first: the marks argument `mk`). -/
def ccMark (o0 : ℕ) (mk : V) (j : ℕ) : V := if j = 0 then mk else .n (ccOV o0 j + 5)

/-- Claim `j`'s cell `c`. -/
def ccCell (o0 j c : ℕ) : ℕ := if j = 0 then o0 + 8 + c else ccOV o0 j + 10 + c

/-- Claim `j`'s four cells. -/
def ccCells (o0 j : ℕ) : List V := (List.range 4).map fun c => .n (ccCell o0 j c)

/-- Claim `j`'s first atom (its hint), the first at `p0`: eleven atoms for the first claim,
thirteen for each other. -/
def ccPos (p0 j : ℕ) : ℕ := if j = 0 then p0 else p0 + 11 + 13 * (j - 1)

/-- Claim `j`'s atoms: a window of thirteen from its hint (the kernel checks a record against its
window, not the whole body, reached by `dropR`). -/
noncomputable def ccWin (atoms : List Atom) (p0 j : ℕ) : List Atom :=
  (B2C.dropR atoms (ccPos p0 j)).take 13

theorem ccWin_eq (atoms : List Atom) (p0 j : ℕ) :
    ccWin atoms p0 j = (atoms.drop (ccPos p0 j)).take 13 := by
  rw [ccWin, B2C.dropR_eq]

/-- The records of `n` claims, claim `j`'s atoms from `ccPos p0 j`. -/
noncomputable def recordsOk (atoms : List Atom) (P : ClaimVs) (o0 p0 n : ℕ) : Bool :=
  (List.range n).all fun j => claimOk (ccWin atoms p0 j) P j (.n (ccOV o0 j)) (ccMark o0 P.marks j)
    (ccMark o0 P.marks (j - 1)) (ccCells o0 j)

/-- The message of `n` claims: their cells, in order. -/
def ccMsg (o0 n : ℕ) : List (Option V) :=
  (List.range (4 * n)).map fun i => some (.n (ccCell o0 (i / 4) (i % 4)))

/-- The names of `child_claim_list_last`'s specializations, `k ≤ 16`. -/
def cclNames : List FnId :=
  [fn_idx% «child_claim_list_last__L0», fn_idx% «child_claim_list_last__L1», fn_idx% «child_claim_list_last__L2»,
   fn_idx% «child_claim_list_last__L3», fn_idx% «child_claim_list_last__L4», fn_idx% «child_claim_list_last__L5»,
   fn_idx% «child_claim_list_last__L6», fn_idx% «child_claim_list_last__L7», fn_idx% «child_claim_list_last__L8»,
   fn_idx% «child_claim_list_last__L9», fn_idx% «child_claim_list_last__L10», fn_idx% «child_claim_list_last__L11»,
   fn_idx% «child_claim_list_last__L12», fn_idx% «child_claim_list_last__L13», fn_idx% «child_claim_list_last__L14»,
   fn_idx% «child_claim_list_last__L15», fn_idx% «child_claim_list_last__L16»]

/-- The state cells `child_claim_list_last__L{k}` loads. -/
def cclSt (k : ℕ) : List V :=
  (List.range 13).map fun c => V.n ((if k = 0 then 5 else 14 * k + 3) + c)

/-- The record values of `child_claim_list_last__L{k}`'s arguments
`[state, entries, region, marks, last]`. -/
def cclP : ClaimVs := ⟨.n (valf% «child_claim_list_last» "region"), .n (valf% «child_claim_list_last» "last_g"), .n (valf% «child_claim_list_last» "entries_ptr"), .n (valf% «child_claim_list_last» "marks")⟩

/-- The chain of `child_claim_list_last__L{k}`. -/
noncomputable def cclSpec (k : ℕ) (atoms : List Atom) : ChainSpec :=
  ⟨ccMsg 5 k, 64 * k, true, some (cclSt k), keccakBlocks atoms⟩

/-- `child_claim_list_last__L{k}`'s body: `k` records, the chain over their cells from the state
at its first argument. -/
noncomputable def cclOk (k : ℕ) (f : Fn) : Bool :=
  decide (f.params = [V.n (valf% «child_claim_list_last» "state"), V.n (valf% «child_claim_list_last» "entries_ptr"), V.n (valf% «child_claim_list_last» "region"), V.n (valf% «child_claim_list_last» "marks"), V.n (valf% «child_claim_list_last» "last_g")]) &&
  match splitBody f.body with
  | some (atoms, [r0, r1]) =>
    (cclSpec k atoms).check atoms && retOk atoms (cclSpec k atoms) r0 r1 &&
      recordsOk atoms cclP 5 0 k && stLoadsOk atoms (V.n (valf% «child_claim_list_last» "state")) (cclSt k) 0
  | _ => false

/-- `cclOk`, its searches on the index (`cclOk_eq`). -/
noncomputable def cclOkK (k : ℕ) (f : Fn) : Bool :=
  decide (f.params = [V.n (valf% «child_claim_list_last» "state"), V.n (valf% «child_claim_list_last» "entries_ptr"), V.n (valf% «child_claim_list_last» "region"), V.n (valf% «child_claim_list_last» "marks"), V.n (valf% «child_claim_list_last» "last_g")]) &&
  match splitBody f.body with
  | some (atoms, [r0, r1]) =>
    (cclSpec k atoms).checkK (atomIdx atoms) && retOkK (atomIdx atoms) (cclSpec k atoms) r0 r1 &&
      recordsOk atoms cclP 5 0 k && stLoadsOkK (atomIdx atoms) (V.n (valf% «child_claim_list_last» "state")) (cclSt k) 0
  | _ => false

theorem cclOk_eq (k : ℕ) (f : Fn) : cclOk k f = cclOkK k f := by
  unfold cclOk cclOkK
  rcases splitBody f.body with _ | ⟨atoms, _ | ⟨r0, _ | ⟨r1, _ | _⟩⟩⟩ <;>
    simp only [ChainSpec.checkK_eq, retOkK_eq, stLoadsOkK_eq]

/-- The state cells a frame loop loads, from `.n st0`. -/
def anySt (st0 : ℕ) : List V := (List.range 13).map fun c => V.n (st0 + c)

/-- The record values of the frame loops `[x, N, chain, entries, region, base, last]`, the marks
at `.n mk`. -/
def anyP (mk : ℕ) : ClaimVs := ⟨.n 4, .n 6, .n 3, .n mk⟩

/-- The chain of a frame loop of `m` claims. -/
noncomputable def anySpec (m o0 st0 : ℕ) (atoms : List Atom) : ChainSpec :=
  ⟨ccMsg o0 m, 0, false, some (anySt st0), keccakBlocks atoms⟩

/-- **A frame loop's body**: `m` records with the marks `base · x^m` (`.n mk`), the state at
`chain · x^13` (`.n 12`), the next at `chain · x^13 · g^13`. -/
noncomputable def anyOk (fn : Fn) (f : FnId) (m o0 p0 mk st0 : ℕ) : Bool :=
  loopShape fn f && decide (fn.params.length = 7) &&
    (anySpec m o0 st0 (loopAtoms fn)).check (loopAtoms fn) &&
    stLoadsOk (loopAtoms fn) (V.n 12) (anySt st0) 0 &&
    recordsOk (loopAtoms fn) (anyP mk) o0 p0 m &&
    stLoadsOk (loopAtoms fn) (V.n 12)
      ((List.range 13).map ((anySpec m o0 st0 (loopAtoms fn)).outV
        ((anySpec m o0 st0 (loopAtoms fn)).nb - 1))) 13 &&
    monoIs (loopAtoms fn) (V.n 12) (V.n 2) (V.n 0) 13 &&
    monoIs (loopAtoms fn) (V.n mk) (V.n 5) (V.n 0) m

/-- `anyOk`, its searches on the index `T` (`anyOk_eq`). -/
noncomputable def anyOkK (T : Exec.Trie (List Atom)) (fn : Fn) (f : FnId) (m o0 p0 mk st0 : ℕ) : Bool :=
  loopShapeK T fn f && decide (fn.params.length = 7) &&
    (anySpec m o0 st0 (loopAtoms fn)).checkK T &&
    stLoadsOkK T (V.n 12) (anySt st0) 0 &&
    recordsOk (loopAtoms fn) (anyP mk) o0 p0 m &&
    stLoadsOkK T (V.n 12)
      ((List.range 13).map ((anySpec m o0 st0 (loopAtoms fn)).outV
        ((anySpec m o0 st0 (loopAtoms fn)).nb - 1))) 13 &&
    monoIsK T (V.n 12) (V.n 2) (V.n 0) 13 &&
    monoIsK T (V.n mk) (V.n 5) (V.n 0) m

theorem anyOk_eq (fn : Fn) (f : FnId) (m o0 p0 mk st0 : ℕ) :
    anyOk fn f m o0 p0 mk st0 = anyOkK (atomIdx (loopAtoms fn)) fn f m o0 p0 mk st0 := by
  simp only [anyOk, anyOkK, loopShapeK_eq, ChainSpec.checkK_eq, stLoadsOkK_eq, monoIsK_eq]

/-! ## The big frame loop `child_claim_list_any_loop0` (136 claims, 64 blocks) -/

/-- `child_claim_list_any_loop0`'s atoms, a literal (`loop_atoms%`). -/
noncomputable def any136Atoms : List Atom := loop_atoms% «child_claim_list_any_loop0»

/-- `child_claim_list_any_loop0`'s atoms are the literal. -/
kernel_rfl any136Atoms_eq :
    loopAtoms (coreProgram.getD idx% «child_claim_list_any_loop0» default) = any136Atoms

/-- `child_claim_list_any_loop0`'s index, a literal (`atom_idx%`). -/
noncomputable def any136Idx : Exec.Trie (List Atom) := atom_idx% «child_claim_list_any_loop0»

/-- `child_claim_list_any_loop0`'s index is the literal. -/
kernel_rfl any136Idx_eq : atomIdx any136Atoms = any136Idx

theorem rcOf_sound {rd : Reader} {σ : Val} {atoms : List Atom} {x k : V}
    (h : rcOf atoms x = some k) (hat : ∀ a ∈ atoms, a.Holds rd σ) :
    ∃ y t1 t2 : E, LoadHolds rd (σ x) 0 t1 ∧ σ k = σ x * y ∧ LoadHolds rd y 0 t2 := by
  obtain ⟨a, ha, hs⟩ := List.exists_of_findSome?_eq_some h
  have := hat a ha
  cases a <;> simp only [reduceCtorEq] at hs
  rename_i x' y t1 t2 k'
  split at hs
  · rename_i hd
    obtain rfl := Option.some.inj hs
    subst hd
    exact ⟨σ y, σ t1, σ t2, this⟩
  · exact absurd hs (by simp)

end
end LeanVM.Guest.B1.Digest
