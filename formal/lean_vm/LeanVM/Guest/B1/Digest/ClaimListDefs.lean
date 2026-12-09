/-
  LeanVM.Guest.B1.Digest.ClaimListDefs

  The checks `claim_list_digest`'s proof evaluates: `claim_list_last__L{k}`'s chain,
  the frame loops' bodies, and the atoms and index of the 96-block frame loop `claim_list_chain_loop0`.
-/

module

public import LeanVM.Guest.B1.Digest.AtomIdx
public import LeanVM.Guest.B1.Digest.Tails
meta import LeanVM.Guest.B1.Digest.AtomsLit
import LeanVM.Guest.KernelLit
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«claim_list_last__L»
public import LeanVM.Guest.Data.NameStrings

/-!
# `claim_list_digest`: the checks

What the kernel evaluates for `claim_list_digest` (`ClaimList`): `clOk` (`claim_list_last__L{k}`),
`grpOk` (a frame loop of `m` claims), each with its kernel form searching the atoms' index
(`clOkK`, `grpOkK`); the big loop `claim_list_chain_loop0`'s atoms and index as literals. Only
definitions: the kernel checks sit in their own modules.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value

@[expose] public section

/-! ## `claim_list_last__L{k}` -/

/-- The names of `claim_list_last`'s specializations, `k ≤ 16`. -/
def clNames : List FnId :=
  [fn_idx% «claim_list_last__L0», fn_idx% «claim_list_last__L1», fn_idx% «claim_list_last__L2», fn_idx% «claim_list_last__L3»,
   fn_idx% «claim_list_last__L4», fn_idx% «claim_list_last__L5», fn_idx% «claim_list_last__L6», fn_idx% «claim_list_last__L7»,
   fn_idx% «claim_list_last__L8», fn_idx% «claim_list_last__L9», fn_idx% «claim_list_last__L10», fn_idx% «claim_list_last__L11»,
   fn_idx% «claim_list_last__L12», fn_idx% «claim_list_last__L13», fn_idx% «claim_list_last__L14», fn_idx% «claim_list_last__L15»,
   fn_idx% «claim_list_last__L16»]

/-- The state cells `claim_list_last__L{k}` loads, after the claims' tails (`34k` values from
`.n 3`) and cells. -/
def clSt (k : ℕ) : List V := (List.range 13).map fun c => V.n (3 + 40 * k + c)

/-- The chain of `claim_list_last__L{k}`: `6k` cells (`CLAIM_CELLS` a claim) loaded as
`.n (3 + 34k) …`, `96k` bytes, from the state loaded as `clSt k`. -/
noncomputable def clSpec (k : ℕ) (atoms : List Atom) : ChainSpec :=
  ⟨(List.range (6 * k)).map (fun i => some (V.n (i + 3 + 34 * k))), 96 * k, true, some (clSt k),
    keccakBlocks atoms⟩

/-- `claim_list_last__L{k}`'s body is the chain over the cells at its second argument from the
state at its first, each claim's tail cells stored from the byte table at its third
(`tailsOk`). -/
noncomputable def clOk (k : ℕ) (f : Fn) : Bool :=
  decide (f.params = [V.n (valf% «claim_list_last» "state"), V.n (valf% «claim_list_last» "blk"),
    V.n (valf% «claim_list_last» "byte_bits")]) &&
  match splitBody f.body with
  | some (atoms, [r0, r1]) =>
    (clSpec k atoms).check atoms && retOk atoms (clSpec k atoms) r0 r1 &&
      loadsOk atoms (V.n (valf% «claim_list_last» "blk")) (clSpec k atoms).msg && stLoadsOk atoms (V.n (valf% «claim_list_last» "state")) (clSt k) 0 &&
      tailsOk atoms (V.n (valf% «claim_list_last» "byte_bits")) (V.n (valf% «claim_list_last» "blk")) 3 k
  | _ => false

/-- `clOk`, its searches on the index (`clOk_eq`). -/
noncomputable def clOkK (k : ℕ) (f : Fn) : Bool :=
  decide (f.params = [V.n (valf% «claim_list_last» "state"), V.n (valf% «claim_list_last» "blk"),
    V.n (valf% «claim_list_last» "byte_bits")]) &&
  match splitBody f.body with
  | some (atoms, [r0, r1]) =>
    let T := atomIdx atoms
    (clSpec k atoms).checkK T && retOkK T (clSpec k atoms) r0 r1 &&
      loadsOkK T (V.n (valf% «claim_list_last» "blk")) (clSpec k atoms).msg && stLoadsOkK T (V.n (valf% «claim_list_last» "state")) (clSt k) 0 &&
      tailsOkK T atoms (V.n (valf% «claim_list_last» "byte_bits")) (V.n (valf% «claim_list_last» "blk")) 3 k
  | _ => false

theorem clOk_eq (k : ℕ) (f : Fn) : clOk k f = clOkK k f := by
  unfold clOk clOkK
  rcases splitBody f.body with _ | ⟨atoms, _ | ⟨r0, _ | ⟨r1, _ | _⟩⟩⟩ <;>
    simp only [ChainSpec.checkK_eq, retOkK_eq, loadsOkK_eq, stLoadsOkK_eq, tailsOkK_eq]

/-! ## The frame loops: `m` claims a frame -/

/-- The state cells a frame loop loads, from `.n st0`. -/
def grpSt (st0 : ℕ) : List V := (List.range 13).map fun c => V.n (st0 + c)

/-- The chain of a frame loop of `m` claims: `6m` cells loaded from `.n c0`, `final=0`, from the
state `grpSt st0`. -/
noncomputable def grpSpec (m c0 st0 : ℕ) (atoms : List Atom) : ChainSpec :=
  ⟨(List.range (6 * m)).map (fun i => some (V.n (i + c0))), 0, false, some (grpSt st0),
    keccakBlocks atoms⟩

/-- **A frame loop's body**: the state at `chain · x^13` (`.n 10`), the `6m` cells at
`entries · x^(6m)` (`.n ep`), each claim's tails stored from the byte table (`.n 4`) with marks
from `.n (ep + 1)`, the next state at `chain · x^13 · g^13`. -/
noncomputable def grpOk (fn : Fn) (f : FnId) (m c0 st0 ep : ℕ) : Bool :=
  loopShape fn f && decide (fn.params.length = 5) &&
    (grpSpec m c0 st0 (loopAtoms fn)).check (loopAtoms fn) &&
    stLoadsOk (loopAtoms fn) (V.n 10) (grpSt st0) 0 &&
    loadsOk (loopAtoms fn) (V.n ep) (grpSpec m c0 st0 (loopAtoms fn)).msg &&
    stLoadsOk (loopAtoms fn) (V.n 10)
      ((List.range 13).map ((grpSpec m c0 st0 (loopAtoms fn)).outV
        ((grpSpec m c0 st0 (loopAtoms fn)).nb - 1))) 13 &&
    monoIs (loopAtoms fn) (V.n 10) (V.n 2) (V.n 0) 13 &&
    monoIs (loopAtoms fn) (V.n ep) (V.n 3) (V.n 0) (6 * m) &&
    tailsOk (loopAtoms fn) (V.n 4) (V.n ep) (ep + 1) m

/-- `grpOk`, its searches on the index of `T` (`grpOk_eq`). -/
noncomputable def grpOkK (T : Exec.Trie (List Atom)) (fn : Fn) (f : FnId) (m c0 st0 ep : ℕ) : Bool :=
  loopShapeK T fn f && decide (fn.params.length = 5) &&
    (grpSpec m c0 st0 (loopAtomsR fn)).checkK T &&
    stLoadsOkK T (V.n 10) (grpSt st0) 0 &&
    loadsOkK T (V.n ep) (grpSpec m c0 st0 (loopAtomsR fn)).msg &&
    stLoadsOkK T (V.n 10)
      ((List.range 13).map ((grpSpec m c0 st0 (loopAtomsR fn)).outV
        ((grpSpec m c0 st0 (loopAtomsR fn)).nb - 1))) 13 &&
    monoIsK T (V.n 10) (V.n 2) (V.n 0) 13 &&
    monoIsK T (V.n ep) (V.n 3) (V.n 0) (6 * m) &&
    tailsOkK T (loopAtomsR fn) (V.n 4) (V.n ep) (ep + 1) m

theorem grpOk_eq (fn : Fn) (f : FnId) (m c0 st0 ep : ℕ) :
    grpOk fn f m c0 st0 ep = grpOkK (atomIdx (loopAtomsR fn)) fn f m c0 st0 ep := by
  simp only [grpOk, grpOkK, loopAtomsR_eq, loopShapeK_eq, ChainSpec.checkK_eq, stLoadsOkK_eq, loadsOkK_eq,
    monoIsK_eq, tailsOkK_eq]

/-- `x`'s factors are `base`, `e` times `y` and `e'` times `y'`. -/
def mono2Is (atoms : List Atom) (x base y : V) (e : ℕ) (y' : V) (e' : ℕ) : Bool :=
  (monoOf atoms 40 x).isPerm (base :: List.replicate e y ++ List.replicate e' y')

/-! ## The big frame loop `claim_list_chain_loop0` (136 claims, 96 blocks) -/

/-- `claim_list_chain_loop0`'s atoms, a literal (`loop_atoms%`). -/
noncomputable def bigAtoms : List Atom := loop_atoms% «claim_list_chain_loop0»

/-- `claim_list_chain_loop0`'s atoms are the literal, compared by the recursor. -/
theorem bigAtoms_eq : loopAtomsR (coreProgram.getD idx% «claim_list_chain_loop0» default) = bigAtoms :=
  atomsEqR_sound (by decide +kernel)

/-- `claim_list_chain_loop0`'s index, a literal (`atom_idx%`). -/
noncomputable def bigIdx : Exec.Trie (List Atom) := atom_idx% «claim_list_chain_loop0»

/-- `claim_list_chain_loop0`'s index is the literal. -/
kernel_rfl bigIdx_eq : atomIdx bigAtoms = bigIdx

end
end LeanVM.Guest.B1.Digest
