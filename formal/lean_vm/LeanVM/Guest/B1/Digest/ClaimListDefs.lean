/-
  LeanVM.Guest.B1.Digest.ClaimListDefs

  The checks `claim_list_digest`'s proof evaluates (TRIAGE #88): `claim_list_last__L{k}`'s chain,
  the frame loops' bodies, and the atoms and index of the 64-block frame loop `claim_list_chain_loop0`.
-/

module

public import LeanVM.Guest.B1.Digest.AtomIdx
meta import LeanVM.Guest.B1.Digest.AtomsLit
import LeanVM.Guest.KernelLit
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«claim_list_chain_loop0»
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

/-- The state cells `claim_list_last__L{k}` loads. -/
def clSt (k : ℕ) : List V := (List.range 13).map fun c => V.n (2 + 4 * k + c)

/-- The chain of `claim_list_last__L{k}`: `4k` cells loaded as `.n 2 …`, `64k` bytes, from the
state loaded as `clSt k`. -/
noncomputable def clSpec (k : ℕ) (atoms : List Atom) : ChainSpec :=
  ⟨(List.range (4 * k)).map (fun i => some (V.n (i + 2))), 64 * k, true, some (clSt k),
    keccakBlocks atoms⟩

/-- `claim_list_last__L{k}`'s body is the chain over the cells at its second argument from the
state at its first. -/
noncomputable def clOk (k : ℕ) (f : Fn) : Bool :=
  decide (f.params = [V.n (valf% «claim_list_last» "state"), V.n (valf% «claim_list_last» "blk")]) &&
  match splitBody f.body with
  | some (atoms, [r0, r1]) =>
    (clSpec k atoms).check atoms && retOk atoms (clSpec k atoms) r0 r1 &&
      loadsOk atoms (V.n (valf% «claim_list_last» "blk")) (clSpec k atoms).msg && stLoadsOk atoms (V.n (valf% «claim_list_last» "state")) (clSt k) 0
  | _ => false

/-- `clOk`, its searches on the index (`clOk_eq`). -/
noncomputable def clOkK (k : ℕ) (f : Fn) : Bool :=
  decide (f.params = [V.n (valf% «claim_list_last» "state"), V.n (valf% «claim_list_last» "blk")]) &&
  match splitBody f.body with
  | some (atoms, [r0, r1]) =>
    let T := atomIdx atoms
    (clSpec k atoms).checkK T && retOkK T (clSpec k atoms) r0 r1 &&
      loadsOkK T (V.n (valf% «claim_list_last» "blk")) (clSpec k atoms).msg && stLoadsOkK T (V.n (valf% «claim_list_last» "state")) (clSt k) 0
  | _ => false

theorem clOk_eq (k : ℕ) (f : Fn) : clOk k f = clOkK k f := by
  unfold clOk clOkK
  rcases splitBody f.body with _ | ⟨atoms, _ | ⟨r0, _ | ⟨r1, _ | _⟩⟩⟩ <;>
    simp only [ChainSpec.checkK_eq, retOkK_eq, loadsOkK_eq, stLoadsOkK_eq]

/-! ## The frame loops: `m` claims a frame -/

/-- The state cells a frame loop loads, from `.n st0`. -/
def grpSt (st0 : ℕ) : List V := (List.range 13).map fun c => V.n (st0 + c)

/-- The chain of a frame loop of `m` claims: `4m` cells loaded from `.n c0`, `final=0`, from the
state `grpSt st0`. -/
noncomputable def grpSpec (m c0 st0 : ℕ) (atoms : List Atom) : ChainSpec :=
  ⟨(List.range (4 * m)).map (fun i => some (V.n (i + c0))), 0, false, some (grpSt st0),
    keccakBlocks atoms⟩

/-- **A frame loop's body**: the state at `chain · x^13` (`.n 9`), the `4m` cells at
`entries · x^(4m)` (`.n ep`), the next state at `chain · x^13 · g^13`. -/
noncomputable def grpOk (fn : Fn) (f : FnId) (m c0 st0 ep : ℕ) : Bool :=
  loopShape fn f && decide (fn.params.length = 4) &&
    (grpSpec m c0 st0 (loopAtoms fn)).check (loopAtoms fn) &&
    stLoadsOk (loopAtoms fn) (V.n 9) (grpSt st0) 0 &&
    loadsOk (loopAtoms fn) (V.n ep) (grpSpec m c0 st0 (loopAtoms fn)).msg &&
    stLoadsOk (loopAtoms fn) (V.n 9)
      ((List.range 13).map ((grpSpec m c0 st0 (loopAtoms fn)).outV
        ((grpSpec m c0 st0 (loopAtoms fn)).nb - 1))) 13 &&
    monoIs (loopAtoms fn) (V.n 9) (V.n 2) (V.n 0) 13 &&
    monoIs (loopAtoms fn) (V.n ep) (V.n 3) (V.n 0) (4 * m)

/-- `grpOk`, its searches on the index of `T` (`grpOk_eq`). -/
noncomputable def grpOkK (T : Exec.Trie (List Atom)) (fn : Fn) (f : FnId) (m c0 st0 ep : ℕ) : Bool :=
  loopShapeK T fn f && decide (fn.params.length = 4) &&
    (grpSpec m c0 st0 (loopAtoms fn)).checkK T &&
    stLoadsOkK T (V.n 9) (grpSt st0) 0 &&
    loadsOkK T (V.n ep) (grpSpec m c0 st0 (loopAtoms fn)).msg &&
    stLoadsOkK T (V.n 9)
      ((List.range 13).map ((grpSpec m c0 st0 (loopAtoms fn)).outV
        ((grpSpec m c0 st0 (loopAtoms fn)).nb - 1))) 13 &&
    monoIsK T (V.n 9) (V.n 2) (V.n 0) 13 &&
    monoIsK T (V.n ep) (V.n 3) (V.n 0) (4 * m)

theorem grpOk_eq (fn : Fn) (f : FnId) (m c0 st0 ep : ℕ) :
    grpOk fn f m c0 st0 ep = grpOkK (atomIdx (loopAtoms fn)) fn f m c0 st0 ep := by
  simp only [grpOk, grpOkK, loopShapeK_eq, ChainSpec.checkK_eq, stLoadsOkK_eq, loadsOkK_eq, monoIsK_eq]

/-- `x`'s factors are `base`, `e` times `y` and `e'` times `y'`. -/
def mono2Is (atoms : List Atom) (x base y : V) (e : ℕ) (y' : V) (e' : ℕ) : Bool :=
  (monoOf atoms 40 x).isPerm (base :: List.replicate e y ++ List.replicate e' y')

/-! ## The big frame loop `claim_list_chain_loop0` (136 claims, 64 blocks) -/

/-- `claim_list_chain_loop0`'s atoms, a literal (`loop_atoms%`). -/
noncomputable def bigAtoms : List Atom := loop_atoms% «claim_list_chain_loop0»

/-- `claim_list_chain_loop0`'s atoms are the literal. -/
kernel_rfl bigAtoms_eq :
    loopAtoms (coreProgram.getD idx% «claim_list_chain_loop0» default) = bigAtoms

/-- `claim_list_chain_loop0`'s index, a literal (`atom_idx%`). -/
noncomputable def bigIdx : Exec.Trie (List Atom) := atom_idx% «claim_list_chain_loop0»

/-- `claim_list_chain_loop0`'s index is the literal. -/
kernel_rfl bigIdx_eq : atomIdx bigAtoms = bigIdx

end
end LeanVM.Guest.B1.Digest
