/-
  LeanVM.Guest.Compiled.Cpl.At

  The guest's placed functions, entry by entry, and what is asked of each for the completeness instance.
-/

module

public import LeanVM.Compiler.Complete.Spec
public import LeanVM.Guest.Compiled.Cpl.RunVals
public import LeanVM.Guest.Compiled.Piece.Layout
public import LeanVM.Guest.Compiled.Placed.List
public import LeanVM.Guest.Deployed.Data
public import LeanVM.Guest.DecoderTables.GuestPlaces
public import LeanVM.Guest.Memory.LiftPure
public import LeanVM.Guest.PlaceRows
public import LeanVM.Core.Memory.Atoms

/-!
# The guest's placed functions

`placedG i` is entry `i` of the back end's input (`guestTraced`, function `i + 1`) placed, as the generated data say
(`Placed/List.lean`); `fsWant i` is the frame size the completeness instance gives it, from the back end's table
(`Deployed.Data`): `mainCells` for `main` (its frame proper, without the jump tables), else `max 2` of its frame size.

`LayoutFacts i pf` is what is asked of entry `i` placed as `pf`, beside the soundness check and `checkC`: the calling
convention's cells (`ConventionCells`), the alignment and the counts the budget reads (`Complete.pmaxP` is the table's
`pmax`, `Complete.armsP` its `arms`, counted apart for the table's `armFn`), and the places: the table of `pf`'s places
is the decoder's row (`PlaceTable.IsRow`), from which `PlacesAre` follows (`placesAre_of_isRow`).
-/

namespace LeanVM.Guest.Compiled.Cpl

open LeanVM.Core.Memory (blockAtoms)
open LeanVM.Compiler LeanVM.Core GuestPiece

@[expose] public section

/-- The guest's placed functions, given as data (`Guest/Compiled/Placed/`). -/
noncomputable abbrev guestPlaced : List Placed := GuestPlaced.placedG

/-- A placed function of no instruction. -/
def noPlaced : Placed := ⟨⟨0, [], 0⟩, {}⟩

/-- **Entry `i` placed.** -/
noncomputable def placedG (i : ℕ) : Placed := guestPlaced.getD i noPlaced

/-- The frame size of entry `i` in the completeness instance. -/
def fsWant (i : ℕ) : ℕ :=
  if i = 0 then Deployed.Data.mainCells else max 2 (Deployed.Data.frameSizes.getD (i + 1) 0)

/-- The separately counted arms of function `i + 1` (`Deployed.Data.arms`). -/
def armsOf (i : ℕ) : List (ℕ × List (List ℕ)) := listElementOrDefault Deployed.Data.arms (i + 1) []

/-- Whether function `i + 1`'s arms are counted separately: it is `Deployed.Data.armFn`. -/
def keyedOf (i : ℕ) : Bool := i + 1 == Deployed.Data.armFn

/-- Function `i + 1`'s place codes (`DecoderTables.guestPlacesList`). -/
def placesRow (i : ℕ) : List ℕ := DecoderTables.guestPlacesList.getD (i + 1) []

/-- **The code of a place** in the decoder's table (`placeWith`): `0` for no place, the cell `n`
as `n`, the cell `n` shifted by `g^e` as `n + 2^20 * (e + 1)`; none for cell `0` or a cell past
`2^20`. -/
def codeOf : Option Loc → Option ℕ
  | none => some 0
  | some (.cell n) => if 0 < n ∧ n < 2 ^ 20 then some n else none
  | some (.shifted n e) => if n < 2 ^ 20 then some (n + 2 ^ 20 * (e + 1)) else none

/-- Every value a core function names is `⟨[], 0, k⟩` for some `k` below `n`. -/
def valsBelow (f : Fn) (n : ℕ) : Bool :=
  (f.params ++ Stmt.valsList f.body).all fun v => v.path.isEmpty && v.tag == 0 && Nat.blt v.idx n

/-- **The places are the row's codes**: a value with a place is `⟨[], 0, k⟩`, value `⟨[], 0, k⟩`'s
place has code `row[k]` (`codeOf`) for `k` below the row's length, and every value the core
function `f` names is `⟨[], 0, k⟩` for such a `k`. -/
structure PlacesAre (f : Fn) (locs : VMap Loc) (row : List ℕ) : Prop where
  keys : ∀ (v : V) (l : Loc), locs[v]? = some l → v = ⟨[], 0, v.idx⟩
  codes : ∀ k (hk : k < row.length), codeOf locs[(⟨[], 0, k⟩ : V)]? = some row[k]
  core : ∀ v ∈ f.params ++ Stmt.valsList f.body, v = ⟨[], 0, v.idx⟩ ∧ v.idx < row.length

/-- **The cells of the calling convention, and one value a cell**: the parameters are in the cells from
`Compiler.argBase` on, the words of each `ret` in those after them, and two values of frame runs in one cell are one
value. -/
structure ConventionCells (tf : TracedFn) (pf : Placed) : Prop where
  params : ∀ k (hk : k < tf.core.params.length), Complete.cellP pf.locs tf.core.params[k] = some (argBase + k)
  rets : ∀ vs ∈ retL tf.core.body, ∀ k (hk : k < vs.length),
    Complete.cellP pf.locs vs[k] = some (argBase + tf.core.params.length + k)
  runsFun : ∀ v ∈ runVals (blockAtoms tf.core.body), ∀ v' ∈ runVals (blockAtoms tf.core.body),
    ∀ c, Complete.cellP pf.locs v = some c → Complete.cellP pf.locs v' = some c → v = v'

/-- **What is asked of entry `i`, placed as `pf`, beside the two checks of its body**: its layout, its statements
aligned with the placed ones, its path maxima and arms the back end's table's, and its places the decoder's row, which
every value the core function names is below. -/
structure LayoutFacts (i : ℕ) (pf : Placed) : Prop where
  convention : ConventionCells (guestTraced.getD i default) pf
  aligned : Complete.alL pf.fn.body (guestTraced.getD i default).core.body = true
  pmax : Complete.ofCnt (Complete.pmaxP (keyedOf i) pf) = Deployed.Data.pmax.getD (i + 1) []
  arms : Complete.armsP (keyedOf i) (guestTraced.getD i default) pf = armsOf i
  row : ∃ t : PlaceTable, pf.locs = t.locs ∧ t.IsRow (rowOf i)
  vals : valsBelow (guestTraced.getD i default).core (rowOf i).length = true

end
end LeanVM.Guest.Compiled.Cpl
