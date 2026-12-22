/-
  LeanVM.Guest.CoreMode.Fn.pcs_shape.ShapeDefs

  The shape record's family: what an honest instance of a function under `pcs_open` holds of the record `pcs_shape`
  wrote, at its parameters.
-/

module

public import LeanVM.Guest.B1.Pcs.Records
public import LeanVM.Guest.CoreMode.Fam.RefDefs
public import LeanVM.Guest.Data.NameStrings
public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.CoreMode.Fam.ParamRef
import LeanVM.Guest.Data.Source

/-!
# The shape record carried down

`pcs_open` has `pcs_shape` write the shape record of its size `n` (`B1.Pcs.ShapeAt`), then passes a level's cells to
`pcs_level`, `pcs_final` and `pcs_glued`, which load their counts from them and pass some on to `pcs_tree`. `ShapeQ`
says, of an instance of each of these functions, which row of the record its parameters are at. It holds at every
honest instance (`ShapeQ.lean`'s `shapeQ_all`), given `pcs_shape`'s meaning (`ShapeSound`).

* `SizeAt rd shape n`: the record of a size `n` the guest opens lies at `shape`.
* `LevelAt rd ls n l`: `ls` is where level `l`'s cells start in such a record.
* `LoopAt rd σ n l`: a loop of `pcs_open` over the levels at its counter `g^l`, its bound `g^(levels - 1)` and its
  parameter `levels`, the record's cells past its head.
* `TreeAt σ n l`: `pcs_tree`'s count parameters are level `l`'s queries, cap depth and windows.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.B1.Pcs LeanPcs
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- `pcs_shape`'s specializations, by `n - PCS_MIN_VARIABLES`, as `pcs_open` dispatches on them. -/
def shapeFns : List FnId :=
  [fn_idx% «pcs_shape__L0», fn_idx% «pcs_shape__L1», fn_idx% «pcs_shape__L2», fn_idx% «pcs_shape__L3»,
    fn_idx% «pcs_shape__L4», fn_idx% «pcs_shape__L5», fn_idx% «pcs_shape__L6», fn_idx% «pcs_shape__L7»,
    fn_idx% «pcs_shape__L8», fn_idx% «pcs_shape__L9», fn_idx% «pcs_shape__L10», fn_idx% «pcs_shape__L11»,
    fn_idx% «pcs_shape__L12», fn_idx% «pcs_shape__L13», fn_idx% «pcs_shape__L14», fn_idx% «pcs_shape__L15»,
    fn_idx% «pcs_shape__L16»]

/-- **`pcs_shape`'s meaning**: specialization `i` leaves the record of `2^(PCS_MIN_VARIABLES + i)` words at its
argument. The base of the family, proved with `pcs_shape`'s body (`B1/Pcs/ShapeFn.lean`'s `pcs_shape_sound`). -/
def ShapeSound : Prop :=
  ∀ i < shapeFns.length, ∀ (rd : Reader) (shape : E) (rets : List E),
    coreProgram.Rel rd (shapeFns.getD i 0) [shape] rets → ShapeAt rd shape (pcsMinVars + i)

/-- **The shape record of a size the guest opens lies at `shape`.** -/
def SizeAt (rd : Reader) (shape : E) (n : ℕ) : Prop :=
  pcsMinVars ≤ n ∧ n ≤ pcsMaxVars ∧ ShapeAt rd shape n

/-- **`ls` is where level `l`'s cells start** in the shape record of a size `n`. -/
def LevelAt (rd : Reader) (ls : E) (n l : ℕ) : Prop :=
  ∃ shape, SizeAt rd shape n ∧ l < levelCount n ∧ ls = levelShapePtr shape l

/-- **A loop of `pcs_open` over the levels**, at level `l`: its counter `g^l`, its bound `g^(levels - 1)`, and its
parameter `levels`, the record's cells past its head. -/
def LoopAt (rd : Reader) (σ : Val) (n l : ℕ) : Prop :=
  ∃ shape, SizeAt rd shape n ∧ l + 1 < levelCount n ∧ σ (.n 0) = gen ^ l ∧ σ (.n 1) = gen ^ (levelCount n - 1) ∧
    σ (.n 3) = shape * gen ^ pcsHead

/-- **`pcs_tree`'s count parameters are level `l`'s** of a size `n`: its queries, its cap's depth from
`PCS_CAP_MIN`, its windows less one. -/
def TreeAt (σ : Val) (n l : ℕ) : Prop :=
  pcsMinVars ≤ n ∧ n ≤ pcsMaxVars ∧ l < levelCount n ∧
    σ (.n (param% pcs_tree "n_g")) = gen ^ levelQueries n l ∧
    σ (.n (param% pcs_tree "capsel")) = gen ^ (levelCapDepth n l - pcsCapMin) ∧
    σ (.n (param% pcs_tree "wsel")) = gen ^ (levelWindows n l - 1)

/-- **The shape record at an instance**, on the reference memory: by function, the row its parameters are at. -/
def ShapeQ (r : Ref) (J : Inst) : Prop :=
  (∀ σ bufs kids, J.t = .node fn_idx% «pcs_open_loop0» σ bufs kids → ∃ n l, 1 ≤ l ∧ LoopAt r.img.read σ n l) ∧
  (∀ σ bufs kids, J.t = .node fn_idx% «pcs_open_loop1» σ bufs kids → ∃ n l, LoopAt r.img.read σ n l) ∧
  (∀ σ bufs kids, J.t = .node fn_idx% «pcs_level__L1_L6» σ bufs kids →
    ∃ n, LevelAt r.img.read (σ (.n (param% pcs_level "ls"))) n 0) ∧
  (∀ σ bufs kids, J.t = .node fn_idx% «pcs_level__L0_L5» σ bufs kids →
    ∃ n l, 0 < l ∧ l + 1 < levelCount n ∧ LevelAt r.img.read (σ (.n (param% pcs_level "ls"))) n l) ∧
  (∀ σ bufs kids, J.t = .node fn_idx% «pcs_glued» σ bufs kids →
    ∃ n l, l + 1 < levelCount n ∧ LevelAt r.img.read (σ (.n (param% pcs_glued "ls"))) n l) ∧
  (∀ σ bufs kids, J.t = .node fn_idx% «pcs_final» σ bufs kids →
    ∃ n, LevelAt r.img.read (σ (.n (param% pcs_final "ls"))) n (levelCount n - 1) ∧
      σ (.n (param% pcs_final "yrsel")) = gen ^ (residualVars n - 1)) ∧
  (∀ σ bufs kids, J.t = .node fn_idx% «pcs_tree__L1_L6» σ bufs kids → ∃ n, TreeAt σ n 0) ∧
  (∀ σ bufs kids, J.t = .node fn_idx% «pcs_tree__L0_L5» σ bufs kids → ∃ n l, 0 < l ∧ TreeAt σ n l)

end

end LeanVM.Guest.EndExec
