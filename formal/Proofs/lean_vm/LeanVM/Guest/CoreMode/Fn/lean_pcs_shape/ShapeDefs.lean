/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.ShapeDefs

  The shape record's family: what an honest instance of a function under `lean_pcs_open` holds of the
  record `lean_pcs_shape` wrote, at its parameters.
-/

module

public import LeanVM.Guest.B1.LeanPcs.Records
public import LeanVM.Guest.B1.LeanPcs.ShapeFn
public import LeanVM.Guest.CoreMode.Fam.PRef
public import LeanVM.Guest.Data.NameStrings
public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.CoreMode.Fam.ParamRef
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.Program.LeanPcsOpeningProofs

/-!
# The shape record carried down

`lean_pcs_open` has `lean_pcs_shape` write the shape record of its size `n` (`B1.LeanPcs.ShapeAt`), then passes a
level's cells to `lean_pcs_level`, `lean_pcs_final` and `lean_pcs_glued`, which load their counts from them and
pass some on to `lean_pcs_tree`. `ShapeQ` says, of an instance of each of these functions, which row of
the record its parameters are at. It holds at every honest instance (`ShapeQ.lean`'s `shapeQ_all`),
given `lean_pcs_shape`'s meaning (`ShapeSound`).

* `SizeAt rd shape n`: the record of a size `n` the guest opens lies at `shape`.
* `LevelAt rd ls n l`: `ls` is where level `l`'s cells start in such a record.
* `LoopAt rd σ n l`: a loop of `lean_pcs_open` over the levels at its counter `g^l`, its bound
  `g^(levels - 1)` and its parameter `levels`, the record's cells past its head.
* `TreeAt σ n l`: `lean_pcs_tree`'s count parameters are level `l`'s queries, cap depth and windows.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1.LeanPcs LeanPcs
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- **`lean_pcs_shape`'s meaning**: specialization `i` leaves the record of `2^(LEAN_PCS_MIN_VARIABLES + i)`
words at its argument (`B1.LeanPcs.shapeFns`, by `n - LEAN_PCS_MIN_VARIABLES`, as `lean_pcs_open` dispatches on
them). The base of the family: `B1/LeanPcs/ShapeFn.lean`'s `lean_pcs_shape_sound` (`Sound.lean`'s
`shapeSound`). -/
def ShapeSound : Prop :=
  ∀ i < shapeFns.length, ∀ (rd : Reader) (shape : E) (rets : List E),
    coreProgram.Rel rd (shapeFns.getD i 0) [shape] rets → ShapeAt rd shape (leanPcsMinVars + i)

/-- **The shape record of a size the guest opens lies at `shape`.** -/
def SizeAt (rd : Reader) (shape : E) (n : ℕ) : Prop :=
  leanPcsMinVars ≤ n ∧ n ≤ leanPcsMaxVars ∧ ShapeAt rd shape n

/-- **`ls` is where level `l`'s cells start** in the shape record of a size `n`. -/
def LevelAt (rd : Reader) (ls : E) (n l : ℕ) : Prop :=
  ∃ shape, SizeAt rd shape n ∧ l < levelCount n ∧ ls = levelShapePtr shape l

/-- **A loop of `lean_pcs_open` over the levels**, at level `l`: its counter `g^l`, its bound
`g^(levels - 1)`, and its parameter `levels`, the record's cells past its head. -/
def LoopAt (rd : Reader) (σ : Val) (n l : ℕ) : Prop :=
  ∃ shape, SizeAt rd shape n ∧ l + 1 < levelCount n ∧ σ (.n 0) = gen ^ l ∧ σ (.n 1) = gen ^
      (levelCount n - 1) ∧
    σ (.n 3) = shape * gen ^ leanPcsHead

/-- **`lean_pcs_tree`'s count parameters are level `l`'s** of a size `n`: its queries, its cap's depth
from `LEAN_PCS_CAP_MIN`, its windows less one. -/
def TreeAt (σ : Val) (n l : ℕ) : Prop :=
  leanPcsMinVars ≤ n ∧ n ≤ leanPcsMaxVars ∧ l < levelCount n ∧
    σ (.n (param% lean_pcs_tree "n_g")) = gen ^ levelQueries n l ∧
    σ (.n (param% lean_pcs_tree "capsel")) = gen ^ (levelCapDepth n l - leanPcsCapMin) ∧
    σ (.n (param% lean_pcs_tree "wsel")) = gen ^ (levelWindows n l - 1)

/-- **The shape record at an instance**, on the reference memory: by function, the row its
parameters are at. -/
def ShapeQ (r : PRef) (J : Inst) : Prop :=
  (∀ σ bufs kids, J.t = .node fn_idx% «lean_pcs_open_loop0» σ bufs kids → ∃ n l, 1 ≤ l ∧
      LoopAt r.img.read σ n l) ∧
  (∀ σ bufs kids, J.t = .node fn_idx% «lean_pcs_open_loop1» σ bufs kids → ∃ n l,
      LoopAt r.img.read σ n l) ∧
  (∀ σ bufs kids, J.t = .node fn_idx% «lean_pcs_level__L1_L6» σ bufs kids →
    ∃ n, LevelAt r.img.read (σ (.n (param% lean_pcs_level "ls"))) n 0) ∧
  (∀ σ bufs kids, J.t = .node fn_idx% «lean_pcs_level__L0_L5» σ bufs kids →
    ∃ n l, 0 < l ∧ l + 1 < levelCount n ∧ LevelAt r.img.read (σ (.n (param% lean_pcs_level "ls"))) n l) ∧
  (∀ σ bufs kids, J.t = .node fn_idx% «lean_pcs_glued» σ bufs kids →
    ∃ n l, l + 1 < levelCount n ∧ LevelAt r.img.read (σ (.n (param% lean_pcs_glued "ls"))) n l) ∧
  (∀ σ bufs kids, J.t = .node fn_idx% «lean_pcs_final» σ bufs kids →
    ∃ n, LevelAt r.img.read (σ (.n (param% lean_pcs_final "ls"))) n (levelCount n - 1) ∧
      σ (.n (param% lean_pcs_final "yrsel")) = gen ^ (residualVars n - 1)) ∧
  (∀ σ bufs kids, J.t = .node fn_idx% «lean_pcs_tree__L1_L6» σ bufs kids → ∃ n, TreeAt σ n 0) ∧
  (∀ σ bufs kids, J.t = .node fn_idx% «lean_pcs_tree__L0_L5» σ bufs kids → ∃ n l, 0 < l ∧ TreeAt σ n l)

end

end LeanVM.Guest.EndExec
