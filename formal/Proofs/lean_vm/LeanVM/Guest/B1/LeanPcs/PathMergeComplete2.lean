/-
  LeanVM.Guest.B1.LeanPcs.PathMergeComplete2

  `lean_pcs_merge`, conversely: the honest frame of a merged path's call, and the body on it.
-/

module

public import LeanVM.Guest.B1.LeanPcs.PathMergeComplete1
import LeanVM.Guest.B1.LeanPcs.PathMerge
import LeanVM.Guest.B1.LeanPcs.Walk
import LeanVM.Core.Value.Bits
import LeanVM.Core.Lemmas
import Mathlib.Tactic.IntervalCases

/-!
# A merged path's call, conversely

`MergeV` is what an honest call of `lean_pcs_path` at a tie `3 + d` is made of: the tie's level and the
path's place, the positions of the path, of the path before and of the owner, the call's argument
words, the words its loads read (the windows pointers, the owner's run), the path's node at the
parting level, and, as free words, what the `shake` calls return: each walked window's run and the
part's.

* `MergeV.val`: the honest value of each number from the windows pointer on: the first
  `lean_pcs_parted` (`partedVal`), the owner's checks (`ownerVal`), the second `lean_pcs_parted`, the walk
  (`pwV`), the part (`selVal`, `partTailVal`), then the owner's run, the node's and the sibling's
  cells and the record's rest (`MergeV.tailVal`). The memory enters through the range checks' words
  only (`rcLow`);
* `PpMergeAt rd σ M`: the valuation `σ` holds the call's arguments and honest values;
  `ppMergeVal rd M`: the frame that does (`ppMergeVal_params`, `ppMergeVal_at`);
* `ppMergeLoads M`: the words the call loads, part by part;
* **`ppMerge_in`**: at such a valuation, each load of `lean_pcs_merge` reads a word of `ppMergeLoads`
  and every other statement holds, on a memory defined below `2^κ`, for any call relation in
  which the `shake_window` and `shake_part` calls and `lean_pcs_same_digest`'s hold;
* `ppMerge_pre_in`, **`ppMerge_holds`**: so do the body's statements before its return, and the
  body holds, returning `0`, on a memory that holds the loads;
* `PpMergeAt.owner_eq`, `PpMergeAt.walk`, `PpMergeAt.sel_eq`, `PpMergeAt.prun_eq`,
  `PpMergeAt.same_eq`: the valuation at the hinted owner, at each dispatch's selector and result,
  and at `lean_pcs_same_digest`'s arguments;
* **`ppMergeLoads_held`**: a memory holds the loads where it holds the three positions' windows,
  the split tables, the cells of the path's and of the owner's records, the owner's sibling and
  the path's node at the parting level.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open _root_.LeanPcs

@[expose] public section

variable {C : CallRel} {rd : Reader}

/-! ## Where the parts start -/

theorem ppOwner_eq (d : ℕ) : ppOwner d = ppF + 1 + 2 * ppAbove d + 6 := rfl

theorem ppOwins_eq (d : ℕ) : ppOwins d = ppOwner d + 17 := rfl

theorem ppMergeK_eq (d : ℕ) : ppMergeK d = ppOwner d + 18 + 2 * ppAbove d + 6 := rfl

theorem ppMergeX_eq (d w : ℕ) : ppMergeX d w = ppMergeK d + pwLen (ppI w d) := pwEnd_eq _ _

/-- The first value after a part: after the selector's values, the range check's, the pointer to
the node above the walked windows past the first window, and the run. -/
theorem ppMergeY_part {d w : ℕ} (hb : ppB d ≠ 0) :
    ppMergeY d w =
      ppMergeX d w + ppPartV (ppB d) 0 + 5 + (if ppI w d = 0 then 0 else 2) + 1 := by
  rw [ppMergeY, ite_eq_right hb, ppRunV, ppPartV_add]

theorem ppMergeY_none {d w : ℕ} (hb : ppB d = 0) : ppMergeY d w = ppMergeX d w := by
  rw [ppMergeY, ite_eq_left hb]

theorem ppMergeX_le_Y (d w : ℕ) : ppMergeX d w ≤ ppMergeY d w := by
  by_cases hb : ppB d = 0
  · exact le_of_eq (ppMergeY_none hb).symm
  · have h := ppMergeY_part (w := w) hb
    omega

/-! ## The honest frame -/

/-- **What an honest call of `lean_pcs_path` at a tie `3 + d` is made of.** -/
structure MergeV where
  /-- The levels below the cap's leaves at which the path parts from the path before. -/
  d : ℕ
  /-- The windows below the cap, and the cap's depth. -/
  w : ℕ
  cd : ℕ
  /-- The path's place in the walk, its owner's, and the owner's rest. -/
  j : ℕ
  o : ℕ
  rest : ℕ
  /-- The positions of the path, of the path before and of the owner. -/
  q : ℕ
  qp : ℕ
  qo : ℕ
  /-- The call's arguments but `xi = g^j`. -/
  leaf : E
  rc : E
  prev : E
  links : E
  tabs : E
  cap : E
  flags : E
  /-- The windows pointers of the path, of the path before and of the owner. -/
  wins : E
  pwins : E
  owins : E
  /-- The owner's run of the window where the path parts. -/
  orun : E
  /-- The path's node at the parting level. -/
  node : Digest320
  /-- What the `shake_window` calls return: the walked windows' runs. -/
  run : ℕ → E
  /-- What the `shake_part` call returns: the part's run. -/
  prun : E

namespace MergeV

variable (M : MergeV)

/-- The call's arguments. -/
def args : List E := [M.leaf, M.rc, M.prev, M.links, gen ^ M.j, M.tabs, M.cap, M.flags]

/-- The pointer to the node above the walked windows: the leaf's, or the last run moved by
`LEAN_PCS_TOP`. -/
def top : E :=
  if ppI M.w M.d = 0 then M.leaf else M.run (ppI M.w M.d - 1) * gen ^ leanPcsTop

/-- The word through which the path's node at the parting level is loaded: the leaf's pointer or
the last walked run, or the part's run. -/
def nodeP : E :=
  if ppB M.d = 0 then (if ppI M.w M.d = 0 then M.leaf else M.run (ppI M.w M.d - 1)) else M.prun

/-- **The honest values after the part**, value `ppMergeY d w + k`: the owner's run, the node's
three cells, the owner's sibling's cells `0`, `2` and `1`, `g^(d + 1)` and the returned `0`. -/
def tailVal : ℕ → E
  | 0 => M.orun
  | 1 => (digestOdd M.node).getD 0 0
  | 2 => (digestOdd M.node).getD 1 0
  | 3 => (digestOdd M.node).getD 2 0
  | 4 => (digestSib M.node).getD 0 0
  | 5 => (digestSib M.node).getD 2 0
  | 6 => (digestSib M.node).getD 1 0
  | 7 => gen ^ (M.d + 1)
  | _ => 0

/-- **The honest value of number `k`**, from the windows pointer on. -/
noncomputable def val (rd : Reader) (k : ℕ) : E :=
  if k < ppF then M.wins
  else if k = ppF then M.pwins
  else if k < ppOwner M.d then
    partedVal M.tabs M.q M.qp (ppI M.w M.d) (ppAbove M.d) (ppB M.d) M.w M.cd (k - (ppF + 1))
  else if k ≤ ppOwins M.d then
    ownerVal rd M.links M.owins M.j M.o M.d M.rest (k - ppOwner M.d)
  else if k < ppMergeK M.d then
    partedVal M.tabs M.q M.qo (ppI M.w M.d) (ppAbove M.d) (ppB M.d) M.w M.cd
      (k - (ppOwins M.d + 1))
  else if k < ppMergeX M.d M.w then pwV rd M.q M.run (k - ppMergeK M.d)
  else if k < ppMergeY M.d M.w then
    (if k ≤ ppPartV (ppB M.d) (ppMergeX M.d M.w) then
      selVal (ppB M.d) (pathWindow M.q (ppI M.w M.d)) (k - ppMergeX M.d M.w)
    else
      partTailVal rd (partArmOf (ppB M.d) (pathWindow M.q (ppI M.w M.d))) (ppI M.w M.d) M.top
        M.prun (k - ppPartV (ppB M.d) (ppMergeX M.d M.w)))
  else M.tailVal (k - ppMergeY M.d M.w)

/-! ### The values, part by part -/

theorem val_wins (rd : Reader) {k : ℕ} (hk : k < ppF) : M.val rd k = M.wins := by
  rw [val, ite_eq_left hk]

theorem val_pwins (rd : Reader) : M.val rd ppF = M.pwins := by
  rw [val, ite_eq_right (by omega), ite_eq_left rfl]

theorem val_parted1 (rd : Reader) {o : ℕ} (ho : o < 2 * ppAbove M.d + 6) :
    M.val rd (ppF + 1 + o) =
      partedVal M.tabs M.q M.qp (ppI M.w M.d) (ppAbove M.d) (ppB M.d) M.w M.cd o := by
  have hO := ppOwner_eq M.d
  rw [val, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    Nat.add_sub_cancel_left]

theorem val_owner (rd : Reader) {k : ℕ} (hk : k < 18) :
    M.val rd (ppOwner M.d + k) = ownerVal rd M.links M.owins M.j M.o M.d M.rest k := by
  have hO := ppOwner_eq M.d
  have hW := ppOwins_eq M.d
  rw [val, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem val_parted2 (rd : Reader) {k : ℕ} (hk : k < 2 * ppAbove M.d + 6) :
    M.val rd (ppOwins M.d + 1 + k) =
      partedVal M.tabs M.q M.qo (ppI M.w M.d) (ppAbove M.d) (ppB M.d) M.w M.cd k := by
  have hO := ppOwner_eq M.d
  have hW := ppOwins_eq M.d
  have hK := ppMergeK_eq M.d
  rw [val, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem val_walk (rd : Reader) {o : ℕ} (ho : o < pwLen (ppI M.w M.d)) :
    M.val rd (ppMergeK M.d + o) = pwV rd M.q M.run o := by
  have hO := ppOwner_eq M.d
  have hW := ppOwins_eq M.d
  have hK := ppMergeK_eq M.d
  have hX := ppMergeX_eq M.d M.w
  rw [val, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    Nat.add_sub_cancel_left]

theorem val_sel (rd : Reader) (hb : ppB M.d ≠ 0) {k : ℕ} (hk : k ≤ ppPartV (ppB M.d) 0) :
    M.val rd (ppMergeX M.d M.w + k) = selVal (ppB M.d) (pathWindow M.q (ppI M.w M.d)) k := by
  have hO := ppOwner_eq M.d
  have hW := ppOwins_eq M.d
  have hK := ppMergeK_eq M.d
  have hX := ppMergeX_eq M.d M.w
  have hY := ppMergeY_part (w := M.w) hb
  have hP := ppPartV_add (ppB M.d) (ppMergeX M.d M.w)
  rw [val, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem val_partTail (rd : Reader) (hb : ppB M.d ≠ 0) {k : ℕ} (h1 : 1 ≤ k)
    (hk : k ≤ 5 + if ppI M.w M.d = 0 then 0 else 2) :
    M.val rd (ppPartV (ppB M.d) (ppMergeX M.d M.w) + k) =
      partTailVal rd (partArmOf (ppB M.d) (pathWindow M.q (ppI M.w M.d))) (ppI M.w M.d) M.top
        M.prun k := by
  have hO := ppOwner_eq M.d
  have hW := ppOwins_eq M.d
  have hK := ppMergeK_eq M.d
  have hX := ppMergeX_eq M.d M.w
  have hY := ppMergeY_part (w := M.w) hb
  have hP := ppPartV_add (ppB M.d) (ppMergeX M.d M.w)
  rw [val, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem val_tail (rd : Reader) (k : ℕ) : M.val rd (ppMergeY M.d M.w + k) = M.tailVal k := by
  have hO := ppOwner_eq M.d
  have hW := ppOwins_eq M.d
  have hK := ppMergeK_eq M.d
  have hX := ppMergeX_eq M.d M.w
  have hYX := ppMergeX_le_Y M.d M.w
  rw [val, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-! ## The loads -/

/-- The path's and the previous record's windows pointers. -/
def headLoads : Loads := [(M.rc, recWins, M.wins), (M.prev, recWins, M.pwins)]

/-- The words loaded after the part: the owner's run pointer, the node's three cells, the owner's
sibling's cells `0`, `2` and `1`, and the record's rest. -/
def tailLoads : Loads :=
  ([(pathRecPtr M.links M.o, ppI M.w M.d, M.orun)] ++
    ((List.range 3).map fun t ↦
      (M.nodeP, ppNodeOff M.d M.w + t, (digestOdd M.node).getD t 0))) ++
  [(M.orun, leanPcsBlk * ppB M.d + leanPcsSib, (digestSib M.node).getD 0 0),
    (M.orun, leanPcsBlk * ppB M.d + leanPcsSib + 2, (digestSib M.node).getD 2 0),
    (M.orun, leanPcsBlk * ppB M.d + leanPcsSib + 1, (digestSib M.node).getD 1 0),
    (M.rc, recRest, gen ^ (M.d + 1))]

end MergeV

/-- **The words the call loads**, part by part: the windows pointers, `lean_pcs_parted` against the
path before, the owner's checks, the walk, the part, and what follows. -/
def ppMergeLoads (M : MergeV) : Loads :=
  List.flatten [M.headLoads,
    partedLoads M.wins M.pwins M.tabs M.q M.qp (ppI M.w M.d) (ppAbove M.d) (ppB M.d) M.w M.cd,
    ownerLoads M.links M.owins M.o M.rest ++
      partedLoads M.wins M.owins M.tabs M.q M.qo (ppI M.w M.d) (ppAbove M.d) (ppB M.d) M.w M.cd,
    pwLoads M.wins M.rc M.q (ppI M.w M.d) M.run,
    if ppB M.d = 0 then []
      else partLoads M.wins M.rc (ppI M.w M.d) (pathWindow M.q (ppI M.w M.d)) M.prun,
    M.tailLoads]

namespace MergeV

variable {M : MergeV}

theorem mem_loads_head {x : E × ℕ × E} (h : x ∈ M.headLoads) : x ∈ ppMergeLoads M :=
  List.mem_flatten.mpr ⟨_, .head _, h⟩

theorem mem_loads_parted1 {x : E × ℕ × E}
    (h : x ∈ partedLoads M.wins M.pwins M.tabs M.q M.qp (ppI M.w M.d) (ppAbove M.d) (ppB M.d)
      M.w M.cd) : x ∈ ppMergeLoads M :=
  List.mem_flatten.mpr ⟨_, .tail _ (.head _), h⟩

theorem mem_loads_owner {x : E × ℕ × E}
    (h : x ∈ ownerLoads M.links M.owins M.o M.rest ++
      partedLoads M.wins M.owins M.tabs M.q M.qo (ppI M.w M.d) (ppAbove M.d) (ppB M.d) M.w
        M.cd) : x ∈ ppMergeLoads M :=
  List.mem_flatten.mpr ⟨_, .tail _ (.tail _ (.head _)), h⟩

theorem mem_loads_walk {x : E × ℕ × E}
    (h : x ∈ pwLoads M.wins M.rc M.q (ppI M.w M.d) M.run) : x ∈ ppMergeLoads M :=
  List.mem_flatten.mpr ⟨_, .tail _ (.tail _ (.tail _ (.head _))), h⟩

theorem mem_loads_part {x : E × ℕ × E} (hb : ppB M.d ≠ 0)
    (h : x ∈ partLoads M.wins M.rc (ppI M.w M.d) (pathWindow M.q (ppI M.w M.d)) M.prun) :
    x ∈ ppMergeLoads M :=
  List.mem_flatten.mpr ⟨_, .tail _ (.tail _ (.tail _ (.tail _ (.head _)))), by
    rw [ite_eq_right hb]
    exact h⟩

theorem mem_loads_tail {x : E × ℕ × E} (h : x ∈ M.tailLoads) : x ∈ ppMergeLoads M :=
  List.mem_flatten.mpr ⟨_, .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))), h⟩

theorem mem_loads_orun : (pathRecPtr M.links M.o, ppI M.w M.d, M.orun) ∈ ppMergeLoads M :=
  mem_loads_tail (List.mem_append_left _ (List.mem_append_left _ (.head _)))

theorem mem_loads_node {k : ℕ} (hk : k < 3) :
    (M.nodeP, ppNodeOff M.d M.w + k, (digestOdd M.node).getD k 0) ∈ ppMergeLoads M :=
  mem_loads_tail (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)))

theorem mem_loads_last {x : E × ℕ × E}
    (h : x ∈ [(M.orun, leanPcsBlk * ppB M.d + leanPcsSib, (digestSib M.node).getD 0 0),
      (M.orun, leanPcsBlk * ppB M.d + leanPcsSib + 2, (digestSib M.node).getD 2 0),
      (M.orun, leanPcsBlk * ppB M.d + leanPcsSib + 1, (digestSib M.node).getD 1 0),
      (M.rc, recRest, gen ^ (M.d + 1))]) : x ∈ ppMergeLoads M :=
  mem_loads_tail (List.mem_append_right _ h)

end MergeV

/-! ## The valuation -/

/-- **The valuation holds the honest values of the call `M`**: its arguments, and each value from
the windows pointer on (`MergeV.val`). -/
structure PpMergeAt (rd : Reader) (σ : Val) (M : MergeV) : Prop where
  leaf_eq : σ ppLeaf = M.leaf
  rec_eq : σ ppRec = M.rc
  prev_eq : σ ppPrev = M.prev
  links_eq : σ ppLinks = M.links
  xi_eq : σ ppXi = gen ^ M.j
  tabs_eq : σ ppTabs = M.tabs
  cap_eq : σ ppCap = M.cap
  flags_eq : σ ppFlags = M.flags
  vals : ∀ k, ppF ≤ k + 1 → σ (.n k) = M.val rd k

/-- **The honest frame of the call.** -/
noncomputable def ppMergeVal (rd : Reader) (M : MergeV) : Val := ppFrame M.args (M.val rd)

/-- The frame takes the parameters to the call's arguments. -/
theorem ppMergeVal_params (rd : Reader) (M : MergeV) :
    ppParams.map (ppMergeVal rd M) = M.args :=
  ppFrame_params _ _ _ _ _ _ _ _ _

/-- The frame holds the call's honest values. -/
theorem ppMergeVal_at (rd : Reader) (M : MergeV) : PpMergeAt rd (ppMergeVal rd M) M where
  leaf_eq := ppFrame_arg (by decide)
  rec_eq := ppFrame_arg (by decide)
  prev_eq := ppFrame_arg (by decide)
  links_eq := ppFrame_arg (by decide)
  xi_eq := ppFrame_arg (by decide)
  tabs_eq := ppFrame_arg (by decide)
  cap_eq := ppFrame_arg (by decide)
  flags_eq := ppFrame_arg (by decide)
  vals := fun _ hk ↦ ppFrame_val hk

namespace PpMergeAt

variable {σ : Val} {M : MergeV}

theorem wins_eq (h : PpMergeAt rd σ M) : σ ppWins = M.wins :=
  (h.vals _ (by decide)).trans (M.val_wins rd (by decide))

/-- The valuation holds the walk's honest values. -/
theorem walk (h : PpMergeAt rd σ M) : PwHonest rd σ (ppMergeK M.d) (ppI M.w M.d) M.q M.run :=
  pwHonest_of fun o ho ↦ by
    have hO := ppOwner_eq M.d
    have hK := ppMergeK_eq M.d
    rw [h.vals _ (by omega), M.val_walk rd ho]

/-- The values after the part. -/
theorem tail_eq (h : PpMergeAt rd σ M) (k : ℕ) :
    σ (.n (ppMergeY M.d M.w + k)) = M.tailVal k := by
  have hO := ppOwner_eq M.d
  have hK := ppMergeK_eq M.d
  have hX := ppMergeX_eq M.d M.w
  have hYX := ppMergeX_le_Y M.d M.w
  rw [h.vals _ (by omega), M.val_tail rd k]

/-- **The hinted owner**: the word `lean_pcs_owners` gives. -/
theorem owner_eq (h : PpMergeAt rd σ M) : σ (.n (ppOwner M.d)) = gen ^ M.o := by
  have hO := ppOwner_eq M.d
  exact (h.vals _ (show ppF ≤ ppOwner M.d + 0 + 1 by omega)).trans
      (M.val_owner rd (k := 0) (by decide))

/-- **The part's selector** is `g^(the part's arm)`. -/
theorem sel_eq (h : PpMergeAt rd σ M) (hb : ppB M.d ≠ 0) :
    σ (.n (ppPartV (ppB M.d) (ppMergeX M.d M.w))) =
      gen ^ partArmOf (ppB M.d) (pathWindow M.q (ppI M.w M.d)) := by
  have hO := ppOwner_eq M.d
  have hK := ppMergeK_eq M.d
  have hX := ppMergeX_eq M.d M.w
  rw [ppPartV_add, h.vals _ (by omega), M.val_sel rd hb le_rfl, selVal_arm]

/-- **The part's run**: what its call returns. -/
theorem prun_eq (h : PpMergeAt rd σ M) (hb : ppB M.d ≠ 0) :
    σ (.n (ppRunV (ppI M.w M.d) (ppB M.d) (ppMergeX M.d M.w))) = M.prun := by
  have hO := ppOwner_eq M.d
  have hK := ppMergeK_eq M.d
  have hX := ppMergeX_eq M.d M.w
  have hP := ppPartV_add (ppB M.d) (ppMergeX M.d M.w)
  rw [ppRunV, Nat.add_assoc, h.vals _ (by omega),
    M.val_partTail rd hb (Nat.le_trans (by decide : 1 ≤ 5) (Nat.le_add_right 5 _)) le_rfl,
    partTailVal_run]

/-- **`lean_pcs_same_digest`'s arguments**: the node's cells, then its even cells. -/
theorem same_eq (h : PpMergeAt rd σ M) :
    [σ (.n (ppMergeY M.d M.w + 1)), σ (.n (ppMergeY M.d M.w + 2)),
      σ (.n (ppMergeY M.d M.w + 3)), σ (.n (ppMergeY M.d M.w + 4)),
      σ (.n (ppMergeY M.d M.w + 5)), σ (.n (ppMergeY M.d M.w + 6))] =
      digestOdd M.node ++ digestEven M.node := by
  rw [h.tail_eq 1, h.tail_eq 2, h.tail_eq 3, h.tail_eq 4, h.tail_eq 5, h.tail_eq 6]
  rfl

end PpMergeAt

/-! ## The body at the frame -/

/-- `lean_pcs_path`'s statements before its return, at a tie `3 + d`, are `lean_pcs_merge`'s. -/
theorem leanPcsPathA_merge (d w : ℕ) : leanPcsPathA (3 + d) w = ppMergeT d w := by
  rw [leanPcsPathA, ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- The returned value of a tie `3 + d` is the ninth after the part. -/
theorem ppRet_merge (d w : ℕ) : ppRet (3 + d) w = ppMergeY d w + 8 := by
  rw [ppRet, ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- **`lean_pcs_merge` at the honest frame**: each of its loads reads a word of `MergeV.loads`, and
every other statement holds, on a memory defined below `2^κ`, `6 ≤ κ`: for a tie's level in the
tree, an owner before the path with a rest at most `d`, a window whose parting bit is `1`, and any
call relation in which the walked windows' `shake_window` calls, the part's `shake_part` call and
`lean_pcs_same_digest` on the node's cells hold. -/
theorem ppMerge_in {κ : ℕ} (hκ : 6 ≤ κ) (hlow : LowDef κ rd) {σ : Val} {M : MergeV}
    (hσ : PpMergeAt rd σ M) (hd : M.d < qw * M.w) (hw4 : M.w ≤ 4) (hoj : M.o < M.j)
    (hj : M.j ≤ 2 ^ κ) (hrest : M.rest ≤ M.d)
    (hbit : pathWindow M.q (ppI M.w M.d) / 2 ^ ppB M.d % 2 = 1)
    (hwalk : ∀ v < ppI M.w M.d, C (shakeWindowNames.getD (pathWindow M.q v) 0)
      [if v = 0 then M.leaf else M.run (v - 1) * gen ^ leanPcsTop] [M.run v])
    (hpart : ppB M.d ≠ 0 →
      C (shakePartNames.getD (partArmOf (ppB M.d) (pathWindow M.q (ppI M.w M.d))) 0) [M.top]
        [M.prun])
    (hsame : C fn_idx% «lean_pcs_same_digest» (digestOdd M.node ++ digestEven M.node) []) :
    BlockIn C rd σ (ppMergeLoads M) (leanPcsPathA (3 + M.d) M.w) := by
  have hO := ppOwner_eq M.d
  have hW := ppOwins_eq M.d
  have hK := ppMergeK_eq M.d
  have hX := ppMergeX_eq M.d M.w
  -- the arguments and the pointers
  have a_leaf := hσ.leaf_eq
  have a_rec := hσ.rec_eq
  have a_prev := hσ.prev_eq
  have a_links := hσ.links_eq
  have a_xi := hσ.xi_eq
  have a_tabs := hσ.tabs_eq
  have hwins := hσ.wins_eq
  have hpwins : σ (.n ppF) = M.pwins := (hσ.vals _ (by omega)).trans (M.val_pwins rd)
  have hpw := hσ.walk
  -- the values after the part
  have t := hσ.tail_eq
  have horec : σ (.n (ppOrec M.d)) = pathRecPtr M.links M.o :=
    (hσ.vals _ (show ppF ≤ ppOwner M.d + 11 + 1 by omega)).trans
      (M.val_owner rd (k := 11) (by decide))
  rw [leanPcsPathA_merge]
  unfold ppMergeT
  simp only [blockIn_append]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · -- the windows pointers
    exact blockIn_cons.mpr ⟨stmtIn_load_of a_rec hwins (MergeV.mem_loads_head (.head _)),
      blockIn_cons.mpr ⟨stmtIn_load_of a_prev hpwins
        (MergeV.mem_loads_head (.tail _ (.head _))), blockIn_nil⟩⟩
  · -- `lean_pcs_parted` against the path before
    exact (ppParted_in hwins hpwins a_tabs fun o ho ↦
      (hσ.vals _ (by omega)).trans (M.val_parted1 rd ho)).mono fun _ ↦
        MergeV.mem_loads_parted1
  · -- the owner's checks
    exact (ppOwner_in (by omega) hlow hd hw4 hoj hj hrest a_xi a_links a_tabs hwins
      (fun k hk ↦ (hσ.vals _ (by omega)).trans (M.val_owner rd hk))
      (fun k hk ↦ (hσ.vals _ (by omega)).trans (M.val_parted2 rd hk))).mono fun _ ↦
        MergeV.mem_loads_owner
  · -- the walk
    refine leanPcsWalk_in hκ hlow hpw (fun v hv ↦ ?_) (fun v hv ↦ ?_) (fun v hv ↦ ?_)
    · rw [hwins]
      exact MergeV.mem_loads_walk (mem_pwLoads_win hv)
    · rw [a_rec]
      exact MergeV.mem_loads_walk (mem_pwLoads_run hv)
    · rw [a_leaf]
      exact hwalk v hv
  · -- the part
    by_cases hb : ppB M.d = 0
    · rw [ppPartT, ite_eq_left hb]
      exact blockIn_nil
    · have hY := ppMergeY_part (w := M.w) hb
      have hP := ppPartV_add (ppB M.d) (ppMergeX M.d M.w)
      have hup : σ (.n (ppUpper M.d)) =
          gen ^ (pathWindow M.q (ppI M.w M.d) / 2 ^ (ppB M.d + 1)) :=
        (hσ.vals _ (show ppF ≤ ppF + 1 + (2 * ppAbove M.d + 4) + 1 by omega)).trans
          ((M.val_parted1 rd (o := 2 * ppAbove M.d + 4) (by omega)).trans partedVal_4)
      have htop : M.top = pwTop σ ppLeaf (ppMergeK M.d) (ppI M.w M.d) := by
        rw [hpw.top_eq, a_leaf]
        rfl
      exact (ppPart_in hκ hlow hd hb (pathWindow_lt _ _) hbit hwins a_rec hup
        (fun k hk ↦ (hσ.vals _ (by omega)).trans (M.val_sel rd hb hk))
        (fun k h1 hk ↦ (hσ.vals _ (by omega)).trans (M.val_partTail rd hb h1 hk)) htop
        (hpart hb)).mono fun _ ↦ MergeV.mem_loads_part hb
  · -- the owner's run
    have t0 : σ (.n (ppMergeY M.d M.w)) = M.orun := t 0
    exact blockIn_cons.mpr ⟨stmtIn_load_of horec t0 MergeV.mem_loads_orun, blockIn_nil⟩
  · -- the node's cells
    intro s hs
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hs
    have hk3 := List.mem_range.mp hk
    have hptr : σ (ppNodeV M.d M.w) = M.nodeP := by
      unfold ppNodeV MergeV.nodeP
      by_cases hb : ppB M.d = 0
      · rw [ite_eq_left hb, ite_eq_left hb, hpw.topV_eq, a_leaf]
      · have hY := ppMergeY_part (w := M.w) hb
        have hP := ppPartV_add (ppB M.d) (ppMergeX M.d M.w)
        rw [ite_eq_right hb, ite_eq_right hb, ppRunV, Nat.add_assoc, hσ.vals _ (by omega),
          M.val_partTail rd hb (Nat.le_trans (by decide : 1 ≤ 5) (Nat.le_add_right 5 _)) le_rfl,
          partTailVal_run]
    have hval : σ (.n (ppMergeY M.d M.w + 1 + k)) = (digestOdd M.node).getD k 0 := by
      rw [Nat.add_assoc, t]
      interval_cases k <;> rfl
    exact stmtIn_load_of hptr hval (MergeV.mem_loads_node hk3)
  · -- the sibling's cells, `lean_pcs_same_digest` and the record's rest
    have t4 : σ (.n (ppMergeY M.d M.w + 4)) = (digestSib M.node).getD 0 0 := t 4
    have t5 : σ (.n (ppMergeY M.d M.w + 5)) = (digestSib M.node).getD 2 0 := t 5
    have t6 : σ (.n (ppMergeY M.d M.w + 6)) = (digestSib M.node).getD 1 0 := t 6
    have t7 : σ (.n (ppMergeY M.d M.w + 7)) = gen ^ (M.d + 1) := t 7
    have hd24 : M.d < 24 := by rw [qw_eq] at hd; omega
    have t0 : σ (.n (ppMergeY M.d M.w)) = M.orun := t 0
    refine blockIn_cons.mpr ⟨stmtIn_load_of t0 t4 (MergeV.mem_loads_last (.head _)),
      blockIn_cons.mpr ⟨stmtIn_load_of t0 t5 (MergeV.mem_loads_last (.tail _ (.head _))),
      blockIn_cons.mpr ⟨stmtIn_load_of t0 t6
        (MergeV.mem_loads_last (.tail _ (.tail _ (.head _)))),
      blockIn_cons.mpr ⟨?_, blockIn_cons.mpr ⟨stmtIn_atom rfl ?_,
      blockIn_cons.mpr ⟨stmtIn_load_of a_rec t7
        (MergeV.mem_loads_last (.tail _ (.tail _ (.tail _ (.head _))))),
      blockIn_nil⟩⟩⟩⟩⟩⟩
    · show C fn_idx% «lean_pcs_same_digest»
        [σ (.n (ppMergeY M.d M.w + 1)), σ (.n (ppMergeY M.d M.w + 2)),
          σ (.n (ppMergeY M.d M.w + 3)), σ (.n (ppMergeY M.d M.w + 4)),
          σ (.n (ppMergeY M.d M.w + 5)), σ (.n (ppMergeY M.d M.w + 6))] []
      rw [t 1, t 2, t 3, t4, t5, t6]
      exact hsame
    · exact t7.trans (word_two_pow (by omega)).symm

/-- **`lean_pcs_path`'s statements before its return**, at a tie `3 + d` and the honest frame: their
loads read words of `MergeV.loads`, and the others hold. -/
theorem ppMerge_pre_in {κ : ℕ} (hκ : 6 ≤ κ) (hlow : LowDef κ rd) {σ : Val} {M : MergeV}
    (hσ : PpMergeAt rd σ M) (hd : M.d < qw * M.w) (hw4 : M.w ≤ 4) (hoj : M.o < M.j)
    (hj : M.j ≤ 2 ^ κ) (hrest : M.rest ≤ M.d)
    (hbit : pathWindow M.q (ppI M.w M.d) / 2 ^ ppB M.d % 2 = 1)
    (hwalk : ∀ v < ppI M.w M.d, C (shakeWindowNames.getD (pathWindow M.q v) 0)
      [if v = 0 then M.leaf else M.run (v - 1) * gen ^ leanPcsTop] [M.run v])
    (hpart : ppB M.d ≠ 0 →
      C (shakePartNames.getD (partArmOf (ppB M.d) (pathWindow M.q (ppI M.w M.d))) 0) [M.top]
        [M.prun])
    (hsame : C fn_idx% «lean_pcs_same_digest» (digestOdd M.node ++ digestEven M.node) []) :
    BlockIn C rd σ (ppMergeLoads M) (leanPcsPathA (3 + M.d) M.w ⧺
      [.atom (.const (.n (ppRet (3 + M.d) M.w)) (word 0 0))]) := by
  refine leanPcsPathPre_in (ppMerge_in hκ hlow hσ hd hw4 hoj hj hrest hbit hwalk hpart hsame) ?_
  rw [ppRet_merge, hσ.tail_eq 8]
  exact word_zero.symm

/-- **`lean_pcs_path`'s body holds at the honest frame of a tie `3 + d`, returning `0`**, on a memory
that holds the call's loads. -/
theorem ppMerge_holds {κ : ℕ} (hκ : 6 ≤ κ) (hlow : LowDef κ rd) {σ : Val} {M : MergeV}
    (hσ : PpMergeAt rd σ M) (hd : M.d < qw * M.w) (hw4 : M.w ≤ 4) (hoj : M.o < M.j)
    (hj : M.j ≤ 2 ^ κ) (hrest : M.rest ≤ M.d)
    (hbit : pathWindow M.q (ppI M.w M.d) / 2 ^ ppB M.d % 2 = 1)
    (hwalk : ∀ v < ppI M.w M.d, C (shakeWindowNames.getD (pathWindow M.q v) 0)
      [if v = 0 then M.leaf else M.run (v - 1) * gen ^ leanPcsTop] [M.run v])
    (hpart : ppB M.d ≠ 0 →
      C (shakePartNames.getD (partArmOf (ppB M.d) (pathWindow M.q (ppI M.w M.d))) 0) [M.top]
        [M.prun])
    (hsame : C fn_idx% «lean_pcs_same_digest» (digestOdd M.node ++ digestEven M.node) [])
    (hL : LoadsHeld rd (ppMergeLoads M)) :
    Stmt.HoldsList C rd σ (leanPcsPathT (3 + M.d) M.w) False (fun rs ↦ rs = [0]) := by
  refine leanPcsPathT_complete
    ((ppMerge_in hκ hlow hσ hd hw4 hoj hj hrest hbit hwalk hpart hsame).blockOkC hL) ?_
  rw [ppRet_merge, hσ.tail_eq 8]
  exact word_zero.symm

/-! ## The loads, held -/

/-- A sibling's cell, loaded through its run's pointer. -/
theorem sib_load {p : E} {n : ℕ} {d : Digest320}
    (h : ReadsAt rd (p * gen ^ n) (digestSib d)) {k : ℕ} (hk : k < 3) :
    LoadHolds rd p (n + k) ((digestSib d).getD k 0) := by
  have hl : k < (digestSib d).length := hk
  rw [List.getD_eq_getElem _ _ hl]
  exact (loadHolds_mul_gen_pow rd p n k _).mp (h k hl)

/-- **A memory holds the call's loads** where it holds: the windows of the path, of the path
before and of the owner behind their pointers, the positions parting at the tie's level; the split
tables; the windows pointers, the owner's rest and its run of the parting window in their
records; the walked windows' runs and the part's in the path's record, with its rest; the path's
node at the parting level behind its pointer, and the owner's sibling there in the owner's run. -/
theorem ppMergeLoads_held {M : MergeV} (hd : M.d < qw * M.w)
    (hq : M.q < 2 ^ (qw * M.w + M.cd)) (hqp : M.qp < 2 ^ (qw * M.w + M.cd))
    (hqo : M.qo < 2 ^ (qw * M.w + M.cd))
    (hpP : PartsAt (qw * M.w - 1 - M.d) M.qp M.q) (hpO : PartsAt (qw * M.w - 1 - M.d) M.qo M.q)
    (hT : SplitTabs rd M.tabs) (hwinsL : LoadHolds rd M.rc recWins M.wins)
    (hW : WinsHeld rd M.wins M.q M.w M.cd) (hpwinsL : LoadHolds rd M.prev recWins M.pwins)
    (hP : WinsHeld rd M.pwins M.qp M.w M.cd)
    (hrestO : LoadHolds rd (pathRecPtr M.links M.o) recRest (gen ^ M.rest))
    (howinsL : LoadHolds rd (pathRecPtr M.links M.o) recWins M.owins)
    (hO : WinsHeld rd M.owins M.qo M.w M.cd)
    (hruns : ∀ v < ppI M.w M.d, LoadHolds rd M.rc v (M.run v))
    (hprun : ppB M.d ≠ 0 → LoadHolds rd M.rc (ppI M.w M.d) M.prun)
    (horun : LoadHolds rd (pathRecPtr M.links M.o) (ppI M.w M.d) M.orun)
    (hnode : ∀ t < 3, LoadHolds rd M.nodeP (ppNodeOff M.d M.w + t)
      ((digestOdd M.node).getD t 0))
    (hsib : ReadsAt rd (M.orun * gen ^ (leanPcsBlk * ppB M.d + leanPcsSib)) (digestSib M.node))
    (hrestL : LoadHolds rd M.rc recRest (gen ^ (M.d + 1))) : LoadsHeld rd (ppMergeLoads M) := by
  obtain ⟨hlev, hiw, hbq, hia⟩ := tieLevel' hd
  have ha : 1 ≤ ppAbove M.d := Nat.le_add_left 1 _
  rw [← hlev] at hpP hpO
  have hwinW : ∀ v < M.w, LoadHolds rd M.wins v (gen ^ pathWindow M.q v) := fun v hv ↦ by
    rw [← qwVal_window M.cd hv M.q]
    exact hW v hv.le
  intro x hx
  obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
  · -- the windows pointers
    simp only [MergeV.headLoads, List.mem_cons, List.not_mem_nil, or_false] at hxl
    rcases hxl with rfl | rfl
    · exact hwinsL
    · exact hpwinsL
  · exact partedLoads_held hia ha hbq hq hqp hpP hT hW hP x hxl
  · -- the owner's record, and `lean_pcs_parted` against it
    refine loadsHeld_append.mpr ⟨fun y hy ↦ ?_,
      partedLoads_held hia ha hbq hq hqo hpO hT hW hO⟩ x hxl
    simp only [ownerLoads, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact hrestO
    · exact howinsL
  · exact loadsHeld_pwLoads (fun v hv ↦ hwinW v (by omega)) hruns x hxl
  · -- the part
    by_cases hb : ppB M.d = 0
    · rw [ite_eq_left hb] at hxl
      exact absurd hxl List.not_mem_nil
    · rw [ite_eq_right hb] at hxl
      simp only [partLoads, List.mem_cons, List.not_mem_nil, or_false] at hxl
      rcases hxl with rfl | rfl
      · exact hwinW _ hiw
      · exact hprun hb
  · -- the owner's run, the node's and the sibling's cells, the rest
    unfold MergeV.tailLoads at hxl
    rcases List.mem_append.mp hxl with h | h
    · rcases List.mem_append.mp h with h | h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        subst h
        exact horun
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
        exact hnode t (List.mem_range.mp ht)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · exact sib_load hsib (k := 0) (by decide)
      · exact sib_load hsib (k := 2) (by decide)
      · exact sib_load hsib (k := 1) (by decide)
      · exact hrestL

end

end LeanVM.Guest.B1.LeanPcs
