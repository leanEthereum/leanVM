/-
  Guest.Functions.VerifySub.NodeShapes

  Where `verify_sub`, `certify_placement` and `verify_tables` pop: their bodies' witness hints and noisy calls by
  position, every block between them free of witness hints, its callees in the bit set of functions passing `noWitJ`
  (kernel evaluation).
-/

module

public import Guest.Functions.Common.NoWitMute
public import Guest.Functions.Common.Basic
public import Guest.BytecodeLevel.KernelList
import Guest.ValRef
import Guest.Data.ValNames.certify_placement
import Guest.Data.ValNames.verify_sub
import Guest.Data.ValNames.verify_tables
public import Guest.Data.NameStrings
public import Guest.Functions.Place.ArmMuteDef
import Guest.Memory.CalleeIdx
import Guest.GuestConst
import Guest.Data.Consts
public import Guest.Functions.Tables.InterfaceP

/-!
# The bodies' shapes

`segOk j G l a n`: the block of `n` statements from position `a` of `l`, a body of function `j`, cannot return and
passes `Arm.noWitBlockG j G`, `G` the bit set `Arm.nwBits` of the body's callees (but `verify_sub`'s three whose pops
are read), each subtree's function checked once. `stmtAt l a s`: statement `a` of `l` is `s`.

* `verify_sub` (`vsShape_ok`): the stream's hint at `8`, the table logs' at `55`, `certify_placement` at `255`, `verify_tables` at `440`, the `open_stacked` dispatch at `1698`;
* `certify_placement` (`cpShape_ok`): the group order's hint at `135`;
* `verify_tables` (`vtShape_ok`): the block group order's hint at `12`, `zc_tau_max`'s at `2312`.
-/

/-!
# Blocks with no witness hint, by a bit set

`noWitBlock j l` checks each callee `g` of the block `l` by `noWitJ` over `g`'s subtree, again at every call
site and at every depth a shared function is reached. `nwBits L` is the pass of `nwLocR` over the post-order of
the roots `L` (`Arm.postOrder`, `Arm.goodStep`): every function under `L` is checked once, and each collected
one passes `noWitJ` (`nwBits_sound`, by `Arm.goodFold`). `noWitBlockG j G l` reads the callees in the bit set
`G`; `noWitBlockG_mute`: with `G = nwBits L`, the block is mute in `noWitS`, as `noWitBlock_mute` gives.
-/

namespace LeanVM.Guest.Functions.Arm

open LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

/-- The functions under the roots `L` with no witness hint in their subtrees, a bit set. -/
noncomputable def nwBits (L : List ℕ) : ℕ := (postOrder L).foldl (goodStep nwLocR) 0

theorem nwBits_sound {L : List ℕ} {k : ℕ} (h : (nwBits L).testBit k = true) : ∃ d, noWitJ d k = true :=
  ⟨_, goodFold (J := noWitJ) (fun _ ↦ rfl) (fun d j ↦ by rw [noWitJ_succ, nwLocR_eq]) _ (d := 0)
    (by simp) k h⟩

/-- `noWitBlock j l`, the callees read in the bit set `G`. -/
noncomputable def noWitBlockG (j G : ℕ) (l : List Stmt) : Bool :=
  noWitLR l && calleeOkLR (fun g ↦ match calleeIdx j g with | some k => G.testBit k | none => false) l

/-- **A block passing `noWitBlockG` on `nwBits L` is mute.** -/
theorem noWitBlockG_mute {j : ℕ} {L : List ℕ} {l : List Stmt} (h : noWitBlockG j (nwBits L) l = true) :
    Stmt.muteList noWitS l = true := by
  simp only [noWitBlockG, noWitLR_eq, calleeOkLR_eq, Bool.and_eq_true, List.all_eq_true] at h
  refine Stmt.muteList_of_noWit l h.1 fun g hg ↦ ?_
  have hk := h.2 g hg
  split at hk
  · rename_i k hk'
    obtain ⟨d, hd⟩ := nwBits_sound hk
    exact noWitS_iff.mpr ⟨d, k, calleeIdx_spec hk', hd⟩
  · cases hk

end
end LeanVM.Guest.Functions.Arm

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Functions

@[expose] public section

/-- The block of `n` statements from `a` of function `j`'s body `l` cannot return and has no witness hint in its subtree,
its callees in the bit set `G`. -/
noncomputable def segOk (j G : ℕ) (l : List Stmt) (a n : ℕ) : Bool :=
  noRetLR ((BytecodeLevel.dropR l a).take n) && Arm.noWitBlockG j G ((BytecodeLevel.dropR l a).take n)

/-- Statement `a` of `l` is `s`. -/
noncomputable def stmtAt (l : List Stmt) (a : ℕ) (s : Stmt) : Bool := stmtsEqb ((BytecodeLevel.dropR l a).take 1) [s]

theorem stmtAt_sound {l : List Stmt} {a : ℕ} {s : Stmt} (h : stmtAt l a s = true) : l[a]? = some s := by
  have e := congrArg (·[0]?) (stmtsEqb_sound h)
  simpa [BytecodeLevel.dropR_eq, List.getElem?_take, List.getElem?_drop] using e

/-- The `open_stacked` arms. -/
def vsOpen : List FnId :=
  [fn_idx% «open_stacked__L0», fn_idx% «open_stacked__L1», fn_idx% «open_stacked__L2», fn_idx% «open_stacked__L3», fn_idx% «open_stacked__L4»,
    fn_idx% «open_stacked__L5», fn_idx% «open_stacked__L6», fn_idx% «open_stacked__L7», fn_idx% «open_stacked__L8», fn_idx% «open_stacked__L9»,
    fn_idx% «open_stacked__L10»]

/-- `verify_sub`'s stream hint. -/
def vsStreamA : Atom := .hint (.witness "stream" (.heap (.n (val% «verify_sub» "stream")) 0 8192))

/-- `verify_sub`'s table logs hint. -/
def vsLogsA : Atom := .hint (.witness "table_logs" (.heap (.n (val% «verify_sub» "dims_g")) 1 Tables.nTables))

/-- `verify_sub`'s call of `certify_placement`. -/
def vsCpS : Stmt := .call fn_idx% «certify_placement» [.n (val% «verify_sub» "kappa_base"), .n (val% «verify_sub» "g_squares")] [.n (val% «verify_sub» "g_total"), .n (val% «verify_sub» "col_offsets")]

/-- `verify_sub`'s call of `verify_tables`. -/
def vsVtS : Stmt :=
  .call fn_idx% «verify_tables» ([605, 606, 0, 1, 266, 265, 71, 26, 4, 388, 589, 6, 608, 609, 607, 646, 644, 25].map .n)
    ((List.range 6).map fun k => .n (647 + k))

/-- `verify_sub`'s dispatch to `open_stacked`. -/
def vsOsS : Stmt :=
  .dispatch (.n (val% «verify_sub» "size_sel")) vsOpen ([66, 2043, 2042, 280, 283, 286, 2045, 2047, 4].map .n)
    ((List.range 5).map fun k => .n ((val% «verify_sub» "sumcheck_target") + k))

/-- The callees whose pops `verify_sub`'s proof reads: `certify_placement`, `verify_tables`, the arms. -/
def vsKids : List ℕ := [idx% «certify_placement», idx% «verify_tables»] ++ Arm.armIdxs

/-- `verify_sub`'s shape. -/
noncomputable def vsShapeOk : Bool :=
  let l := (fn% «verify_sub»).body
  let j := idx% «verify_sub»
  let G := Arm.nwBits ((Data.calleesJ j).filter fun k => !vsKids.contains k)
  segOk j G l 0 8 && stmtAt l 8 (.atom vsStreamA) && segOk j G l 9 46 && stmtAt l 55 (.atom vsLogsA) &&
    segOk j G l 56 199 && stmtAt l 255 vsCpS && segOk j G l 256 184 && stmtAt l 440 vsVtS && segOk j G l 441 1257 &&
    stmtAt l 1698 vsOsS && Arm.noWitBlockG j G (l.drop 1699)

theorem vsShape_ok : vsShapeOk = true := by decide +kernel

/-- `certify_placement`'s group order hint. -/
def cpOrdA : Atom := .hint (.witness "col_group_order" (.heap (.n (val% «certify_placement» "group_order")) 0 (guest_const% N_COL_GROUPS)))

/-- `certify_placement`'s shape. -/
noncomputable def cpShapeOk : Bool :=
  let l := (fn% «certify_placement»).body
  let j := idx% «certify_placement»
  let G := Arm.nwBits (Data.calleesJ j)
  segOk j G l 0 135 && stmtAt l 135 (.atom cpOrdA) && Arm.noWitBlockG j G (l.drop 136)

theorem cpShape_ok : cpShapeOk = true := by decide +kernel

/-- `verify_tables`' block group order hint. -/
def vtOrdA : Atom := .hint (.witness "block_group_order" (.heap (.n (val% «verify_tables» "group_order")) 0 nBlockGroups))

/-- `verify_tables`' round count hint. -/
def vtZcA : Atom := .hint (.witness "zc_tau_max" (.stack [.n (val% «verify_tables» "g_zc_n")]))

/-- `verify_tables`' shape. -/
noncomputable def vtShapeOk : Bool :=
  let l := (fn% «verify_tables»).body
  let j := idx% «verify_tables»
  let G := Arm.nwBits (Data.calleesJ j)
  segOk j G l 0 12 && stmtAt l 12 (.atom vtOrdA) && segOk j G l 13 2299 && stmtAt l 2312 (.atom vtZcA) &&
    Arm.noWitBlockG j G (l.drop 2313)

theorem vtShape_ok : vtShapeOk = true := by decide +kernel

end
end LeanVM.Guest.Functions.VerifySub
