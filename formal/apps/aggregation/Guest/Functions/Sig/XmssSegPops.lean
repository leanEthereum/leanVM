/-
  Guest.Functions.Sig.XmssSegPops

  The items `verify_lean_xmss`'s statements pop, read through the link's map: the checks the
  kernel decides on `main_loop2`'s statements.
-/

module

public import Guest.Functions.Sig.XmssLinks
public import Guest.Functions.Sig.TopPops
import Guest.ValRef
import Guest.Data.ValNames.main_loop2
public import Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import Guest.Data.Consts

/-!
# `verify_lean_xmss`'s pops, decided

`xSeg`'s top level is atoms and `match`es of atom arms, no call (`x_topOk`, `x_calls`); its items
are the hints' runs and, at each `match`, its arm's (`x_shape`): the claim's cells, the index, the
windows, the grid and its edges, the randomizer, the digit groups, then the groups' dispatches, the
siblings, the Q cells and the windows' dispatches. Through the map `xMap`, the runs' cells are the
names' (`x_preOk`, `x_postOk`), arm `v` of group `g` pops the starts of its chains whose digit is
below `3` (`x_groupOk`), a window's arms pop nothing (`x_winOk`), and the dispatches' scrutinees
and the window table's two reads are their names' terms (`x_selOk`, `x_tabOk`).
-/

namespace LeanVM.Guest.Functions.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core Common.Parameters
open Common.Parameters
open LeanVM.Guest.Ref

@[expose] public section

/-- The first values of the hints' runs in `main_loop2`. -/
abbrev xvC : ℕ := val% «main_loop2» "c[0]"
abbrev xvHis : ℕ := val% «main_loop2» "his[0]"
abbrev xvWin : ℕ := val% «main_loop2» "windows[0]"
abbrev xvSt : ℕ := val% «main_loop2» "stream[1]"
abbrev xvEdge : ℕ := val% «main_loop2» "edges[0]"
abbrev xvRand : ℕ := val% «main_loop2» "rand[0]"
abbrev xvGrp : ℕ := val% «main_loop2» "groups[0]"
abbrev xvSib : ℕ := val% «main_loop2» "sib[0]"
abbrev xvQ : ℕ := val% «main_loop2» "q[0]"

/-- The window table's two reads, `tabs · rand[1]` and `tabs · rand[2]`. -/
def xTabPtrs : List ℕ :=
  [val% «main_loop2» "s3.i4:verify_lean_xmss.s40.i0:byte_value.s1#0",
    val% «main_loop2» "s3.i4:verify_lean_xmss.s40.i2:byte_value.s1#0"]

/-- A run of `n` frame cells from `base`. -/
def xRun (base n : ℕ) : Dest := .stack ((List.range n).map fun i => .n (base + i))

/-- The hints before the groups' dispatches. -/
def xPreItems : List (String × Dest) :=
  [("lx_claim", xRun xvC (guest_const% LX_CLAIM_HINT)), ("lx_index", xRun xvHis 4), ("lx_windows", xRun xvWin 4),
    ("lx_stream", xRun xvSt 80), ("lx_stream_edges", xRun xvEdge 2), ("lx_rand", xRun xvRand 3),
    ("lx_digits", xRun xvGrp 18)]

/-- The hints between the groups' and the windows' dispatches. -/
def xPostItems : List (String × Dest) := [("lx_sibs", xRun xvSib 64), ("lx_q", xRun xvQ 24)]

/-- **`xSeg`'s items' shape.** -/
def xShape : List ((String × Dest) ⊕ V) :=
  xPreItems.map .inl ++ (List.range 18).map (fun g => .inr (.n (xvGrp + g))) ++ xPostItems.map .inl ++
    (List.range 4).map fun w => .inr (.n (xvWin + w))

/-- The names the runs before the dispatches hold. -/
def xPreExp : List (String × List (Tm XName)) :=
  [("lx_claim", (List.range (guest_const% LX_CLAIM_HINT)).map fun i => .v (.c i)), ("lx_index", (List.range 4).map fun w => .v (.his w)),
    ("lx_windows", (List.range 4).map fun w => .v (.win w)),
    ("lx_stream", (List.range 80).map fun k => .v (.st (k + 1))),
    ("lx_stream_edges", (List.range 2).map fun j => .v (.edge j)),
    ("lx_rand", (List.range 3).map fun j => .v (.rand j)), ("lx_digits", (List.range 18).map fun g => .v (.grp g))]

/-- The names the runs between the dispatches hold. -/
def xPostExp : List (String × List (Tm XName)) :=
  [("lx_sibs", (List.range 64).map fun k => .v (.sib k)), ("lx_q", (List.range 24).map fun k => .v (.q k))]

/-- Arm `v` of group `g`'s pops: the starts of its chains whose digit is below `3`. -/
def chainNames (g v : ℕ) : List (String × List (Tm XName)) :=
  (List.range 4).filterMap fun r =>
    if byteDigit v r < 3 then some ("wots_chain", [.v (.cv (4 * g + r) v 0), .v (.cv (4 * g + r) v 1)]) else none

/-- Group `g`'s arms read through the map. -/
noncomputable def xGroupOk (g : ℕ) : Bool :=
  (List.range 256).all fun v =>
    armOk xMap (val% «main_loop2» "c[0]") (val% «main_loop2» "s5#0")
      ((armsAt (topItemsS xSeg) (.n (xvGrp + g))).getD v []) (chainNames g v)

theorem x_topOk : topOkV xSeg = true := by decide +kernel

theorem x_calls : topCalls xSeg = 0 := by decide +kernel

theorem x_matches : topMatchesC xSeg =
    (List.range 18).map (fun g => (.n (xvGrp + g), 256)) ++ (List.range 4).map (fun w => (.n (xvWin + w), 256)) := by
  decide +kernel

theorem x_shape : (topItemsS xSeg).map shapeOf = xShape := by decide +kernel

theorem x_nodup : (xShape.filterMap Sum.getRight?).Nodup := by decide +kernel

theorem x_preOk : itemsOk xMap (val% «main_loop2» "c[0]") (val% «main_loop2» "s5#0") xPreItems xPreExp = true := by
  decide +kernel

theorem x_postOk : itemsOk xMap (val% «main_loop2» "c[0]") (val% «main_loop2» "s5#0") xPostItems xPostExp = true := by
  decide +kernel

theorem x_selOk : ((List.range 18).all fun g => valOk xMap (val% «main_loop2» "c[0]") (val% «main_loop2» "s5#0")
      (.n (xvGrp + g)) (.v (.grp g))) &&
    (List.range 4).all (fun w => valOk xMap (val% «main_loop2» "c[0]") (val% «main_loop2» "s5#0")
      (.n (xvWin + w)) (.v (.win w))) = true := by
  decide +kernel

theorem x_tabOk0 : valOk xMap (val% «main_loop2» "c[0]") (val% «main_loop2» "s5#0")
    (.n (val% «main_loop2» "s3.i4:verify_lean_xmss.s40.i0:byte_value.s1#0")) (.mul (.v .bb) (.v (.rand 1))) = true := by
  decide +kernel

theorem x_tabOk1 : valOk xMap (val% «main_loop2» "c[0]") (val% «main_loop2» "s5#0")
    (.n (val% «main_loop2» "s3.i4:verify_lean_xmss.s40.i2:byte_value.s1#0")) (.mul (.v .bb) (.v (.rand 2))) = true := by
  decide +kernel

theorem x_winOk : (List.range 4).all (fun w => (armsAt (topItemsS xSeg) (.n (xvWin + w))).all
    fun a => armItems a == some []) = true := by
  decide +kernel

theorem x_groupOk0 : xGroupOk 0 = true := by decide +kernel
theorem x_groupOk1 : xGroupOk 1 = true := by decide +kernel
theorem x_groupOk2 : xGroupOk 2 = true := by decide +kernel
theorem x_groupOk3 : xGroupOk 3 = true := by decide +kernel
theorem x_groupOk4 : xGroupOk 4 = true := by decide +kernel
theorem x_groupOk5 : xGroupOk 5 = true := by decide +kernel
theorem x_groupOk6 : xGroupOk 6 = true := by decide +kernel
theorem x_groupOk7 : xGroupOk 7 = true := by decide +kernel
theorem x_groupOk8 : xGroupOk 8 = true := by decide +kernel
theorem x_groupOk9 : xGroupOk 9 = true := by decide +kernel
theorem x_groupOk10 : xGroupOk 10 = true := by decide +kernel
theorem x_groupOk11 : xGroupOk 11 = true := by decide +kernel
theorem x_groupOk12 : xGroupOk 12 = true := by decide +kernel
theorem x_groupOk13 : xGroupOk 13 = true := by decide +kernel
theorem x_groupOk14 : xGroupOk 14 = true := by decide +kernel
theorem x_groupOk15 : xGroupOk 15 = true := by decide +kernel
theorem x_groupOk16 : xGroupOk 16 = true := by decide +kernel
theorem x_groupOk17 : xGroupOk 17 = true := by decide +kernel

theorem x_groupOk {g : ℕ} (hg : g < 18) : xGroupOk g = true := by
  match g, hg with
  | 0, _ => exact x_groupOk0 | 1, _ => exact x_groupOk1 | 2, _ => exact x_groupOk2
  | 3, _ => exact x_groupOk3 | 4, _ => exact x_groupOk4 | 5, _ => exact x_groupOk5
  | 6, _ => exact x_groupOk6 | 7, _ => exact x_groupOk7 | 8, _ => exact x_groupOk8
  | 9, _ => exact x_groupOk9 | 10, _ => exact x_groupOk10 | 11, _ => exact x_groupOk11
  | 12, _ => exact x_groupOk12 | 13, _ => exact x_groupOk13 | 14, _ => exact x_groupOk14
  | 15, _ => exact x_groupOk15 | 16, _ => exact x_groupOk16 | 17, _ => exact x_groupOk17
  | n + 18, h => exact absurd h (by omega)

end
end LeanVM.Guest.Functions.Sig
