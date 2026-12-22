/-
  LeanVM.Guest.B1.Sig.XmssSegPops

  The items `verify_lean_xmss`'s statements pop, read through the link's map: the checks the
  kernel decides on `main_loop3`'s statements.
-/

module

public import LeanVM.Guest.B1.Sig.XmssLinks
public import LeanVM.Guest.B1.Sig.TopPops
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop3
public import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts

/-!
# `verify_lean_xmss`'s pops, decided

`xSeg`'s top level is atoms and `match`es of atom arms, no call (`x_topOk`, `x_calls`); its items
are the hints' runs and, at each `match`, its arm's (`x_shape`): the claim's cells, the randomizer,
the stream's edge, the index, the windows, the digit groups, the chains' starts, the grid, then the
groups' dispatches, the siblings, the Q cells and the windows' dispatches. Through the map `xMap`,
the runs' cells are the names' (`x_preOk`, `x_postOk`), a group's and a window's arms pop nothing
(`x_groupOk`, `x_winOk`), and the dispatches' scrutinees are their names' terms (`x_selOk`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

@[expose] public section

/-- The first values of the hints' runs in `main_loop3`. -/
abbrev xvC : ℕ := val% «main_loop3» "h[0]"
abbrev xvRnd : ℕ := val% «main_loop3» "rnd[0]"
abbrev xvEdge : ℕ := val% «main_loop3» "edge[0]"
abbrev xvHis : ℕ := val% «main_loop3» "his[0]"
abbrev xvWin : ℕ := val% «main_loop3» "windows[0]"
abbrev xvGrp : ℕ := val% «main_loop3» "groups[0]"
abbrev xvStart : ℕ := val% «main_loop3» "starts[0]"
abbrev xvGrid : ℕ := val% «main_loop3» "grid[0]"
abbrev xvSib : ℕ := val% «main_loop3» "sib[0]"
abbrev xvQ : ℕ := val% «main_loop3» "q[0]"

/-- A run of `n` frame cells from `base`. -/
def xRun (base n : ℕ) : Dest := .stack ((List.range n).map fun i => .n (base + i))

/-- The hints before the groups' dispatches, in the guest's order. -/
def xPreItems : List (String × Dest) :=
  [("lx_claim", xRun xvC (guest_const% CLAIM_HINT)), ("lx_rand", xRun xvRnd 2),
    ("lx_stream_edge", xRun xvEdge 2), ("lx_index", xRun xvHis 4), ("lx_windows", xRun xvWin 4),
    ("lx_digits", xRun xvGrp 20), ("wots_chain", xRun xvStart 160), ("lx_stream", xRun (xvGrid + 1) 97)]

/-- The hints between the groups' and the windows' dispatches. -/
def xPostItems : List (String × Dest) := [("lx_sibs", xRun xvSib 64), ("lx_q", xRun xvQ 48)]

/-- **`xSeg`'s items' shape.** -/
def xShape : List ((String × Dest) ⊕ V) :=
  xPreItems.map .inl ++ (List.range 20).map (fun g => .inr (.n (xvGrp + g))) ++ xPostItems.map .inl ++
    (List.range 4).map fun w => .inr (.n (xvWin + w))

/-- The names the runs before the dispatches hold. -/
def xPreExp : List (String × List (Tm XName)) :=
  [("lx_claim", (List.range (guest_const% CLAIM_HINT)).map fun i => .v (.h i)),
    ("lx_rand", (List.range 2).map fun j => .v (.rnd j)),
    ("lx_stream_edge", (List.range 2).map fun j => .v (.edge j)),
    ("lx_index", (List.range 4).map fun w => .v (.his w)),
    ("lx_windows", (List.range 4).map fun w => .v (.win w)),
    ("lx_digits", (List.range 20).map fun g => .v (.grp g)),
    ("wots_chain", (List.range 160).map fun k => .v (.start k)),
    ("lx_stream", (List.range 97).map fun k => .v (.st (k + 1)))]

/-- The names the runs between the dispatches hold. -/
def xPostExp : List (String × List (Tm XName)) :=
  [("lx_sibs", (List.range 64).map fun k => .v (.sib k)), ("lx_q", (List.range 48).map fun k => .v (.q k))]

/-- Group `g`'s arms pop nothing. -/
noncomputable def xGroupOk (g : ℕ) : Bool :=
  (armsAt (topItemsS xSeg) (.n (xvGrp + g))).all fun a => armItems a == some []

theorem x_topOk : topOkV xSeg = true := by decide +kernel

theorem x_calls : topCalls xSeg = 0 := by decide +kernel

theorem x_matches : topMatchesC xSeg =
    (List.range 20).map (fun g => (.n (xvGrp + g), 256)) ++ (List.range 4).map (fun w => (.n (xvWin + w), 256)) := by
  decide +kernel

theorem x_shape : (topItemsS xSeg).map shapeOf = xShape := by decide +kernel

theorem x_nodup : (xShape.filterMap Sum.getRight?).Nodup := by decide +kernel

theorem x_preOk : itemsOk xMap (val% «main_loop3» "h[0]") (val% «main_loop3» "s5#0") xPreItems xPreExp = true := by
  decide +kernel

theorem x_postOk : itemsOk xMap (val% «main_loop3» "h[0]") (val% «main_loop3» "s5#0") xPostItems xPostExp = true := by
  decide +kernel

theorem x_selOk : ((List.range 20).all fun g => valOk xMap (val% «main_loop3» "h[0]") (val% «main_loop3» "s5#0")
      (.n (xvGrp + g)) (.v (.grp g))) &&
    (List.range 4).all (fun w => valOk xMap (val% «main_loop3» "h[0]") (val% «main_loop3» "s5#0")
      (.n (xvWin + w)) (.v (.win w))) = true := by
  decide +kernel

theorem x_winOk : (List.range 4).all (fun w => (armsAt (topItemsS xSeg) (.n (xvWin + w))).all
    fun a => armItems a == some []) = true := by
  decide +kernel

theorem x_groupOk : (List.range 20).all xGroupOk = true := by decide +kernel

end
end LeanVM.Guest.B1.Sig
