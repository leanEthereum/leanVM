module

public import LeanVM.Guest.Sites.Cells

/-!
# The sites' facts, in their readers' terms

The functional decoder reads a frame's word of function `j`'s value `v` at its place code
`cellOf j v`, which each site's literal holds at its reads (`Sites/Cells.lean`). `xmssStart_cell`,
`xmssSib_cell`: two sites' facts in their readers' terms.
-/

namespace LeanVM.Guest.Sites

open LeanVM.Guest.Fast
open LeanVM.Compiler.Complete (natSeq_eq)

@[expose] public section

/-- Chain `i`'s start in layer `layer` at arm `k`, in `main_loop2`'s frame (`lxChainCell`), is at
its group's class cell for the arm's class. -/
theorem xmssStart_cell {layer i k : ℕ} (hl : layer < 2) (hi : i < 58) (hk : k < 256) :
    cellOf (fn_idx% main_loop2)
        (lxGroupBase (lxDigitBase layer + 70) (i / 4) + offAt (lxTabOf (i / 4)) (i % 4) k) =
      cell xmssStartsCls (8 * (15 * layer + i / 4) +
        cell xmssStartsIds (256 * (4 * lxTabIdx (i / 4) + i % 4) + k)) := by
  have h := Site.Ok.rows (xmssStarts_ok : xmssStartsSplit.site.Ok _)
    (q := 58 * layer + i) (show _ < 2 * 58 by omega) hk
  rw [show (xmssStartsSplit.row (58 * layer + i)).fn = fn_idx% main_loop2 from rfl,
    xmssStartRow_val layer i k hi] at h
  rw [h]
  show cell xmssStartsCls (8 * (15 * ((58 * layer + i) / 58) + (58 * layer + i) % 58 / 4) +
    cell xmssStartsIds (256 * (4 * lxTabIdx ((58 * layer + i) % 58 / 4) + (58 * layer + i) % 58 % 4)
      + k)) = _
  rw [show (58 * layer + i) / 58 = layer by omega, show (58 * layer + i) % 58 = i by omega]

/-- Window `w`'s level `r` sibling, at any arm `k` (`lxSibAt`), is at the site's code `8 w + r`. -/
theorem xmssSib_cell {w r k : ℕ} (hw : w < 4) (hr : r < 8) (hk : k < 256) :
    cellOf (fn_idx% main_loop2) (lxSibAt w k r) = cell xmssSibsCells (8 * w + r) := by
  have h := Site.Ok.arms xmssSibs_ok (q := 8 * w + r) (by omega) hk
  rw [xmssSibRow_val w r k hr hk, show (xmssSibRow (8 * w + r)).fn = fn_idx% main_loop2 by
    rw [xmssSibRow, natSeq_eq]] at h
  exact h

end

end LeanVM.Guest.Sites
