module

public import LeanVM.Guest.Sites.Cells
public import LeanVM.Guest.DecoderTables.LanesCheck
public import LeanVM.Guest.DecoderTables.GuestTablesCheck
public import LeanVM.Guest.SoundFacts

/-!
# The sites' cells are the frame-cell table's

The functional decoder reads a frame's word of function `j`'s value `v` at `locAt j v`, off the
packed table of every function's cells (`Guest/DecoderTables/Lanes.lean`). That is the certificate's
cell `cellOf j v` (`locAt_eq_cellOf`), which each site's literal holds at its reads
(`Sites/Cells.lean`), given that the certificates' windows are consecutive (`conts`, the static
checks'): the sites' cells read what the table does. `xmssStart_cell`, `xmssSib_cell`: sites'
facts in their readers' terms.
-/

namespace LeanVM.Guest.Sites

open LeanVM.Guest.Exec LeanVM.Guest.Check LeanVM.Guest.Fast LeanVM.Guest.DecoderTables

@[expose] public section

/-- **The packed table's cell is the certificate's.** -/
theorem locAt_eq_cellOf {j : ℕ} (hj : j < nFns) (i : ℕ) : locAt j i = cellOf j i := by
  rw [locAt_eq (by rw [guestLocsList_length]; exact hj), guestLocsList_eq j hj]
  rfl

/-- **Every certificate's windows are consecutive**: a function's by its static checks; there are
none in `__jump_tables`' certificate and past the functions. -/
theorem conts : Conts := by
  intro j
  rcases Nat.lt_or_ge j nFns with h | h
  · rcases Nat.eq_zero_or_pos j with rfl | h1
    · exact ⟨rfl, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
    · exact (End.staticOk_of h1 h).cont
  · have hd : listElementOrDefault Data.certs j default = default :=
      nth_of_le (End.certs_length ▸ h)
    unfold certOf
    rw [hd]
    exact ⟨rfl, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩

/-- Chain `i`'s start in layer `layer` at arm `k`, in `main_loop2`'s frame (`lxChainCell`), is at
its group's class cell for the arm's class. -/
theorem xmssStart_cell {layer i k : ℕ} (hl : layer < 2) (hi : i < 58) (hk : k < 256) :
    cellOf (fn_idx% main_loop2)
        (lxGroupBase (lxDigitBase layer + 70) (i / 4) + offAt (lxTabOf (i / 4)) (i % 4) k) =
      cell xmssStartsCls (8 * (15 * layer + i / 4) +
        cell xmssStartsIds (256 * (4 * lxTabIdx (i / 4) + i % 4) + k)) := by
  have h := Site.Ok.rows (xmssStarts_ok conts : xmssStartsSplit.site.Ok _)
    (q := 58 * layer + i) (show _ < 2 * 58 by omega) hk
  rw [show (xmssStartsSplit.row (58 * layer + i)).fn = fn_idx% main_loop2 from rfl,
    xmssStartRow_val layer i k hi] at h
  rw [h]
  show cell xmssStartsCls (8 * (15 * ((58 * layer + i) / 58) + (58 * layer + i) % 58 / 4) +
    cell xmssStartsIds (256 * (4 * lxTabIdx ((58 * layer + i) % 58 / 4) + (58 * layer + i) % 58 % 4)
      + k)) = _
  rw [show (58 * layer + i) / 58 = layer by omega, show (58 * layer + i) % 58 = i by omega]

/-- Window `w`'s level `r` sibling, at any arm `k` (`lxSibAt`), is at the site's cell `8 w + r`. -/
theorem xmssSib_cell {w r k : ℕ} (hw : w < 4) (hr : r < 8) (hk : k < 256) :
    cellOf (fn_idx% main_loop2) (lxSibAt w k r) = cell xmssSibsCells (8 * w + r) := by
  have h := Site.Ok.arms (xmssSibs_ok conts) (q := 8 * w + r) (by omega) hk
  rw [xmssSibRow_val w r k hr hk, show (xmssSibRow (8 * w + r)).fn = fn_idx% main_loop2 by
    rw [xmssSibRow, natSeq_eq]] at h
  exact h

end

end LeanVM.Guest.Sites
