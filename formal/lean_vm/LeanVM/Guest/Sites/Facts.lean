module

public import LeanVM.Guest.Sites.Cells
public import LeanVM.Cost.Decoder.LanesCheck
public import LeanVM.Cost.Decoder.GuestTablesCheck

/-!
# The sites' cells are the frame-cell table's

The functional decoder reads a frame's word of function `j`'s value `v` at `locAt j v`, off the
packed table of every function's cells (`Cost/Decoder/Lanes.lean`). That is the certificate's
cell `cellOf j v` (`locAt_eq_cellOf`), which each site's literal holds at its reads
(`Sites/Cells.lean`): the sites' cells read what the table does. `xmssStart_cell`: a site's fact
in its reader's terms (`lxChainCell`'s start, at any arm).
-/

namespace LeanVM.Guest.Sites

open LeanVM.Guest.Exec LeanVM.Guest.Fast LeanVM.Cost.Decoder

@[expose] public section

/-- **The packed table's cell is the certificate's.** -/
theorem locAt_eq_cellOf {j : ℕ} (hj : j < nFns) (i : ℕ) : locAt j i = cellOf j i := by
  rw [locAt_eq (by rw [guestLocsList_length]; exact hj), guestLocsList_eq j hj]
  rfl

/-- Chain `i`'s start in layer `layer` at arm `k`, in `main_loop2`'s frame, is the site's cell
`(58 layer + i) · 256 + k`. -/
theorem xmssStart_cell {layer i k : ℕ} (hl : layer < 2) (hi : i < 58) (hk : k < 256) :
    cellOf (fn_idx% main_loop2)
        (lxGroupBase (lxDigitBase layer + 70) (i / 4) + offAt (lxTabOf (i / 4)) (i % 4) k) =
      xmssStartsCells.getD ((layer * 58 + i) * 256 + k) 0 := by
  have h := xmssStarts_ok.line (d := (layer * 58 + i) * 256 + k) (by omega)
  have h1 : Nat.div ((layer * 58 + i) * 256 + k) 256 = layer * 58 + i :=
    (Nat.div_eq_of_lt_le (by omega) (by omega) : ((layer * 58 + i) * 256 + k) / 256 = _)
  have h2 : Nat.mod ((layer * 58 + i) * 256 + k) 256 = k :=
    (by omega : ((layer * 58 + i) * 256 + k) % 256 = k)
  simp only [natSeq_eq, h1, h2] at h
  rwa [lxStart_eq, show (layer * 58 + i) / 58 = layer by omega,
    show (layer * 58 + i) % 58 = i by omega] at h

end

end LeanVM.Guest.Sites
