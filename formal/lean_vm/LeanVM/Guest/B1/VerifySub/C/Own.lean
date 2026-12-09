/-
  LeanVM.Guest.B1.VerifySub.C.Own

  `verify_sub`'s own buffers: its sixteen allocations, their sizes, and the words of those the
  honest run fixes by itself.
-/

module

public import LeanVM.Guest.B1.VerifySub.C.Flat
public import LeanVM.Guest.Hints
public import LeanVM.Guest.AcceptableChild
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_sub»

/-!
# The own buffers

`vs_allocs` (by the kernel): `verify_sub`'s eighteen allocations, in order, are `claim_pool` (`N_CLAIMS` words), `stream`
(`STREAM_CAP`), `table_rows` (`N_TABLES`), `dims_g` (`N_TABLES + 1`), `kappa_base` (`N_TABLES + 2`), `zeta`, `ood_z`,
`ood_value`, `fp_w`, `chi`, `idx_tab`, `bc_point`, `z_vals`, `slices`, `rho`, `shift_weights`, the ring map's
challenges and `c_table`, all of static sizes (`vsSizes`).

Words fixed by the run alone (`vsStreamW`, `vsDimsW`, `vsKbW`): the stream padded to `childStreamCap`
(`Hints.childHints`' `"stream"`), the row counts, `dims_g` (`g^logMem`, then the tables' heights as `count`,
`Hints.childHints`' `"table_logs"`), `kappa_base`.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.Verifier

@[expose] public section

/-- The allocations' values, in order. -/
def vsAllocVars : List ℕ :=
  [val% «verify_sub» "claim_pool", val% «verify_sub» "stream", val% «verify_sub» "table_rows", val% «verify_sub» "dims_g", val% «verify_sub» "kappa_base", val% «verify_sub» "zeta", val% «verify_sub» "ood_z", val% «verify_sub» "ood_value", val% «verify_sub» "fp_w", val% «verify_sub» "chi", val% «verify_sub» "idx_tab", val% «verify_sub» "bc_point", val% «verify_sub» "z_vals", val% «verify_sub» "slices", val% «verify_sub» "rho", val% «verify_sub» "shift_weights", val% «verify_sub» "map_challenges", val% «verify_sub» "c_table"]

/-- The own buffers' sizes. -/
def vsSizes : List ℕ :=
  [225, 8192, 6, 7, 8, 34, 30, 1, 16, 34, 34, 4, 39, 64, 35, 74, 16, 64]

/-- **The allocations, by the kernel**: their values and sizes. -/
theorem vs_allocs : vsCPre.filterMap LeanVM.Guest.Memory.Stmt.allocSz =
    (vsAllocVars.zip (vsSizes.map .inl)).map (fun x ↦ (V.n x.1, x.2)) := by decide +kernel

/-- The stream buffer's words: the stream, padded to `childStreamCap` (`Hints.childHints`' `"stream"`). -/
def vsStreamW (stream : List E) : List E :=
  stream ++ List.replicate (Coverage.childStreamCap - stream.length) 0

/-- `dims_g`'s words: `g^logMem`, then the tables' heights as `count` (`"table_logs"`). -/
noncomputable def vsDimsW (logMem : ℕ) (heights : List ℕ) : List E :=
  gen ^ logMem :: heights.map Hints.count

/-- `kappa_base`'s words: `1`, `g^logMem`, the heights' powers. -/
noncomputable def vsKbW (logMem : ℕ) (heights : List ℕ) : List E :=
  1 :: gen ^ logMem :: heights.map Hints.count

end
end LeanVM.Guest.B1.VerifySub
