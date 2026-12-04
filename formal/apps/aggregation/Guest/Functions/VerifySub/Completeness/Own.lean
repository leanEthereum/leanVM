/-
  Guest.Functions.VerifySub.Completeness.Own

  `verify_sub`'s own buffers: its sixteen allocations, their sizes, and the words of those the
  honest run fixes by itself.
-/

module

public import Guest.Functions.VerifySub.Completeness.Flat
public import Guest.Hints
public import Guest.AcceptableChild
import Guest.ValRef
import Guest.Data.ValNames.«verify_sub»

/-!
# The own buffers

`vs_allocs` (by the kernel): `verify_sub`'s fifteen allocations, in order, are `claim_pool`
(`6`, 159 words), `stream` (`25`, 8192), `table_rows` (`26`, 6), `dims_g` (`71`, 7), `kappa_base`
(`83`, 8), `zeta` (`254`, `g^d` words: the one dynamic allocation, by the bus depth `253`), `ood_z`
(`355`, 28), `ood_value` (`361`, 1), `fp_w` (`386`, 16), `chi` (`604`, 34), `bc_point` (`605`, 4),
`z_vals` (`619`, 78), `slices` (`620`, 64), the ring map's challenges (`918`, 16) and `c_table`
(`919`, 64). `vsSizes`: their sizes, the bus depth `d`.

Words fixed by the run alone (`vsStreamW`, `vsDimsW`, `vsKbW`): the stream padded to
`childStreamCap` (`Hints.childHints`' `"stream"`), the row counts, `dims_g` (`g^logMem`, then the
tables' heights as `count`, `Hints.childHints`' `"table_logs"`), `kappa_base`.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.Verifier Common.Parameters

@[expose] public section

/-- The allocations' values, in order. -/
def vsAllocVars : List ℕ := [6, 25, 26, 71, 83, 254, 355, 361, 386, 604, 605, 619, 620, 918, 919]

/-- **The allocations, by the kernel**: their values and sizes. -/
theorem vs_allocs : vsCPre.filterMap LeanVM.Guest.Memory.Stmt.allocSz =
    (vsAllocVars.zip [.inl 159, .inl 8192, .inl 6, .inl 7, .inl 8, .inl 34, .inl 30, .inl 1,
      .inl 16, .inl 34, .inl 4, .inl 78, .inl 64, .inl 16, .inl 64]).map
      (fun x ↦ (V.n x.1, x.2)) := by decide +kernel

/-- The own buffers' sizes. -/
def vsSizes : List ℕ :=
  [159, 8192, 6, 7, 8, 34, 30, 1, 16, 34, 4, 78, 64, 16, 64]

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
end LeanVM.Guest.Functions.VerifySub
