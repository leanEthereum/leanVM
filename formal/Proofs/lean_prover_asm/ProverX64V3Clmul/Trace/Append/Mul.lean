module

public import ProverX64V3Clmul.Trace.Append.Copy
public meta import ProverX64V3Clmul.Trace.Append.Copy

/-!
# The `MUL` table's walks, in `RowSet::append` (x86-64)

The `MUL` table's resize and copy are the `SET` table's code but for the table's constants
(`mulTab`): `mulTab_rszOk` and `mulTab_copyOk` check, by the kernel, that its walks give the
`SET` table's leaves adapted to it, so that `resize_spec` and `copy_spec` hold for it.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Execute.RowSetAppend

set_option Elab.async false

walk_eq mulWRsz : run mulTab.seg (jumpTable mulTab.seg) cutsR 0 (rszS mulTab.H) = some (rszL mulTab)
walk_eq mulWR72 : run mulTab.seg (jumpTable mulTab.seg) cutsR 17 (rsz72S mulTab.H) = some (r72L mulTab)
walk_eq mulWMal : run mulTab.seg (jumpTable mulTab.seg) cutsR 26 malS = some (malL mulTab)
walk_eq mulWMalPost : run mulTab.seg (jumpTable mulTab.seg) cutsR 30 (malPostS mulTab.H) = some (malPostL mulTab)
walk_eq mulWRsv : run mulTab.rsv (jumpTable mulTab.rsv) [] 0 frS = some rsvB
walk_eq mulWRsvPost : run mulTab.rsv (jumpTable mulTab.rsv) [] 7 (rsvPostS mulTab.H) = some (rsvPostL mulTab)
walk_eq mulWFail : run mulTab.fail (jumpTable mulTab.fail) [] 0 frS = some (failL mulTab)
walk_eq mulWDst : run mulTab.seg (jumpTable mulTab.seg) cutsC 55 dstS = some dstB
walk_eq mulWDstPost : run mulTab.seg (jumpTable mulTab.seg) cutsC 60 frS = some (dstPostL mulTab)
walk_eq mulWV16 : run mulTab.seg (jumpTable mulTab.seg) cutsC 113 v16S = some v16B
walk_eq mulWV4 : run mulTab.seg (jumpTable mulTab.seg) cutsC 152 v4S = some v4B
walk_eq mulWRem : run mulTab.seg (jumpTable mulTab.seg) cutsC 162 frS = some remB
walk_eq mulWS1 : run mulTab.seg (jumpTable mulTab.seg) cutsC 175 s1S = some s1B
walk_eq mulWS4 : run mulTab.seg (jumpTable mulTab.seg) cutsC 190 s4S = some s4B
walk_eq mulWFail2 : run mulTab.fail2 (jumpTable mulTab.fail2) [] 0 frS = some fail2B

@[expose] public section

/-- **The `MUL` table's resize walks.** -/
theorem mulTab_rszOk : mulTab.RszOk :=
  ⟨mulWRsz, mulWR72, mulWMal, mulWMalPost, mulWRsv, mulWRsvPost, mulWFail, rfl, rfl, rfl, by decide, by decide, by decide⟩

/-- **The `MUL` table's copy walks.** -/
theorem mulTab_copyOk : mulTab.CopyOk :=
  ⟨mulWDst, mulWDstPost, mulWV16, mulWV4, mulWRem, mulWS1, mulWS4, mulWFail2, rfl⟩

end

end ProverX64V3Clmul.Trace.Append
