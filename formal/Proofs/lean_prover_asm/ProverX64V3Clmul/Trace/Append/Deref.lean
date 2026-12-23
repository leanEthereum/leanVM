module

public import ProverX64V3Clmul.Trace.Append.Copy
public meta import ProverX64V3Clmul.Trace.Append.Copy

/-!
# The `DEREF` table's walks, in `RowSet::append` (x86-64)

The `DEREF` table's resize and copy are the `SET` table's code but for the table's constants
(`derefTab`): `derefTab_rszOk` and `derefTab_copyOk` check, by the kernel, that its walks give the
`SET` table's leaves adapted to it, so that `resize_spec` and `copy_spec` hold for it.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Execute.RowSetAppend

set_option Elab.async false

walk_eq derefWRsz : run derefTab.seg (jumpTable derefTab.seg) cutsR 0 (rszS derefTab.H) = some (rszL derefTab)
walk_eq derefWR72 : run derefTab.seg (jumpTable derefTab.seg) cutsR 17 (rsz72S derefTab.H) = some (r72L derefTab)
walk_eq derefWMal : run derefTab.seg (jumpTable derefTab.seg) cutsR 26 malS = some (malL derefTab)
walk_eq derefWMalPost : run derefTab.seg (jumpTable derefTab.seg) cutsR 30 (malPostS derefTab.H) = some (malPostL derefTab)
walk_eq derefWRsv : run derefTab.rsv (jumpTable derefTab.rsv) [] 0 frS = some rsvB
walk_eq derefWRsvPost : run derefTab.rsv (jumpTable derefTab.rsv) [] 7 (rsvPostS derefTab.H) = some (rsvPostL derefTab)
walk_eq derefWFail : run derefTab.fail (jumpTable derefTab.fail) [] 0 frS = some (failL derefTab)
walk_eq derefWDst : run derefTab.seg (jumpTable derefTab.seg) cutsC 55 dstS = some dstB
walk_eq derefWDstPost : run derefTab.seg (jumpTable derefTab.seg) cutsC 60 frS = some (dstPostL derefTab)
walk_eq derefWV16 : run derefTab.seg (jumpTable derefTab.seg) cutsC 113 v16S = some v16B
walk_eq derefWV4 : run derefTab.seg (jumpTable derefTab.seg) cutsC 152 v4S = some v4B
walk_eq derefWRem : run derefTab.seg (jumpTable derefTab.seg) cutsC 162 frS = some remB
walk_eq derefWS1 : run derefTab.seg (jumpTable derefTab.seg) cutsC 175 s1S = some s1B
walk_eq derefWS4 : run derefTab.seg (jumpTable derefTab.seg) cutsC 190 s4S = some s4B
walk_eq derefWFail2 : run derefTab.fail2 (jumpTable derefTab.fail2) [] 0 frS = some fail2B

@[expose] public section

/-- **The `DEREF` table's resize walks.** -/
theorem derefTab_rszOk : derefTab.RszOk :=
  ⟨derefWRsz, derefWR72, derefWMal, derefWMalPost, derefWRsv, derefWRsvPost, derefWFail, rfl, rfl, rfl, by decide, by decide, by decide⟩

/-- **The `DEREF` table's copy walks.** -/
theorem derefTab_copyOk : derefTab.CopyOk :=
  ⟨derefWDst, derefWDstPost, derefWV16, derefWV4, derefWRem, derefWS1, derefWS4, derefWFail2, rfl⟩

end

end ProverX64V3Clmul.Trace.Append
