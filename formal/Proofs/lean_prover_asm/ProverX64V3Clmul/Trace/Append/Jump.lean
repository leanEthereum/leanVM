module

public import ProverX64V3Clmul.Trace.Append.Copy
public meta import ProverX64V3Clmul.Trace.Append.Copy

/-!
# The `JUMP` table's walks, in `RowSet::append` (x86-64)

The `JUMP` table's resize and copy are the `SET` table's code but for the table's constants
(`jumpTab`): `jumpTab_rszOk` and `jumpTab_copyOk` check, by the kernel, that its walks give the
`SET` table's leaves adapted to it, so that `resize_spec` and `copy_spec` hold for it.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Execute.RowSetAppend

set_option Elab.async false

walk_eq jumpWRsz : run jumpTab.seg (jumpTable jumpTab.seg) cutsR 0 (rszS jumpTab.H) = some (rszL jumpTab)
walk_eq jumpWR72 : run jumpTab.seg (jumpTable jumpTab.seg) cutsR 17 (rsz72S jumpTab.H) = some (r72L jumpTab)
walk_eq jumpWMal : run jumpTab.seg (jumpTable jumpTab.seg) cutsR 26 malS = some (malL jumpTab)
walk_eq jumpWMalPost : run jumpTab.seg (jumpTable jumpTab.seg) cutsR 30 (malPostS jumpTab.H) = some (malPostL jumpTab)
walk_eq jumpWRsv : run jumpTab.rsv (jumpTable jumpTab.rsv) [] 0 frS = some rsvB
walk_eq jumpWRsvPost : run jumpTab.rsv (jumpTable jumpTab.rsv) [] 7 (rsvPostS jumpTab.H) = some (rsvPostL jumpTab)
walk_eq jumpWFail : run jumpTab.fail (jumpTable jumpTab.fail) [] 0 frS = some (failL jumpTab)
walk_eq jumpWDst : run jumpTab.seg (jumpTable jumpTab.seg) cutsC 55 dstS = some dstB
walk_eq jumpWDstPost : run jumpTab.seg (jumpTable jumpTab.seg) cutsC 60 frS = some (dstPostL jumpTab)
walk_eq jumpWV16 : run jumpTab.seg (jumpTable jumpTab.seg) cutsC 113 v16S = some v16B
walk_eq jumpWV4 : run jumpTab.seg (jumpTable jumpTab.seg) cutsC 152 v4S = some v4B
walk_eq jumpWRem : run jumpTab.seg (jumpTable jumpTab.seg) cutsC 162 frS = some remB
walk_eq jumpWS1 : run jumpTab.seg (jumpTable jumpTab.seg) cutsC 175 s1S = some s1B
walk_eq jumpWS4 : run jumpTab.seg (jumpTable jumpTab.seg) cutsC 190 s4S = some s4B
walk_eq jumpWFail2 : run jumpTab.fail2 (jumpTable jumpTab.fail2) [] 0 frS = some fail2B

@[expose] public section

/-- **The `JUMP` table's resize walks.** -/
theorem jumpTab_rszOk : jumpTab.RszOk :=
  ⟨jumpWRsz, jumpWR72, jumpWMal, jumpWMalPost, jumpWRsv, jumpWRsvPost, jumpWFail, rfl, rfl, rfl, by decide, by decide, by decide⟩

/-- **The `JUMP` table's copy walks.** -/
theorem jumpTab_copyOk : jumpTab.CopyOk :=
  ⟨jumpWDst, jumpWDstPost, jumpWV16, jumpWV4, jumpWRem, jumpWS1, jumpWS4, jumpWFail2, rfl⟩

end

end ProverX64V3Clmul.Trace.Append
