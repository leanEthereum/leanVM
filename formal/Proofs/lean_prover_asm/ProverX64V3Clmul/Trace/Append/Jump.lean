module

public import ProverX64V3Clmul.Trace.Append.Copy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.States

/-!
# The `JUMP` table's walks, in `RowSet::append` (x86-64)

The `JUMP` table's resize and copy are the `SET` table's code but for the table's constants
(`jumpTab`): `jumpTab_rszOk` and `jumpTab_copyOk` check, by `sym_walk`, that its walks give the
`SET` table's leaves adapted to it, so that `resize_spec` and `copy_spec` hold for it.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Execute.RowSetAppend

set_option Elab.async false

sym_walk jumpWRszW := run jumpTab.seg (jumpTable jumpTab.seg) cutsR 0 (rszS jumpTab.H)
theorem jumpWRsz : run jumpTab.seg (jumpTable jumpTab.seg) cutsR 0 (rszS jumpTab.H) = some (rszL jumpTab) := jumpWRszW.trans rfl
sym_walk jumpWR72W := run jumpTab.seg (jumpTable jumpTab.seg) cutsR 17 (rsz72S jumpTab.H)
theorem jumpWR72 : run jumpTab.seg (jumpTable jumpTab.seg) cutsR 17 (rsz72S jumpTab.H) = some (r72L jumpTab) := jumpWR72W.trans rfl
sym_walk jumpWMalW := run jumpTab.seg (jumpTable jumpTab.seg) cutsR 26 malS
theorem jumpWMal : run jumpTab.seg (jumpTable jumpTab.seg) cutsR 26 malS = some (malL jumpTab) := jumpWMalW.trans rfl
sym_walk jumpWMalPostW := run jumpTab.seg (jumpTable jumpTab.seg) cutsR 30 (malPostS jumpTab.H)
theorem jumpWMalPost : run jumpTab.seg (jumpTable jumpTab.seg) cutsR 30 (malPostS jumpTab.H) = some (malPostL jumpTab) := jumpWMalPostW.trans rfl
sym_walk jumpWRsvW := run jumpTab.rsv (jumpTable jumpTab.rsv) [] 0 frS
theorem jumpWRsv : run jumpTab.rsv (jumpTable jumpTab.rsv) [] 0 frS = some rsvB := jumpWRsvW.trans rfl
sym_walk jumpWRsvPostW := run jumpTab.rsv (jumpTable jumpTab.rsv) [] 7 (rsvPostS jumpTab.H)
theorem jumpWRsvPost : run jumpTab.rsv (jumpTable jumpTab.rsv) [] 7 (rsvPostS jumpTab.H) = some (rsvPostL jumpTab) := jumpWRsvPostW.trans rfl
sym_walk jumpWFailW := run jumpTab.fail (jumpTable jumpTab.fail) [] 0 frS
theorem jumpWFail : run jumpTab.fail (jumpTable jumpTab.fail) [] 0 frS = some (failL jumpTab) := jumpWFailW.trans rfl
sym_walk jumpWDstW := run jumpTab.seg (jumpTable jumpTab.seg) cutsC 55 dstS
theorem jumpWDst : run jumpTab.seg (jumpTable jumpTab.seg) cutsC 55 dstS = some dstB := jumpWDstW.trans rfl
sym_walk jumpWDstPostW := run jumpTab.seg (jumpTable jumpTab.seg) cutsC 60 frS
theorem jumpWDstPost : run jumpTab.seg (jumpTable jumpTab.seg) cutsC 60 frS = some (dstPostL jumpTab) := jumpWDstPostW.trans rfl
sym_walk jumpWV16W := run jumpTab.seg (jumpTable jumpTab.seg) cutsC 113 v16S
theorem jumpWV16 : run jumpTab.seg (jumpTable jumpTab.seg) cutsC 113 v16S = some v16B := jumpWV16W.trans rfl
sym_walk jumpWV4W := run jumpTab.seg (jumpTable jumpTab.seg) cutsC 152 v4S
theorem jumpWV4 : run jumpTab.seg (jumpTable jumpTab.seg) cutsC 152 v4S = some v4B := jumpWV4W.trans rfl
sym_walk jumpWRemW := run jumpTab.seg (jumpTable jumpTab.seg) cutsC 162 frS
theorem jumpWRem : run jumpTab.seg (jumpTable jumpTab.seg) cutsC 162 frS = some remB := jumpWRemW.trans rfl
sym_walk jumpWS1W := run jumpTab.seg (jumpTable jumpTab.seg) cutsC 175 s1S
theorem jumpWS1 : run jumpTab.seg (jumpTable jumpTab.seg) cutsC 175 s1S = some s1B := jumpWS1W.trans rfl
sym_walk jumpWS4W := run jumpTab.seg (jumpTable jumpTab.seg) cutsC 190 s4S
theorem jumpWS4 : run jumpTab.seg (jumpTable jumpTab.seg) cutsC 190 s4S = some s4B := jumpWS4W.trans rfl
sym_walk jumpWFail2W := run jumpTab.fail2 (jumpTable jumpTab.fail2) [] 0 frS
theorem jumpWFail2 : run jumpTab.fail2 (jumpTable jumpTab.fail2) [] 0 frS = some fail2B := jumpWFail2W.trans rfl

@[expose] public section

/-- **The `JUMP` table's resize walks.** -/
theorem jumpTab_rszOk : jumpTab.RszOk :=
  ⟨jumpWRsz, jumpWR72, jumpWMal, jumpWMalPost, jumpWRsv, jumpWRsvPost, jumpWFail, rfl, rfl, rfl, by decide, by decide, by decide⟩

/-- **The `JUMP` table's copy walks.** -/
theorem jumpTab_copyOk : jumpTab.CopyOk :=
  ⟨jumpWDst, jumpWDstPost, jumpWV16, jumpWV4, jumpWRem, jumpWS1, jumpWS4, jumpWFail2, rfl⟩

end

end ProverX64V3Clmul.Trace.Append
