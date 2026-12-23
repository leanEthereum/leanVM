module

public import ProverX64V3Clmul.Trace.Append.Copy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.States

/-!
# The `SET` table's walks, in `RowSet::append` (x86-64)

The `SET` table's resize and copy are the `SET` table's code but for the table's constants
(`setTab`): `setTab_rszOk` and `setTab_copyOk` check, by `sym_walk`, that its walks give the
`SET` table's leaves adapted to it, so that `resize_spec` and `copy_spec` hold for it.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Execute.RowSetAppend

set_option Elab.async false

sym_walk setWRszW := run setTab.seg (jumpTable setTab.seg) cutsR 0 (rszS setTab.H)
theorem setWRsz : run setTab.seg (jumpTable setTab.seg) cutsR 0 (rszS setTab.H) = some (rszL setTab) := setWRszW.trans rfl
sym_walk setWR72W := run setTab.seg (jumpTable setTab.seg) cutsR 17 (rsz72S setTab.H)
theorem setWR72 : run setTab.seg (jumpTable setTab.seg) cutsR 17 (rsz72S setTab.H) = some (r72L setTab) := setWR72W.trans rfl
sym_walk setWMalW := run setTab.seg (jumpTable setTab.seg) cutsR 26 malS
theorem setWMal : run setTab.seg (jumpTable setTab.seg) cutsR 26 malS = some (malL setTab) := setWMalW.trans rfl
sym_walk setWMalPostW := run setTab.seg (jumpTable setTab.seg) cutsR 30 (malPostS setTab.H)
theorem setWMalPost : run setTab.seg (jumpTable setTab.seg) cutsR 30 (malPostS setTab.H) = some (malPostL setTab) := setWMalPostW.trans rfl
sym_walk setWRsvW := run setTab.rsv (jumpTable setTab.rsv) [] 0 frS
theorem setWRsv : run setTab.rsv (jumpTable setTab.rsv) [] 0 frS = some rsvB := setWRsvW.trans rfl
sym_walk setWRsvPostW := run setTab.rsv (jumpTable setTab.rsv) [] 7 (rsvPostS setTab.H)
theorem setWRsvPost : run setTab.rsv (jumpTable setTab.rsv) [] 7 (rsvPostS setTab.H) = some (rsvPostL setTab) := setWRsvPostW.trans rfl
sym_walk setWFailW := run setTab.fail (jumpTable setTab.fail) [] 0 frS
theorem setWFail : run setTab.fail (jumpTable setTab.fail) [] 0 frS = some (failL setTab) := setWFailW.trans rfl
sym_walk setWDstW := run setTab.seg (jumpTable setTab.seg) cutsC 55 dstS
theorem setWDst : run setTab.seg (jumpTable setTab.seg) cutsC 55 dstS = some dstB := setWDstW.trans rfl
sym_walk setWDstPostW := run setTab.seg (jumpTable setTab.seg) cutsC 60 frS
theorem setWDstPost : run setTab.seg (jumpTable setTab.seg) cutsC 60 frS = some (dstPostL setTab) := setWDstPostW.trans rfl
sym_walk setWV16W := run setTab.seg (jumpTable setTab.seg) cutsC 113 v16S
theorem setWV16 : run setTab.seg (jumpTable setTab.seg) cutsC 113 v16S = some v16B := setWV16W.trans rfl
sym_walk setWV4W := run setTab.seg (jumpTable setTab.seg) cutsC 152 v4S
theorem setWV4 : run setTab.seg (jumpTable setTab.seg) cutsC 152 v4S = some v4B := setWV4W.trans rfl
sym_walk setWRemW := run setTab.seg (jumpTable setTab.seg) cutsC 162 frS
theorem setWRem : run setTab.seg (jumpTable setTab.seg) cutsC 162 frS = some remB := setWRemW.trans rfl
sym_walk setWS1W := run setTab.seg (jumpTable setTab.seg) cutsC 175 s1S
theorem setWS1 : run setTab.seg (jumpTable setTab.seg) cutsC 175 s1S = some s1B := setWS1W.trans rfl
sym_walk setWS4W := run setTab.seg (jumpTable setTab.seg) cutsC 190 s4S
theorem setWS4 : run setTab.seg (jumpTable setTab.seg) cutsC 190 s4S = some s4B := setWS4W.trans rfl
sym_walk setWFail2W := run setTab.fail2 (jumpTable setTab.fail2) [] 0 frS
theorem setWFail2 : run setTab.fail2 (jumpTable setTab.fail2) [] 0 frS = some fail2B := setWFail2W.trans rfl

@[expose] public section

/-- **The `SET` table's resize walks.** -/
theorem setTab_rszOk : setTab.RszOk :=
  ⟨setWRsz, setWR72, setWMal, setWMalPost, setWRsv, setWRsvPost, setWFail, rfl, rfl, rfl, by decide, by decide, by decide⟩

/-- **The `SET` table's copy walks.** -/
theorem setTab_copyOk : setTab.CopyOk :=
  ⟨setWDst, setWDstPost, setWV16, setWV4, setWRem, setWS1, setWS4, setWFail2, rfl⟩

end

end ProverX64V3Clmul.Trace.Append
