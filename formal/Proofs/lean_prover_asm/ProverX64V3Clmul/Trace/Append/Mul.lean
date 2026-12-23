module

public import ProverX64V3Clmul.Trace.Append.Copy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.States

/-!
# The `MUL` table's walks, in `RowSet::append` (x86-64)

The `MUL` table's resize and copy are the `SET` table's code but for the table's constants
(`mulTab`): `mulTab_rszOk` and `mulTab_copyOk` check, by `sym_walk`, that its walks give the
`SET` table's leaves adapted to it, so that `resize_spec` and `copy_spec` hold for it.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Execute.RowSetAppend

set_option Elab.async false

sym_walk mulWRszW := run mulTab.seg (jumpTable mulTab.seg) cutsR 0 (rszS mulTab.H)
theorem mulWRsz : run mulTab.seg (jumpTable mulTab.seg) cutsR 0 (rszS mulTab.H) = some (rszL mulTab) := mulWRszW.trans rfl
sym_walk mulWR72W := run mulTab.seg (jumpTable mulTab.seg) cutsR 17 (rsz72S mulTab.H)
theorem mulWR72 : run mulTab.seg (jumpTable mulTab.seg) cutsR 17 (rsz72S mulTab.H) = some (r72L mulTab) := mulWR72W.trans rfl
sym_walk mulWMalW := run mulTab.seg (jumpTable mulTab.seg) cutsR 26 malS
theorem mulWMal : run mulTab.seg (jumpTable mulTab.seg) cutsR 26 malS = some (malL mulTab) := mulWMalW.trans rfl
sym_walk mulWMalPostW := run mulTab.seg (jumpTable mulTab.seg) cutsR 30 (malPostS mulTab.H)
theorem mulWMalPost : run mulTab.seg (jumpTable mulTab.seg) cutsR 30 (malPostS mulTab.H) = some (malPostL mulTab) := mulWMalPostW.trans rfl
sym_walk mulWRsvW := run mulTab.rsv (jumpTable mulTab.rsv) [] 0 frS
theorem mulWRsv : run mulTab.rsv (jumpTable mulTab.rsv) [] 0 frS = some rsvB := mulWRsvW.trans rfl
sym_walk mulWRsvPostW := run mulTab.rsv (jumpTable mulTab.rsv) [] 7 (rsvPostS mulTab.H)
theorem mulWRsvPost : run mulTab.rsv (jumpTable mulTab.rsv) [] 7 (rsvPostS mulTab.H) = some (rsvPostL mulTab) := mulWRsvPostW.trans rfl
sym_walk mulWFailW := run mulTab.fail (jumpTable mulTab.fail) [] 0 frS
theorem mulWFail : run mulTab.fail (jumpTable mulTab.fail) [] 0 frS = some (failL mulTab) := mulWFailW.trans rfl
sym_walk mulWDstW := run mulTab.seg (jumpTable mulTab.seg) cutsC 55 dstS
theorem mulWDst : run mulTab.seg (jumpTable mulTab.seg) cutsC 55 dstS = some dstB := mulWDstW.trans rfl
sym_walk mulWDstPostW := run mulTab.seg (jumpTable mulTab.seg) cutsC 60 frS
theorem mulWDstPost : run mulTab.seg (jumpTable mulTab.seg) cutsC 60 frS = some (dstPostL mulTab) := mulWDstPostW.trans rfl
sym_walk mulWV16W := run mulTab.seg (jumpTable mulTab.seg) cutsC 113 v16S
theorem mulWV16 : run mulTab.seg (jumpTable mulTab.seg) cutsC 113 v16S = some v16B := mulWV16W.trans rfl
sym_walk mulWV4W := run mulTab.seg (jumpTable mulTab.seg) cutsC 152 v4S
theorem mulWV4 : run mulTab.seg (jumpTable mulTab.seg) cutsC 152 v4S = some v4B := mulWV4W.trans rfl
sym_walk mulWRemW := run mulTab.seg (jumpTable mulTab.seg) cutsC 162 frS
theorem mulWRem : run mulTab.seg (jumpTable mulTab.seg) cutsC 162 frS = some remB := mulWRemW.trans rfl
sym_walk mulWS1W := run mulTab.seg (jumpTable mulTab.seg) cutsC 175 s1S
theorem mulWS1 : run mulTab.seg (jumpTable mulTab.seg) cutsC 175 s1S = some s1B := mulWS1W.trans rfl
sym_walk mulWS4W := run mulTab.seg (jumpTable mulTab.seg) cutsC 190 s4S
theorem mulWS4 : run mulTab.seg (jumpTable mulTab.seg) cutsC 190 s4S = some s4B := mulWS4W.trans rfl
sym_walk mulWFail2W := run mulTab.fail2 (jumpTable mulTab.fail2) [] 0 frS
theorem mulWFail2 : run mulTab.fail2 (jumpTable mulTab.fail2) [] 0 frS = some fail2B := mulWFail2W.trans rfl

@[expose] public section

/-- **The `MUL` table's resize walks.** -/
theorem mulTab_rszOk : mulTab.RszOk :=
  ⟨mulWRsz, mulWR72, mulWMal, mulWMalPost, mulWRsv, mulWRsvPost, mulWFail, rfl, rfl, rfl, by decide, by decide, by decide⟩

/-- **The `MUL` table's copy walks.** -/
theorem mulTab_copyOk : mulTab.CopyOk :=
  ⟨mulWDst, mulWDstPost, mulWV16, mulWV4, mulWRem, mulWS1, mulWS4, mulWFail2, rfl⟩

end

end ProverX64V3Clmul.Trace.Append
