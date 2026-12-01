module

public import X86.Pilot.EqTabExit1

/-!
# `multilinear::eq_table`: `free(low)`

From `A121`: `wF` calls `free(low)` (`low`'s capacity 1024 is not zero, so the skip is refuted); `A126`: back from
`free`, `low`'s bytes no longer data memory, the registry as at the entry but for the output's block.
-/

namespace X86.Pilot.EqTab

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.EqTabWalks
open X86.Code.F.Multilinear_eq_table_522dbc3e
open X86.Pilot.EqTableSerial (El mulEl eqT TblAt outOf rP nOf rV lenOf szOf blk)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **Back from `free(low)`.** -/
structure A126 (D k : Nat) (m : MachineData) (o : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 126)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  cf : CallFrame m (B m) (ws m) st.data
  cs : ∀ r ∈ [Reg64.rbp, .r13], reg st.data r = reg m r
  lv : ∀ p, (m.dmem.get? p).isSome → live st.data.dmem p = live m.dmem p
  frame : SameOutside m.dmem st.data.dmem (fun a => InRange (outOf m) 24 a ∨ Fr D m a)
  o0 : o ≠ 0
  oal : o.toNat % 16 = 0
  oF : Fresh m.dmem st.data.dmem o (szOf m)
  lo : live st.data.dmem o = some (szOf m)
  w0 : word st.data.dmem (outOf m) = BitVec.ofNat 64 (lenOf m)
  w8 : word st.data.dmem (outOf m + BitVec.ofNat 64 8) = o
  w16 : word st.data.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (lenOf m)
  rows : TblAt st.data.dmem o (eqTab (rV m) (nOf m)) (lenOf m)

end

end

end X86.Pilot.EqTab
