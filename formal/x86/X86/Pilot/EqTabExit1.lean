module

public import X86.Pilot.EqTabExitKit
public import X86.Cfg.Tac2Kit

/-!
# `multilinear::eq_table`: the output's length, `free(high)`

From `dispatch`'s return (`At116`): `wD` stores the output's length `1 << n` and calls `free(high)` (`high`'s capacity
`2^(n-10)` is not zero, so the skip is refuted); `A121`: back from `free`, `high`'s bytes no longer data memory.
-/

namespace X86.Pilot.EqTab

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.EqTabWalks
open X86.Code.F.Multilinear_eq_table_522dbc3e
open X86.Pilot.EqTableSerial (El mulEl eqT TblAt outOf rP nOf rV lenOf szOf blk)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **Back from `free(high)`.** -/
structure A121 (D k : Nat) (m : MachineData) (q o : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 121)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  cf : CallFrame m (B m) (ws m) st.data
  cs : ∀ r ∈ [Reg64.rbp, .r13], reg st.data r = reg m r
  q0 : q ≠ 0
  qF : Fresh m.dmem st.data.dmem q 16384
  lq : live st.data.dmem q = some 16384
  lv : ∀ p, p ≠ q → (m.dmem.get? p).isSome → live st.data.dmem p = live m.dmem p
  frame : SameOutside m.dmem st.data.dmem (fun a => InRange (outOf m) 24 a ∨ Fr D m a)
  l8 : word st.data.dmem (B m + BitVec.ofNat 64 8) = BitVec.ofNat 64 1024
  l16 : word st.data.dmem (B m + BitVec.ofNat 64 16) = q
  o0 : o ≠ 0
  oal : o.toNat % 16 = 0
  oF : Fresh m.dmem st.data.dmem o (szOf m)
  lo : live st.data.dmem o = some (szOf m)
  oq : Apart o (szOf m) q 16384
  w0 : word st.data.dmem (outOf m) = BitVec.ofNat 64 (lenOf m)
  w8 : word st.data.dmem (outOf m + BitVec.ofNat 64 8) = o
  w16 : word st.data.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (lenOf m)
  rows : TblAt st.data.dmem o (eqTab (rV m) (nOf m)) (lenOf m)

end

end

end X86.Pilot.EqTab
