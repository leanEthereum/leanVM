module

public import X86.Pilot.ExecScalarsSetupS79
public import X86.Pilot.BumpAtEff
public import X86.Pilot.ExecGrowDefs
public import X86.Code.F.Execute_execute_scalars_3f9f3033
public import X86.Sym
public import X86.Pilot.ExecScalarsSetupMemK
public import X86.Pilot.ExecScalarsSetupWalks3
public import X86.Pilot.ExecScalarsMemSpec
public import X86.Pilot.ExecScalarsPutLink

/-!
# `cpu::execute::execute_scalars`: the entry's `put`s, generic part

`CM` (from 118 to 131: the `GPow` at 640, the `Mem` at 272, `SC` with their blocks) and `put_step`: from a `put` call
leaf whose walk wrote the return slot only, `Mem::put(c, v)` by `PutSpec` when the model's `putS` succeeds, `CM`
after it with the model's `Mem`, RAX zero.
-/

namespace X86.Pilot.ExecScalarsSetup

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsGSpec X86.Pilot.ExecScalarsMemCall
open X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsPutLink

@[expose] public section

variable [AllocModel]

/-- The `GPow` at 640 and the `Mem` at 272 built, with `SC` over their blocks (118 to 131). -/
structure CM {S : Sem} (GR : GRep S) (m : MachineData) (g : S.G) (mw : MemW) (st : MachineState) : Prop where
  sc : SC m st (mgBlk GR st.data.dmem m)
  rs : Rs m st
  inv : GInv GR st.data.dmem (gG m)
  dec : GR.dec st.data.dmem (gG m) = g
  mi : MemInv st.data.dmem (mM m)
  mem : memOf st.data.dmem (mM m) = mw

omit [AllocModel] in
/-- No byte of `a`'s range in `b`'s: apart. -/
theorem apart_of_bytes {a b : BitVec 64} {n k : Nat} (hn : 0 < n) (hk : 0 < k) (ha : NoWrap a n) (hb : NoWrap b k)
    (h : ∀ i < n, ¬InRange b k (a + BitVec.ofNat 64 i)) : Apart a n b k := by
  unfold NoWrap at ha hb
  unfold Apart
  refine Classical.byContradiction fun hc => ?_
  rcases Nat.lt_or_ge a.toNat b.toNat with hab | hab
  · refine h (b.toNat - a.toNat) (by omega) ?_
    rw [X86.Sym.inRange_iff hb, X86.Sym.toNat_add_ofNat _ _ (by omega)]
    omega
  · refine h 0 hn ?_
    rw [X86.Sym.inRange_iff hb, X86.Sym.toNat_add_ofNat _ _ (by omega)]
    omega

omit [AllocModel] in
theorem inRange_pos {a q : BitVec 64} {n : Nat} (h : InRange a n q) : 0 < n := by
  unfold InRange at h
  omega

variable [XHostV]

end

end X86.Pilot.ExecScalarsSetup
