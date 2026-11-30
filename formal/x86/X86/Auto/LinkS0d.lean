module

public import X86.Auto.LinkS0c
public meta import X86.Auto.LinkTWalks

/-!
# `Mem::link` by autoproof, turn 0: a new chain's room

Back from `get_or_insert`: the chain is new (`i = n`) or not; a new one needs room (`grow_one` on the chains when
full). The cut after the chains' block is loaded (`IS`) knows the chains' length (25) and block (33).
-/

namespace X86.Auto.Link

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ExecPages X86.Pilot.PushKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsCuts
open X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsLink X86.Pilot.PBits X86.Pilot.ExecScalarsRead
open X86.Pilot.ExecScalarsCongr X86.Code.F.Link_365d34c1 X86.Auto.LinkT

@[expose] public section

variable [AllocModel]

/-- A new chain, the chains full or not: its index the chains' length (25). -/
def IR (t : Nat) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Ef m (MOf m) d (mB m t) ∧ (g (gv t 23)).toNat = iOf m t ∧ iOf m t = (mOf m t).nch ∧
    (g (gv t 25)).toNat = (mOf m t).nch ∧ lenAt d.dmem (at' (MOf m) 56) < capAt d.dmem (at' (MOf m) 56)

/-- The chains' block loaded (33). -/
def IS (t : Nat) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  IR t m g d ∧ g (gv t 33) = X86.Pilot.PushKit.ptrAt d.dmem (at' (MOf m) 56)

/-- The chains done. -/
def IF (t : Nat) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Ef m (MOf m) d (mC m t) ∧ (g (gv t 23)).toNat = iOf m t

omit [AllocModel] in
theorem mB_nch (m : MachineData) (t : Nat) : (mB m t).nch = (mOf m t).nch := by
  unfold mB lkB; exact mA_nch m t

omit [AllocModel] in
theorem mC_of_ne {m : MachineData} {t : Nat} (h : iOf m t ≠ (mOf m t).nch) : mC m t = mB m t := by
  unfold mC lkC
  rw [mB_nch]
  simp only [h, ↓reduceIte]

omit [AllocModel] in
/-- A leaf that writes nothing keeps memory. -/
theorem dmem_of [Labels] {env : Env} {S : SState} {d : MachineData} (hm : Match env S d) (hwf : env.WF)
    (h0 : limOf S = []) : d.dmem = env.mem0 :=
  Std.ExtHashMap.ext_getElem? fun a => by
    have := (hm.sameOutside_within hwf (writesWithin_limOf S)) a fun ⟨p, hp, _⟩ => by rw [h0] at hp; cases hp
    simpa [Std.ExtHashMap.get?_eq_getElem?] using this


omit [AllocModel] in
theorem cmp32 {x y : BitVec 64} (hx : x.toNat < 2 ^ 32) (hy : y.toNat < 2 ^ 32) :
    CmpOp.apply .eq .W32 x y = decide (x.toNat = y.toNat) := by
  by_cases h : x.toNat = y.toNat <;> simp [CmpOp.apply, low, Width.bits, BitVec.toNat_eq, h, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hy]

omit [AllocModel] in
theorem iOf_le {m : MachineData} {t : Nat} (h : (mOf m t).link1Ok (xOf m t)) : iOf m t ≤ (mOf m t).nch := by
  unfold iOf mA
  rw [lkI_A]
  exact ok_i h

variable [XHost] {k : Nat} {m : MachineData}

/-- The chains' header words at a cut, read by the template. -/
theorem hdrW {A : Cut2H} {P : (Nat → BitVec 64) → MachineData → Prop} {O : List (BitVec 64 × Nat)}
    {g : Nat → BitVec 64} {st : MachineState} (hpre : Pre m) (hA : At2H k (E0 m) 96 O A P g st)
    (hr1 : A.rs[1]? = some (5, 144)) {mw : MemW} (he : Ef m (MOf m) st.data mw) {o : Nat} (ho : o + 8 ≤ 144) :
    (Sym.load 1 o 8).eval (A.envAt k g st.data) = word st.data.dmem (at' (MOf m) o) := by
  have hb : (A.regions g)[1]? = some (MOf m, 144) := by
    rw [Cut.regions_get, hr1]
    show some (g 5, 144) = _
    rw [show g 5 = MOf m from hA.fixed.regs .rdi]
  exact ev_load hb (hpre.1.memAt.hdrMap he.kept) ho

omit [AllocModel] [XHost] in
theorem len_w {d : DataMem} {M : BitVec 64} {o : Nat} :
    lenAt d (at' M o) = (word d (at' M (o + 16))).toNat := by
  unfold lenAt
  rw [show at' M o + BitVec.ofNat 64 16 = at' M (o + 16) from at_add M o 16]

omit [AllocModel] [XHost] in
theorem ptr_w {d : DataMem} {M : BitVec 64} {o : Nat} :
    X86.Pilot.PushKit.ptrAt d (at' M o) = word d (at' M (o + 8)) := by
  unfold X86.Pilot.PushKit.ptrAt
  rw [show at' M o + BitVec.ofNat 64 8 = at' M (o + 8) from at_add M o 8]

end

end X86.Auto.Link
