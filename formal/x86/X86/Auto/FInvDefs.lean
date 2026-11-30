module

public import X86.Pilot.F128Inv
public import X86.Pilot.FieldMul
public import X86.Pilot.EqTableSerialLanes
public import X86.Cfg.Sim2Heap

/-!
# `gf2_64x2::F128::inv`'s contract for the verification-stabilized binary

`F128Inv`'s meaning and frame (`F128Inv.Post`: the inverse, the 184 bytes below the return address, `Saved`). The new
code computes the norm by calling `lanes::x86::mul`, which reads its own copy of `G_SPILL` (`FieldMul.tableAddr`):
`Pre` is `F128Inv.Pre` and that table (holding `G_SPILL`, 16-byte aligned, apart from the stack). The norm is `mul`'s
low half (`norm_eq`).
-/

namespace X86.Auto.FInv

open X86 X86.Sym X86.Cfg X86.Pilot X86.Pilot.F128Inv
open X86.Model (mulF128)

@[expose] public section

section
variable [XHost]

/-- The precondition: `F128Inv.Pre`, and `mul`'s table holding `G_SPILL`, aligned, apart from the stack. -/
structure Pre (m : MachineData) : Prop where
  old : F128Inv.Pre m
  mMap : Mapped m.dmem FieldMul.tableAddr 16
  mAt : word128 m.dmem FieldMul.tableAddr = EqTableSerial.gSpill
  mNw : NoWrap FieldMul.tableAddr 16
  mAl : FieldMul.tableAddr.toNat % 2 ^ 4 = 0
  mW : Apart FieldMul.tableAddr 16 (W m) 192

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ F128Inv.Post m st.data

omit [XHost] in
/-- **The norm** is the `y^0` coefficient of `self * conjugate`, `mul`'s low half. -/
theorem norm_eq (c0 c1 : BitVec 64) :
    (mulF128 EqTableSerial.gSpill (Model.pair c1 c0) (Model.pair c1 (conj0 c0 c1))).extractLsb' 0 64 =
      normOf c0 c1 := by
  have h := EqTableSerial.mulF128_lane EqTableSerial.gSpill (Model.pair c1 c0)
    (Model.pair c1 (conj0 c0 c1)) EqTableSerial.gSpill_ok (k := 0) (by decide)
  rw [Nat.mul_zero] at h
  rw [h, BitVec.extractLsb'_append64_lo, BitVec.extractLsb'_append64_hi, BitVec.extractLsb'_append64_lo,
    BitVec.extractLsb'_append64_hi]
  rfl

end

end

end X86.Auto.FInv
