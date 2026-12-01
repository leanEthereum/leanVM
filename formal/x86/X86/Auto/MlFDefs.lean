module

public import X86.Pilot.MlFoldDefs
public import X86.Pilot.FieldMul
public import X86.Pilot.EqTableSerialLanes

/-!
# `multilinear::fold`'s contract for the verification-stabilized binary

`MlFold`'s meaning (`foldE`, `Heap`, `Done`) with the new frame: the code pushes six registers, reserves 120 bytes
and calls `malloc`, `lanes::x86::mul` (which reads its own copy of `G_SPILL`, `FieldMul.tableAddr`) and, on a path
the arithmetic rules out, `RawVecInner::reserve`. It writes the 176 bytes below its return address and `malloc`'s
window below them: `Pre` maps `Stk 176` (was `Stk 144`) and the multiplier's table, `Post` names `W 176`.
-/

namespace X86.Auto.MlF

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.MlFold
open X86.Pilot.LayerMulAdd (mulP pxor mulE)

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- `mul`'s table. -/
abbrev tab : BitVec 64 := FieldMul.tableAddr

/-- The precondition: `MlFold.Pre` over the 176-byte frame, `mul`'s table (holding `G_SPILL`, 16-byte aligned) in
place of the inline product's. -/
structure Pre (m : MachineData) : Prop where
  stk : Stk 176 m
  w1 : 1 ≤ wOf m
  wLt : 32 * wOf m < 2 ^ 64
  nLt : 16 * nOf m < 2 ^ 63
  tMap : Mapped m.dmem (tabOf m) (16 * nOf m)
  tNw : NoWrap (tabOf m) (16 * nOf m)
  tW : Apart (tabOf m) (16 * nOf m) (W 176 m) (stack + 184)
  tG : Apart (tabOf m) (16 * nOf m) base size
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (W 176 m) (stack + 184)
  oG : Apart (outOf m) 24 base size
  ot : Apart (outOf m) 24 (tabOf m) (16 * nOf m)
  mMap : Mapped m.dmem tab 16
  mAt : word128 m.dmem tab = EqTableSerial.gSpill
  mNw : NoWrap tab 16
  mAl : tab.toNat % 2 ^ 4 = 0
  mW : Apart tab 16 (W 176 m) (stack + 184)
  mG : Apart tab 16 base size
  mO : Apart tab 16 (outOf m) 24

/-- The postcondition: `MlFold.Post` with the 176-byte frame. -/
def Post (m m' : MachineData) : Prop :=
  word m'.dmem (outOf m) = BitVec.ofNat 64 (capOf m) ∧
    word m'.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (lenOf m) ∧
    Heap m (word m'.dmem (outOf m + BitVec.ofNat 64 8)) m' ∧
    Done m (word m'.dmem (outOf m + BitVec.ofNat 64 8)) m'.dmem (lenOf m) ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 24 q ∨
      InRange (word m'.dmem (outOf m + BitVec.ofNat 64 8)) (16 * capOf m) q ∨ InRange base size q ∨
      InRange (W 176 m) (stack + 176) q) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

end

/-! ## `mul`'s product as `interp` -/

/-- **One output element**: `lo` plus `mul`'s product of the challenge and `lo + hi`, `mul` reading `G_SPILL`. -/
theorem mul_interp (t0 t1 l0 l1 h0 h1 : BitVec 64) :
    (l0 ^^^ (X86.Model.mulF128 EqTableSerial.gSpill (X86.Model.pair t1 t0)
        (X86.Model.pair (h1 ^^^ l1) (h0 ^^^ l0))).extractLsb' 0 64,
      l1 ^^^ (X86.Model.mulF128 EqTableSerial.gSpill (X86.Model.pair t1 t0)
        (X86.Model.pair (h1 ^^^ l1) (h0 ^^^ l0))).extractLsb' 64 64) = interp t0 t1 l0 l1 h0 h1 := by
  have e0 := EqTableSerial.mulF128_lane EqTableSerial.gSpill (X86.Model.pair t1 t0)
    (X86.Model.pair (h1 ^^^ l1) (h0 ^^^ l0)) EqTableSerial.gSpill_ok (k := 0) (by decide)
  have e1 := EqTableSerial.mulF128_lane EqTableSerial.gSpill (X86.Model.pair t1 t0)
    (X86.Model.pair (h1 ^^^ l1) (h0 ^^^ l0)) EqTableSerial.gSpill_ok (k := 1) (by decide)
  rw [Nat.mul_zero] at e0
  rw [Nat.mul_one] at e1
  rw [e0, e1]
  simp only [X86.Model.pair, BitVec.extractLsb'_append64_lo, BitVec.extractLsb'_append64_hi, interp, mulP, pxor,
    BitVec.xor_comm h0 l0, BitVec.xor_comm h1 l1]

/-- Output element `p w + j`'s rows: pair `p`, column `j`. -/
theorem loIx_eq (m : MachineData) {p j : Nat} (hj : j < wOf m) : loIx m (p * wOf m + j) = 2 * wOf m * p + j := by
  have h1 : (p * wOf m + j) / wOf m = p := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
  have h2 : (p * wOf m + j) % wOf m = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  unfold loIx
  rw [h1, h2]

end

end X86.Auto.MlF
