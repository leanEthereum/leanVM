module

public import X86.Pilot.EqTableSerialModel
public import X86.Pilot.FieldMul
public import X86.Cfg.Sim2Heap

/-!
# `multilinear::eq_table_serial`'s contract for the verification-stabilized binary

The meaning is `EqTableSerial`'s (`eqT (rV m) n` in a fresh block of `16 · 2^n` bytes, the output's `Vec` header).
The new code (`Multilinear_eq_table_serial_5b3c2f89`) pushes six registers, takes 40 bytes and calls `calloc` and
`lanes::x86::mul` (`X86_mul_b93ad682`), which reads its own copy of `G_SPILL` (`FieldMul.tableAddr`): the stack is
`Stk 96` (the frame and the callees' return address, `calloc`'s window below), the table `mul`'s.
-/

namespace X86.Auto.ETS

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (outOf rP nOf rV lenOf szOf blk eqT TblAt)
open X86.Pilot.VecLanes (G0 G1)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- `mul`'s table (`Pre` names it `FieldMul.tableAddr`). -/
abbrev T : BitVec 64 := FieldMul.tableAddr

/-- The precondition: `r.len() ≤ 58`; the stack `calloc`, `mul` and the frame use (`Stk 96`); the output's 24 bytes,
`r`'s `16 n` and `mul`'s table (16-byte aligned, `G_SPILL`) data memory, not wrapping, apart from the stack, the
registry and each other. -/
structure Pre (m : MachineData) : Prop where
  stk : Stk 96 m
  n58 : nOf m ≤ 58
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (W 96 m) (stack + 104)
  oG : Apart (outOf m) 24 base size
  rMap : Mapped m.dmem (rP m) (16 * nOf m)
  rNw : NoWrap (rP m) (16 * nOf m)
  rW : Apart (rP m) (16 * nOf m) (W 96 m) (stack + 104)
  rG : Apart (rP m) (16 * nOf m) base size
  rO : Apart (rP m) (16 * nOf m) (outOf m) 24
  tMap : Mapped m.dmem FieldMul.tableAddr 16
  tNw : NoWrap FieldMul.tableAddr 16
  tAl : FieldMul.tableAddr.toNat % 16 = 0
  t0 : word m.dmem FieldMul.tableAddr = BitVec.ofNat 64 G0
  t1 : word m.dmem (FieldMul.tableAddr + BitVec.ofNat 64 8) = BitVec.ofNat 64 G1
  tW : Apart FieldMul.tableAddr 16 (W 96 m) (stack + 104)
  tG : Apart FieldMul.tableAddr 16 base size
  tO : Apart FieldMul.tableAddr 16 (outOf m) 24

/-- `Pre` with `r` apart from the stack and the output only when not empty (`SepH`): what the function's proof reads. -/
structure PreH (m : MachineData) : Prop where
  stk : Stk 96 m
  n58 : nOf m ≤ 58
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (W 96 m) (stack + 104)
  oG : Apart (outOf m) 24 base size
  rMap : Mapped m.dmem (rP m) (16 * nOf m)
  rNw : NoWrap (rP m) (16 * nOf m)
  rW : X86.Cfg.SepH (rP m) (16 * nOf m) (W 96 m) (stack + 104)
  rG : Apart (rP m) (16 * nOf m) base size
  rO : X86.Cfg.SepH (rP m) (16 * nOf m) (outOf m) 24
  tMap : Mapped m.dmem FieldMul.tableAddr 16
  tNw : NoWrap FieldMul.tableAddr 16
  tAl : FieldMul.tableAddr.toNat % 16 = 0
  t0 : word m.dmem FieldMul.tableAddr = BitVec.ofNat 64 G0
  t1 : word m.dmem (FieldMul.tableAddr + BitVec.ofNat 64 8) = BitVec.ofNat 64 G1
  tW : Apart FieldMul.tableAddr 16 (W 96 m) (stack + 104)
  tG : Apart FieldMul.tableAddr 16 base size
  tO : Apart FieldMul.tableAddr 16 (outOf m) 24

theorem Pre.h {m : MachineData} (h : Pre m) : PreH m :=
  ⟨h.stk, h.n58, h.oMap, h.oNw, h.oW, h.oG, h.rMap, h.rNw, .inr (.inr h.rW), h.rG, .inr (.inr h.rO),
    h.tMap, h.tNw, h.tAl, h.t0, h.t1, h.tW, h.tG, h.tO⟩

/-- The postcondition: the output is `Vec { cap: 2^n, ptr, len: 2^n }`, `ptr` a fresh 16-byte aligned block of
`16 · 2^n` bytes in the registry holding `eqT r n`; every byte outside the output, the block, the registry and the stack
below the return address as it was; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  word m'.dmem (outOf m) = BitVec.ofNat 64 (lenOf m) ∧
    word m'.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (lenOf m) ∧
    blk m m' ≠ 0 ∧ (blk m m').toNat % 16 = 0 ∧ Fresh m.dmem m'.dmem (blk m m') (szOf m) ∧
    Adds m.dmem m'.dmem (blk m m') (szOf m) ∧ TblAt m'.dmem (blk m m') (eqT (rV m) (nOf m)) (lenOf m) ∧
    SameOutside m.dmem m'.dmem (fun a => InRange (outOf m) 24 a ∨ InRange (blk m m') (szOf m) a ∨
      InRange base size a ∨ InRange (W 96 m) (stack + 96) a) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

end

end

end X86.Auto.ETS
