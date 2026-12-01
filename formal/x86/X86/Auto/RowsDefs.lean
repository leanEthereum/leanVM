module

public import X86.Pilot.MapSums
public import X86.Spec.CallStep

/-!
# `PackFold::rows` (`Rows_f717d37b`): the model and the contract

`PackFold::rows(&self, block, out)` (`crates/stable_prover/keccak_gkr/src/table.rs:86`): `self` is 32 `FieldMap`s
(128 bytes each, map `t`'s matrix of byte `r` the word at `128 t + 8 r`); `block` is `BITS = 1600` positions of 64
bytes (its length, a constant at every call, is no argument of the binary); `out[BITS * half + j]` becomes group
`half` (bytes `32 half` to `32 half + 31`) of position `j`, folded: byte `b` is the sum over `t < 32` of map `t`'s
byte map `b` applied to byte `32 half + t` (`foldB`, as `PairValuesModel.foldB`). Arguments: RDI `self`, RSI `block`,
RDX and RCX `out`'s pointer and length. The slice bound `out.len() >= 2 BITS` is the binary's trap, so it is in `Pre`.
The function's frame is 5288 bytes below the return address; `transpose_bytes` and `map_sums` use 6464 more below.
-/

namespace X86.Auto.Rows

open X86.Sym X86.Pilot X86.Pilot.Gf2Affine X86.Pilot.VecBytes

@[expose] public section

def selfP (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def blkP (m : MachineData) : BitVec 64 := m.regs.get64 .rsi
def outP (m : MachineData) : BitVec 64 := m.regs.get64 .rdx
def outN (m : MachineData) : Nat := (m.regs.get64 .rcx).toNat

/-- Map `t`'s matrix of byte `r`. -/
def matW (m : MachineData) (t r : Nat) : BitVec 64 := word m.dmem (selfP m + BitVec.ofNat 64 (128 * t + 8 * r))
/-- Byte `x` of the block. -/
def blkB (m : MachineData) (x : Nat) : BitVec 8 := memByte m.dmem (blkP m + BitVec.ofNat 64 x)

/-- Bit `q` of byte `b` of `out[i]`: over the 32 maps `t`, map `t`'s byte `b` of the block's byte
`64 (i % 1600) + 32 (i / 1600) + t`. -/
def foldBit (m : MachineData) (i b q : Nat) : Bool :=
  xorBits (fun t => affBit (matW m t b) (blkB m (64 * (i % 1600) + 32 * (i / 1600) + t)) q) 32
def foldB (m : MachineData) (i b : Nat) : BitVec 8 := BitVec.ofLanes 8 1 fun q => BitVec.ofBool (foldBit m i b q)

/-- The stack the function and its callees use: 11752 bytes below the return address. -/
def W (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 11752

section
variable [XHostV]

/-- The precondition: the stack (with the return address) data memory, not wrapping, RSP `8 mod 16`; `self` (4096
bytes), the block (102400) and `out` (`16 len`, `len >= 3200`) data memory, not wrapping, apart from the stack and
each other; `transpose_bytes`' tables at their labels, apart from the stack and `out`; DF clear. -/
structure Pre (m : MachineData) : Prop where
  sp : 11752 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  wMap : Mapped m.dmem (W m) 11760
  wNw : NoWrap (W m) 11760
  sMap : Mapped m.dmem (selfP m) 4096
  sNw : NoWrap (selfP m) 4096
  sW : Apart (selfP m) 4096 (W m) 11760
  bMap : Mapped m.dmem (blkP m) 102400
  bNw : NoWrap (blkP m) 102400
  bW : Apart (blkP m) 102400 (W m) 11760
  oMap : Mapped m.dmem (outP m) (16 * outN m)
  oNw : NoWrap (outP m) (16 * outN m)
  oW : Apart (outP m) (16 * outN m) (W m) 11760
  n : 3200 ≤ outN m
  sb : Apart (selfP m) 4096 (blkP m) 102400
  so : Apart (selfP m) 4096 (outP m) (16 * outN m)
  bo : Apart (blkP m) 102400 (outP m) (16 * outN m)
  t1At : BytesAt m.dmem TransposeBytes.T1 TransposeBytes.t1Bytes
  t1Nw : NoWrap TransposeBytes.T1 32
  t1Al : TransposeBytes.T1.toNat % 32 = 0
  t1W : Apart TransposeBytes.T1 32 (W m) 11760
  t1O : Apart TransposeBytes.T1 32 (outP m) (16 * outN m)
  t2At : BytesAt m.dmem TransposeBytes.T2 TransposeBytes.t2Bytes
  t2Nw : NoWrap TransposeBytes.T2 8
  t2W : Apart TransposeBytes.T2 8 (W m) 11760
  t2O : Apart TransposeBytes.T2 8 (outP m) (16 * outN m)
  t12 : Apart TransposeBytes.T1 32 TransposeBytes.T2 8
  df : m.df = false

end

/-- What may change: the stack below the return address, `out`. -/
def Wr (m : MachineData) (a : BitVec 64) : Prop := InRange (W m) 11752 a ∨ InRange (outP m) (16 * outN m) a

/-- The postcondition: `out[i]`, `i < 2 BITS`, folded; nothing else written but the stack; the callee-saved registers
kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ i < 3200, ∀ b < 16, memByte m'.dmem (outP m + BitVec.ofNat 64 (16 * i + b)) = foldB m i b) ∧
    SameOutside m.dmem m'.dmem (Wr m) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

end

end X86.Auto.Rows
