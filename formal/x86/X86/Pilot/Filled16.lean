module

public import X86.Sym.Facts
public import X86.Spec.Word
public meta import X86.Sym

/-!
# Pilot: `stable_parallel::filled::<F128>`'s pool task

The task of `filled(n, value)` over its range `s..e` for a 16-byte value: the value's two words into each slot, read
again from the value each turn. One walk per slot, the slot and the value regions of their own by aliases.
-/

namespace X86.Pilot.Filled16

open X86.Sym

@[expose] public section

def sOf (m : MachineData) : Nat := (m.regs.get64 .rsi).toNat
def eOf (m : MachineData) : Nat := (m.regs.get64 .rdx).toNat
def cellOf (m : MachineData) : BitVec 64 := word m.dmem (m.regs.get64 .rdi)
def baseOf (m : MachineData) : BitVec 64 := word m.dmem (m.regs.get64 .rdi + BitVec.ofNat 64 8)
def outOf (m : MachineData) : BitVec 64 := baseOf m + BitVec.ofNat 64 (16 * sOf m)

structure Pre (m : MachineData) : Prop where
  kMap : Mapped m.dmem (rspOf m) 8
  kNw : NoWrap (rspOf m) 8
  cMap : Mapped m.dmem (m.regs.get64 .rdi) 16
  cNw : NoWrap (m.regs.get64 .rdi) 16
  vMap : Mapped m.dmem (cellOf m) 16
  vNw : NoWrap (cellOf m) 16
  cK : Apart (m.regs.get64 .rdi) 16 (rspOf m) 8
  vK : Apart (cellOf m) 16 (rspOf m) 8
  oMap : Mapped m.dmem (outOf m) (16 * (eOf m - sOf m))
  oNw : NoWrap (outOf m) (16 * (eOf m - sOf m))
  oK : Apart (outOf m) (16 * (eOf m - sOf m)) (rspOf m) 8
  ov : Apart (outOf m) (16 * (eOf m - sOf m)) (cellOf m) 16

/-- The postcondition: each slot of the range holds the value's two words; every other byte as it was; the
callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ t, sOf m ≤ t → t < eOf m → word m'.dmem (baseOf m + BitVec.ofNat 64 (16 * t)) = word m.dmem (cellOf m) ∧
      word m'.dmem (baseOf m + BitVec.ofNat 64 (16 * t + 8)) = word m.dmem (cellOf m + BitVec.ofNat 64 8)) ∧
    SameOutside m.dmem m'.dmem (InRange (outOf m) (16 * (eOf m - sOf m))) ∧ Saved m m'

section
variable [XHostV]

structure WHead (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 8)
  ge : sOf m ≤ i
  lt : i < eOf m
  rax : st.data.regs.get64 .rax = cellOf m
  rcx : st.data.regs.get64 .rcx = baseOf m + BitVec.ofNat 64 (16 * i + 8)
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (eOf m - i)
  rsp : rspOf st.data = rspOf m
  cs : ∀ r, calleeSaved r = true → st.data.regs.get64 r = m.regs.get64 r
  df : st.data.df = m.df
  done : ∀ t, sOf m ≤ t → t < i → word st.data.dmem (baseOf m + BitVec.ofNat 64 (16 * t)) = word m.dmem (cellOf m) ∧
    word st.data.dmem (baseOf m + BitVec.ofNat 64 (16 * t + 8)) = word m.dmem (cellOf m + BitVec.ofNat 64 8)
  frame : SameOutside m.dmem st.data.dmem (InRange (outOf m) (16 * (i - sOf m)))
  kept : Kept m.dmem st.data.dmem

end

end

end X86.Pilot.Filled16
