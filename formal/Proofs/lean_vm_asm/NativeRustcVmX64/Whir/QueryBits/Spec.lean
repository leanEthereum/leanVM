module

public import NativeRustcVmX64.Basic
public import NativeVm.Model.Whir

namespace NativeRustcVmX64

open NativeRustcX64 NativeVm.Model

@[expose] public section

/-- `query_bits` makes no stack writes. -/
def queryBitsStack : Nat := 0

/-- RDI points to the cubic challenge; RSI and RDX are the shift and depth. -/
def QueryBitsPre (m : MachineData) : Prop :=
  StackOk m queryBitsStack ∧ Mapped m.dmem (reg m .rdi) 24 ∧
    NoWrap (reg m .rdi) 24 ∧ Apart (rspOf m) 8 (reg m .rdi) 24

/-- The selected window of the challenge in RAX, with memory unchanged. -/
def QueryBitsPost (m m' : MachineData) : Prop :=
  reg m' .rax = (queryBits (NativeRustcVm.ewOf m.dmem (reg m .rdi))
    (reg m .rsi).toNat (reg m .rdx).toNat).toBitVec ∧ m'.dmem = m.dmem ∧ Saved m m'

end

end NativeRustcVmX64
