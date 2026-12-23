module

public import ProverX64V3Clmul.Calib.Frobenius.Model
public import NativeRustcX64.KeccakF.Bytes
public import NativeRustcX64.Spec.Keccak

/-!
# `frobenius`'s contract on x86-64

`frobenius(v, table)` (RDI, RSI): `table` points to the 256 words `flat` (`TableAt`, 2048 bytes
that do not wrap and are apart from the stack). It returns the model's `frobenius v flat` in RAX,
with the callee-saved registers kept and memory the same outside the 88 bytes below RSP it uses
(six pushes and 40 bytes of locals). It calls nothing: its bounds checks' panics are unreachable.
-/

namespace ProverX64V3Clmul.Calib.Frobenius

open NativeRustcX64

@[expose] public section

/-- The stack `frobenius` uses: six pushes and 40 bytes of locals. -/
def frobeniusStack : Nat := 88

/-- The 256 words of `flat` from `a`, little-endian. -/
def TableAt (d : DataMem) (a : BitVec 64) (flat : Vector UInt64 256) : Prop :=
  ∀ i (h : i < 256), KeccakF.WordAt d (a + BitVec.ofNat 64 (8 * i)) flat[i].toBitVec

/-- `frobenius`'s precondition: its stack, and the table at RSI. -/
def FrobeniusPre (flat : Vector UInt64 256) (m : MachineData) : Prop :=
  StackOk m frobeniusStack ∧ TableAt m.dmem (reg m .rsi) flat ∧ NoWrap (reg m .rsi) 2048 ∧
    Apart (stackBelow m frobeniusStack) (frobeniusStack + 8) (reg m .rsi) 2048

/-- `frobenius`'s postcondition: the model's value in RAX, the direction flag kept. -/
def FrobeniusPost (flat : Vector UInt64 256) (m m' : MachineData) : Prop :=
  reg m' .rax = (frobenius (UInt64.ofBitVec (reg m .rdi)) flat).toBitVec ∧
    SameOutside m.dmem m'.dmem (InRange (stackBelow m frobeniusStack) frobeniusStack) ∧
    Saved m m' ∧ m'.df = m.df

end

end ProverX64V3Clmul.Calib.Frobenius
