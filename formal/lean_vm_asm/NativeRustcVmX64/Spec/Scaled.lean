module

public import NativeRustcVmX64.Spec.Arrays
public import NativeRustcVm.Field.Scaled
public import NativeRustcVmX64.Code.Vm.ScaledMul.Names
public import NativeRustcVmX64.Code.Vm.ScaledFill.Names
public import NativeRustcVmX64.Code.Vm.FieldEqKernelScaled.Names

/-!
# The contracts of `field.rs`'s `Scaled` functions on x86-64

As `NativeRustcVmX64.Spec.Field`'s and `NativeRustcVmX64.Spec.Arrays`', with the `Scaled` (22528
bytes, `scaledBytes`) at a pointer apart from the stack, holding the model's tables
(`NativeRustcVm.Field.ScaledAt`):

- `Scaled::mul(&self, a)` (RDI; `a` in RSI, RDX): `Model.Scaled.mul s a` in RAX, RDX, for the
  `s` the tables hold; a leaf that reads the tables and writes nothing.
- `Scaled::fill(&mut self, r)` (RDI; `r` in RSI, RDX): the tables hold `Model.Scaled.fill r`;
  memory changes only in the tables and its stack.
- `eq_kernel_scaled(point, out, scaled)` (RDI, RSI; RDX, RCX; R8): as `eq_kernel`
  (`EqKernelPost`), with `out`'s first `2^|point|` elements `eqKernelScaled point`; memory changes
  only in `out`, the `Scaled` at R8 and its stack.
-/

namespace NativeRustcVmX64

open NativeRustcX64 NativeVm.Model NativeRustcVm.Field
open NativeRustcVm (EWsAt)

@[expose] public section

/-- `Scaled::mul` uses no stack. -/
def scaledMulStack : Nat := 0

/-- The stack `Scaled::fill` uses: 6 pushes and its 120-byte frame, within 176 bytes (the frame
convention of `NativeRustcVmX64.Arrays.Body`, an unused 8-byte slot below RSP). -/
def scaledFillStack : Nat := 176

/-- The stack `eq_kernel_scaled` uses: 6 pushes, its 40-byte frame, a callee's return address,
and the largest of `eq_kernel`'s and `Scaled::fill`'s stacks (`Scaled::mul` uses none). -/
def eqKernelScaledStack : Nat := 96 + max eqKernelStack scaledFillStack

/-- `Scaled::mul`'s precondition: the tables mapped, apart from its return address. -/
def ScaledMulPre (m : MachineData) : Prop :=
  StackOk m scaledMulStack ∧ Mapped m.dmem (reg m .rdi) scaledBytes ∧
    NoWrap (reg m .rdi) scaledBytes ∧
    Apart (reg m .rdi) scaledBytes (stackBelow m scaledMulStack) (scaledMulStack + 8)

/-- `Scaled::mul`'s postcondition. -/
def ScaledMulPost (m m' : MachineData) : Prop :=
  (∀ s, ScaledAt m.dmem (reg m .rdi) s →
    reg m' .rax = (s.mul ⟨.ofBitVec (reg m .rsi), .ofBitVec (reg m .rdx)⟩).c0.toBitVec ∧
      reg m' .rdx = (s.mul ⟨.ofBitVec (reg m .rsi), .ofBitVec (reg m .rdx)⟩).c1.toBitVec) ∧
    SameOutside m.dmem m'.dmem (InRange (stackBelow m scaledMulStack) scaledMulStack) ∧
    Saved m m'

/-- `Scaled::fill`'s precondition: the tables mapped, apart from its stack. -/
def ScaledFillPre (m : MachineData) : Prop :=
  StackOk m scaledFillStack ∧ Readable m (reg m .rdi) scaledBytes ∧
    OffStack m (reg m .rdi) scaledBytes scaledFillStack

/-- `Scaled::fill`'s postcondition. -/
def ScaledFillPost (m m' : MachineData) : Prop :=
  ScaledAt m'.dmem (reg m .rdi) (Scaled.fill (ewArg (reg m .rsi) (reg m .rdx))) ∧
    Changes m m' scaledFillStack (reg m .rdi) scaledBytes ∧ Saved m m'

/-- `eq_kernel_scaled`'s precondition: `|point| < 64`, `point`, `out` and the `Scaled` at R8
pairwise apart and off the stack. -/
def EqKernelScaledPre (m : MachineData) : Prop :=
  StackOk m eqKernelScaledStack ∧ (reg m .rsi).toNat < 64 ∧
    SliceOk m (reg m .rdi) (reg m .rsi) eqKernelScaledStack ∧
    SliceOk m (reg m .rdx) (reg m .rcx) eqKernelScaledStack ∧
    Apart (reg m .rdi) (16 * (reg m .rsi).toNat) (reg m .rdx) (16 * (reg m .rcx).toNat) ∧
    Readable m (reg m .r8) scaledBytes ∧ OffStack m (reg m .r8) scaledBytes eqKernelScaledStack ∧
    Apart (reg m .r8) scaledBytes (reg m .rdi) (16 * (reg m .rsi).toNat) ∧
    Apart (reg m .r8) scaledBytes (reg m .rdx) (16 * (reg m .rcx).toNat)

/-- `eq_kernel_scaled`'s postcondition. -/
def EqKernelScaledPost (m m' : MachineData) : Prop :=
  (if 2 ^ (reg m .rsi).toNat ≤ (reg m .rcx).toNat then
      reg m' .rax = 1#64 ∧ (reg m' .rdx).toNat = 2 ^ (reg m .rsi).toNat ∧
        EWsAt m'.dmem (reg m .rdx) (eqKernelScaled (slice m (reg m .rdi) (reg m .rsi))).toList
    else reg m' .rax = 0#64) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange (reg m .rdx) (16 * (reg m .rcx).toNat) p ∨
      InRange (reg m .r8) scaledBytes p ∨
      InRange (stackBelow m eqKernelScaledStack) eqKernelScaledStack p) ∧
    Saved m m'

end

end NativeRustcVmX64
