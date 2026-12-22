module

public import NativeRustcVmArm.Spec.Arrays
public import NativeRustcVm.Field.Scaled
public import Bridge.NativeRustcVmArm.Code.Vm.ScaledMul.Names
public import Bridge.NativeRustcVmArm.Code.Vm.ScaledFill.Names
public import Bridge.NativeRustcVmArm.Code.Vm.FieldEqKernelScaled.Names

/-!
# The contracts of `field.rs`'s `Scaled` functions on AArch64

The `Scaled` at a pointer holds 50688 bytes of tables (`NativeRustcVm.Field.ScaledAt`).

- `Scaled::mul(out, &self, a)` (X0, X1, X2): writes `Model.Scaled.mul s a` to `out`.
- `Scaled::fill(&mut self, r)` (X0, X1): fills the tables with `Model.Scaled.fill r`.
- `eq_kernel_scaled(point, out, scaled)` (X0, X1; X2; X3) fills the first `2^|point|`
  elements of `out`, a fixed 8192-element slice, with `eqKernelScaled point`. Its only caller
  (`Program::evaluate`) limits `|point|` to 13.
-/

namespace NativeRustcVmArm

open NativeRustcArm NativeVm.Model NativeRustcVm.Field
open NativeRustcVm (EWAt EWsAt)

@[expose] public section

/-- `Scaled::mul` uses no stack. -/
def scaledMulStack : Nat := 0

/-- The stack budget for `Scaled::fill`. -/
def scaledFillStack : Nat := 208

/-- The stack for `eq_kernel_scaled`: 128 bytes and the largest callee's stack. -/
def eqKernelScaledStack : Nat := 128 + max eqKernelStack scaledFillStack

/-- The specialization of `eq_kernel_scaled` writes into an 8192-element buffer. -/
def eqKernelScaledCapacity : Nat := 8192

/-- `Scaled::mul`'s return slot, tables, and argument are mapped. -/
def ScaledMulPre (m : MachineData) : Prop :=
  Readable m m.regs.X0.toBitVec 24 ∧ Readable m m.regs.X1.toBitVec scaledBytes ∧
    Readable m m.regs.X2.toBitVec 24

/-- `Scaled::mul` writes just the return slot. -/
def ScaledMulPost (m m' : MachineData) : Prop :=
  (∀ s a, ScaledAt m.dmem m.regs.X1.toBitVec s → EWAt m.dmem m.regs.X2.toBitVec a →
    EWAt m'.dmem m.regs.X0.toBitVec (s.mul a)) ∧
    Changes m m' scaledMulStack m.regs.X0.toBitVec 24 ∧ Saved m m'

/-- `Scaled::fill`'s stack, the tables, and the argument are mapped. -/
def ScaledFillPre (m : MachineData) : Prop :=
  StackOk m scaledFillStack ∧
    Readable m m.regs.X0.toBitVec scaledBytes ∧ OffStack m m.regs.X0.toBitVec scaledBytes scaledFillStack ∧
    Readable m m.regs.X1.toBitVec 24 ∧ OffStack m m.regs.X1.toBitVec 24 scaledFillStack

/-- `Scaled::fill` reads the argument before filling the three groups of tables. -/
def ScaledFillPost (m m' : MachineData) : Prop :=
  (∀ a, EWAt m.dmem m.regs.X1.toBitVec a →
    ScaledAt m'.dmem m.regs.X0.toBitVec (Scaled.fill a)) ∧
    Changes m m' scaledFillStack m.regs.X0.toBitVec scaledBytes ∧ Saved m m'

/-- `eq_kernel_scaled`'s point, output, and tables are pairwise apart and off the stack. -/
def EqKernelScaledPre (m : MachineData) : Prop :=
  StackOk m eqKernelScaledStack ∧ m.regs.X1.toNat ≤ 13 ∧
    SliceOk m m.regs.X0 m.regs.X1 eqKernelScaledStack ∧
    SliceOk m m.regs.X2 eqKernelScaledCapacity.toUInt64 eqKernelScaledStack ∧
    Apart m.regs.X0.toBitVec (24 * m.regs.X1.toNat) m.regs.X2.toBitVec (24 * eqKernelScaledCapacity) ∧
    Readable m m.regs.X3.toBitVec scaledBytes ∧
    OffStack m m.regs.X3.toBitVec scaledBytes eqKernelScaledStack ∧
    Apart m.regs.X3.toBitVec scaledBytes m.regs.X0.toBitVec (24 * m.regs.X1.toNat) ∧
    Apart m.regs.X3.toBitVec scaledBytes m.regs.X2.toBitVec (24 * eqKernelScaledCapacity)

/-- `eq_kernel_scaled` returns `Some(2^|point|)` and the corresponding equality weights. -/
def EqKernelScaledPost (m m' : MachineData) : Prop :=
  (m'.regs.X0 = 1 ∧ m'.regs.X1.toNat = 2 ^ m.regs.X1.toNat ∧
    EWsAt m'.dmem m.regs.X2.toBitVec (eqKernelScaled (slice m m.regs.X0 m.regs.X1)).toList) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange m.regs.X2.toBitVec (24 * eqKernelScaledCapacity) p ∨
      InRange m.regs.X3.toBitVec scaledBytes p ∨
      InRange (stackBelow m eqKernelScaledStack) eqKernelScaledStack p) ∧
    Saved m m'

end

end NativeRustcVmArm
