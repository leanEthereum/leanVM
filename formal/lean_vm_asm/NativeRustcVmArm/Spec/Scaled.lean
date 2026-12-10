module

public import NativeRustcVmArm.Spec.Arrays
public import NativeRustcVm.Field.Scaled
public import NativeRustcVmArm.Code.Vm.ScaledMul.Names
public import NativeRustcVmArm.Code.Vm.ScaledFill.Names
public import NativeRustcVmArm.Code.Vm.FieldEqKernelScaled.Names

/-!
# The contracts of `field.rs`'s `Scaled` functions on AArch64

As `NativeRustcVmArm.Spec.Field`'s and `NativeRustcVmArm.Spec.Arrays`', with the `Scaled` (22528
bytes, `scaledBytes`) at a pointer, holding the model's tables (`NativeRustcVm.Field.ScaledAt`):

- `Scaled::mul(&self, a)` (X0; `a` in X1, X2): `Model.Scaled.mul s a` in X0, X1, for the `s` the
  tables hold; a leaf that reads the tables and writes nothing.
- `Scaled::fill(&mut self, r)` (X0; `r` in X1, X2): the tables hold `Model.Scaled.fill r`; memory
  changes only in the tables and its stack.
- `eq_kernel_scaled(point, out, scaled)` (X0, X1; X2, X3; X4): as `eq_kernel` (`EqKernelPost`), with
  `out`'s first `2^|point|` elements `eqKernelScaled point`; memory changes only in `out`, the
  `Scaled` at X4 and its stack. rustc unrolled its levels past the eighth for its only caller's
  `|point| ≤ 14` (`Program::evaluate`, `min(n, 14)`), returning after the fourteenth: `|point| ≤ 14`.
-/

namespace NativeRustcVmArm

open NativeRustcArm NativeVm.Model NativeRustcVm.Field
open NativeRustcVm (EWsAt)

@[expose] public section

/-- `Scaled::mul` uses no stack. -/
def scaledMulStack : Nat := 0

/-- The stack `Scaled::fill` uses: its 272-byte frame. -/
def scaledFillStack : Nat := 272

/-- The stack `eq_kernel_scaled` uses: its 112-byte frame and the larger of `eq_kernel`'s and
`Scaled::fill`'s stacks (`Scaled::mul` uses none). -/
def eqKernelScaledStack : Nat := 112 + max eqKernelStack scaledFillStack

/-- `Scaled::mul`'s precondition: the tables mapped. -/
def ScaledMulPre (m : MachineData) : Prop := Readable m m.regs.X0.toBitVec scaledBytes

/-- `Scaled::mul`'s postcondition. -/
def ScaledMulPost (m m' : MachineData) : Prop :=
  (∀ s, ScaledAt m.dmem m.regs.X0.toBitVec s →
    m'.regs.X0 = (s.mul ⟨m.regs.X1, m.regs.X2⟩).c0 ∧ m'.regs.X1 = (s.mul ⟨m.regs.X1, m.regs.X2⟩).c1) ∧
    SameOutside m.dmem m'.dmem (InRange (stackBelow m scaledMulStack) scaledMulStack) ∧ Saved m m'

/-- `Scaled::fill`'s precondition: the tables mapped, apart from its stack. -/
def ScaledFillPre (m : MachineData) : Prop :=
  StackOk m scaledFillStack ∧ Readable m m.regs.X0.toBitVec scaledBytes ∧
    OffStack m m.regs.X0.toBitVec scaledBytes scaledFillStack

/-- `Scaled::fill`'s postcondition. -/
def ScaledFillPost (m m' : MachineData) : Prop :=
  ScaledAt m'.dmem m.regs.X0.toBitVec (Scaled.fill ⟨m.regs.X1, m.regs.X2⟩) ∧
    Changes m m' scaledFillStack m.regs.X0.toBitVec scaledBytes ∧ Saved m m'

/-- `eq_kernel_scaled`'s precondition: `|point| ≤ 14`, `point`, `out` and the `Scaled` at X4
pairwise apart and off the stack. -/
def EqKernelScaledPre (m : MachineData) : Prop :=
  StackOk m eqKernelScaledStack ∧ m.regs.X1.toNat ≤ 14 ∧
    SliceOk m m.regs.X0 m.regs.X1 eqKernelScaledStack ∧
    SliceOk m m.regs.X2 m.regs.X3 eqKernelScaledStack ∧
    Apart m.regs.X0.toBitVec (16 * m.regs.X1.toNat) m.regs.X2.toBitVec (16 * m.regs.X3.toNat) ∧
    Readable m m.regs.X4.toBitVec scaledBytes ∧
    OffStack m m.regs.X4.toBitVec scaledBytes eqKernelScaledStack ∧
    Apart m.regs.X4.toBitVec scaledBytes m.regs.X0.toBitVec (16 * m.regs.X1.toNat) ∧
    Apart m.regs.X4.toBitVec scaledBytes m.regs.X2.toBitVec (16 * m.regs.X3.toNat)

/-- `eq_kernel_scaled`'s postcondition. -/
def EqKernelScaledPost (m m' : MachineData) : Prop :=
  (if 2 ^ m.regs.X1.toNat ≤ m.regs.X3.toNat then
      m'.regs.X0 = 1 ∧ m'.regs.X1.toNat = 2 ^ m.regs.X1.toNat ∧
        EWsAt m'.dmem m.regs.X2.toBitVec (eqKernelScaled (slice m m.regs.X0 m.regs.X1)).toList
    else m'.regs.X0 = 0) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange m.regs.X2.toBitVec (16 * m.regs.X3.toNat) p ∨
      InRange m.regs.X4.toBitVec scaledBytes p ∨
      InRange (stackBelow m eqKernelScaledStack) eqKernelScaledStack p) ∧
    Saved m m'

end

end NativeRustcVmArm
