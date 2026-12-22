module

public import NativeRustcVmX64.Spec.Arrays
public import NativeRustcVm.Field.Scaled
public import Bridge.NativeRustcVmX64.Code.Vm.ScaledMul.Names
public import Bridge.NativeRustcVmX64.Code.Vm.ScaledFill.Names
public import Bridge.NativeRustcVmX64.Code.Vm.FieldEqKernelScaled.Names

/-!
# The contracts of `field.rs`'s `Scaled` functions on x86-64

The `Scaled` at a pointer holds 50688 bytes of tables (`NativeRustcVm.Field.ScaledAt`).

- `Scaled::mul(out, &self, a)` (RDI, RSI, RDX) writes `Model.Scaled.mul s a` to `out`.
- `Scaled::fill(&mut self, r)` (RDI, RSI) fills the tables with `Model.Scaled.fill r`.
- `eq_kernel_scaled(point, out, scaled)` (RDI, RSI; RDX; RCX) fills the first `2^|point|`
  elements of `out`, a fixed 8192-element slice, with `eqKernelScaled point`. Its only caller
  (`Program::evaluate`) limits `|point|` to 13.
-/

namespace NativeRustcVmX64

open NativeRustcX64 NativeVm.Model NativeRustcVm.Field
open NativeRustcVm (EWAt EWsAt)

@[expose] public section

/-- `Scaled::mul` pushes RBX, R14, and R15. -/
def scaledMulStack : Nat := 24

/-- Six pushes and 224 local bytes, with the symbolic frame's extra slot below RSP. -/
def scaledFillStack : Nat := 280

/-- Six pushes, 56 local bytes, a callee's return address and the largest callee frame. -/
def eqKernelScaledStack : Nat := 112 + max eqKernelStack scaledFillStack

/-- The capacity specialized by rustc at the only call site. -/
def eqKernelScaledCapacity : Nat := 8192

/-- `Scaled::mul`'s return slot, tables, and argument are mapped and off the stack. -/
def ScaledMulPre (m : MachineData) : Prop :=
  StackOk m scaledMulStack ∧
    Readable m (reg m .rdi) 24 ∧ OffStack m (reg m .rdi) 24 scaledMulStack ∧
    Readable m (reg m .rsi) scaledBytes ∧ OffStack m (reg m .rsi) scaledBytes scaledMulStack ∧
    Readable m (reg m .rdx) 24 ∧ OffStack m (reg m .rdx) 24 scaledMulStack

/-- `Scaled::mul` writes just the return slot and its stack. -/
def ScaledMulPost (m m' : MachineData) : Prop :=
  (∀ s a, ScaledAt m.dmem (reg m .rsi) s → EWAt m.dmem (reg m .rdx) a →
    EWAt m'.dmem (reg m .rdi) (s.mul a)) ∧
    Changes m m' scaledMulStack (reg m .rdi) 24 ∧ Saved m m'

/-- `Scaled::fill`'s stack, tables and argument are mapped and off the stack. -/
def ScaledFillPre (m : MachineData) : Prop :=
  StackOk m scaledFillStack ∧
    Readable m (reg m .rdi) scaledBytes ∧ OffStack m (reg m .rdi) scaledBytes scaledFillStack ∧
    Readable m (reg m .rsi) 24 ∧ OffStack m (reg m .rsi) 24 scaledFillStack

/-- `Scaled::fill` reads the argument before filling the three groups of tables. -/
def ScaledFillPost (m m' : MachineData) : Prop :=
  (∀ a, EWAt m.dmem (reg m .rsi) a →
    ScaledAt m'.dmem (reg m .rdi) (Scaled.fill a)) ∧
    Changes m m' scaledFillStack (reg m .rdi) scaledBytes ∧ Saved m m'

/-- `eq_kernel_scaled`'s point, output and tables are pairwise apart and off the stack. -/
def EqKernelScaledPre (m : MachineData) : Prop :=
  StackOk m eqKernelScaledStack ∧ (reg m .rsi).toNat ≤ 13 ∧
    SliceOk m (reg m .rdi) (reg m .rsi) eqKernelScaledStack ∧
    SliceOk m (reg m .rdx) (BitVec.ofNat 64 eqKernelScaledCapacity) eqKernelScaledStack ∧
    Apart (reg m .rdi) (24 * (reg m .rsi).toNat) (reg m .rdx) (24 * eqKernelScaledCapacity) ∧
    Readable m (reg m .rcx) scaledBytes ∧ OffStack m (reg m .rcx) scaledBytes eqKernelScaledStack ∧
    Apart (reg m .rcx) scaledBytes (reg m .rdi) (24 * (reg m .rsi).toNat) ∧
    Apart (reg m .rcx) scaledBytes (reg m .rdx) (24 * eqKernelScaledCapacity)

/-- `eq_kernel_scaled` returns `Some(2^|point|)` and the corresponding equality weights. -/
def EqKernelScaledPost (m m' : MachineData) : Prop :=
  (reg m' .rax = 1#64 ∧ (reg m' .rdx).toNat = 2 ^ (reg m .rsi).toNat ∧
    EWsAt m'.dmem (reg m .rdx) (eqKernelScaled (slice m (reg m .rdi) (reg m .rsi))).toList) ∧
    SameOutside m.dmem m'.dmem (fun p ↦
      InRange (reg m .rdx) (24 * eqKernelScaledCapacity) p ∨
      InRange (reg m .rcx) scaledBytes p ∨
      InRange (stackBelow m eqKernelScaledStack) eqKernelScaledStack p) ∧
    Saved m m'

end

end NativeRustcVmX64
