module

public import Bridge.NativeRustcVmArm.Code.Vm.BitLength.Names
public import Bridge.NativeRustcVmArm.Code.Vm.Clmul.Names
public import Bridge.NativeRustcVmArm.Code.Vm.EWMul.Names
public import Bridge.NativeRustcVmArm.Code.Vm.EWSqIter.Names
public import Bridge.NativeRustcVmArm.Code.Vm.EWSquare.Names
public import Bridge.NativeRustcVmArm.Code.Vm.FieldKsquare.Names
public import Bridge.NativeRustcVmArm.Code.Vm.Kinv.Names
public import Bridge.NativeRustcVmArm.Code.Vm.KinvSq.Names
public import Bridge.NativeRustcVmArm.Code.Vm.Kmul.Names
public import Bridge.NativeRustcVmArm.Code.Vm.Kpow.Names
public import NativeRustcArm.Spec.Keccak
public import NativeVm.Model.Field
public import NativeRustcVm.Mem
public import NativeRustcVm.Field.Rust
public import Spec.Verifier.Multilinear

/-!
# The contracts of `field.rs`'s functions on AArch64

Each function uses the stack below SP (`<fn>Stack` bytes, callees included), keeps SP and the
callee-saved registers, and changes only its stack and the indicated outputs. Its result is the
model's (`NativeVm.Model`):

- `kmul(a, b)` (X0, X1): `Model.kmul a b` in X0.
- `ksquare(a)` (X0): `Model.ksquare a` in X0.
- `clmul(a, b)` (X0, X1): the low and high carry-less product in X0, X1.
- `EW::mul(out, x, y)` (X0, X1, X2): writes `Model.EW.mul x y` to `out`.
- `EW::square(out, x)` (X0, X1): writes `Model.EW.square x` to `out`.
- `kinv::sq(v, n)` (X0, W1, `n ≠ 0`): `v` squared `n` times (`kmul v v`) in X0.
- `kinv(a)` (X0): `Model.kinv a` in X0.
- `kpow(n)` (X0; rustc specialised `kpow(a, n)` to its only base, `2`): `Model.gpowK n` in X0.
- `EW::sq_iter(out, k, x)` (X0, X1, X2): squares `x` in place `k` times, then copies it to `out`.
- `bit_length(v)` (X0): the bit length of `v` (`LeanVM.bitLength`, `0` at `0`) in X0.
-/

namespace NativeRustcVmArm

open NativeRustcArm NativeVm.Model
open NativeRustcVm (EWAt)

@[expose] public section

/-! ## Symbols -/


/-! ## Stacks -/

/-- The stack `kmul` uses: its 112-byte frame. -/
def kmulStack : Nat := 112
/-- `ksquare` uses no stack. -/
def ksquareStack : Nat := 0
/-- The software carry-less product's frame. -/
def clmulStack : Nat := 128
/-- The stack budget for `EW::mul`, including the calls to `clmul`. -/
def ewMulStack : Nat := 592
/-- The stack `EW::square` uses: its 32-byte frame and `ksquare`'s. -/
def ewSquareStack : Nat := 32 + ksquareStack
/-- The stack `kinv::sq` uses: its 16-byte frame and `ksquare`'s. -/
def kinvSqStack : Nat := 16 + ksquareStack
/-- The stack `kinv` uses: its 32-byte frame and its callees' (`kinv::sq`'s or `kmul`'s, the
larger). -/
def kinvStack : Nat := 32 + max kinvSqStack kmulStack
/-- The stack `kpow` uses: its 32-byte frame and `kmul`'s (or `ksquare`'s). -/
def kpowStack : Nat := 32 + max kmulStack ksquareStack
/-- The stack `EW::sq_iter` uses: its 64-byte frame and `EW::square`'s. -/
def ewSqIterStack : Nat := 64 + ewSquareStack
/-- `bit_length` uses no stack. -/
def bitLengthStack : Nat := 0

/-! ## Values -/

/-- `v` squared `n` times in `K`. -/
def ksqIter (n : Nat) (v : UInt64) : UInt64 := Nat.repeat (fun v ↦ kmul v v) n v

/-- `kinv::sq`'s count: W1. -/
def kinvSqCount (m : MachineData) : Nat := m.regs.X1.toNat % 2 ^ 32

/-- The `n` bytes from `a` are data memory and do not wrap around. -/
def Readable (m : MachineData) (a : BitVec 64) (n : Nat) : Prop :=
  Mapped m.dmem a n ∧ NoWrap a n

/-- The `n` bytes from `a` are apart from the `s` bytes of stack below SP. -/
def OffStack (m : MachineData) (a : BitVec 64) (n s : Nat) : Prop :=
  Apart a n (stackBelow m s) s

/-- Memory changes only in the `s` bytes below SP and the `n` bytes from `a`. -/
def Changes (m m' : MachineData) (s : Nat) (a : BitVec 64) (n : Nat) : Prop :=
  SameOutside m.dmem m'.dmem (fun p ↦ InRange a n p ∨ InRange (stackBelow m s) s p)

/-! ## Contracts -/

/-- `kmul`'s precondition. -/
def KmulPre (m : MachineData) : Prop := StackOk m kmulStack

/-- `kmul`'s postcondition. -/
def KmulPost (m m' : MachineData) : Prop :=
  m'.regs.X0 = kmul m.regs.X0 m.regs.X1 ∧
    SameOutside m.dmem m'.dmem (InRange (stackBelow m kmulStack) kmulStack) ∧ Saved m m'

/-- `ksquare`'s precondition. -/
def KsquarePre (m : MachineData) : Prop := StackOk m ksquareStack

/-- `ksquare`'s postcondition. -/
def KsquarePost (m m' : MachineData) : Prop :=
  m'.regs.X0 = ksquare m.regs.X0 ∧
    SameOutside m.dmem m'.dmem (InRange (stackBelow m ksquareStack) ksquareStack) ∧ Saved m m'

/-- `clmul`'s precondition. -/
def ClmulPre (m : MachineData) : Prop := StackOk m clmulStack

/-- `clmul` returns the low and high words of the carry-less product. -/
def ClmulPost (m m' : MachineData) : Prop :=
  let r := NativeRustcVm.Field.clmul m.regs.X0.toBitVec m.regs.X1.toBitVec
  m'.regs.X0.toBitVec = r.1 ∧ m'.regs.X1.toBitVec = r.2 ∧
    SameOutside m.dmem m'.dmem (InRange (stackBelow m clmulStack) clmulStack) ∧ Saved m m'

/-- `EW::square`'s input and output are valid extension words, apart from the stack. -/
def EWSquarePre (m : MachineData) : Prop :=
  StackOk m ewSquareStack ∧
    Readable m m.regs.X0.toBitVec 24 ∧ OffStack m m.regs.X0.toBitVec 24 ewSquareStack ∧
    Readable m m.regs.X1.toBitVec 24 ∧ OffStack m m.regs.X1.toBitVec 24 ewSquareStack

/-- `EW::square` reads all of its input before writing the result. -/
def EWSquarePost (m m' : MachineData) : Prop :=
  (∀ a, EWAt m.dmem m.regs.X1.toBitVec a → EWAt m'.dmem m.regs.X0.toBitVec a.square) ∧
    Changes m m' ewSquareStack m.regs.X0.toBitVec 24 ∧ Saved m m'

/-- `EW::mul`'s arguments and return slot are valid extension words apart from the stack. -/
def EWMulPre (m : MachineData) : Prop :=
  StackOk m ewMulStack ∧
    Readable m m.regs.X0.toBitVec 24 ∧ OffStack m m.regs.X0.toBitVec 24 ewMulStack ∧
    Readable m m.regs.X1.toBitVec 24 ∧ OffStack m m.regs.X1.toBitVec 24 ewMulStack ∧
    Readable m m.regs.X2.toBitVec 24 ∧ OffStack m m.regs.X2.toBitVec 24 ewMulStack

/-- `EW::mul` reads both inputs before writing the result. -/
def EWMulPost (m m' : MachineData) : Prop :=
  (∀ a b, EWAt m.dmem m.regs.X1.toBitVec a → EWAt m.dmem m.regs.X2.toBitVec b →
    EWAt m'.dmem m.regs.X0.toBitVec (a * b)) ∧
    Changes m m' ewMulStack m.regs.X0.toBitVec 24 ∧ Saved m m'

/-- `kinv::sq`'s precondition: a nonzero count. -/
def KinvSqPre (m : MachineData) : Prop := StackOk m kinvSqStack ∧ kinvSqCount m ≠ 0

/-- `kinv::sq`'s postcondition. -/
def KinvSqPost (m m' : MachineData) : Prop :=
  m'.regs.X0 = ksqIter (kinvSqCount m) m.regs.X0 ∧
    SameOutside m.dmem m'.dmem (InRange (stackBelow m kinvSqStack) kinvSqStack) ∧ Saved m m'

/-- `kinv`'s precondition. -/
def KinvPre (m : MachineData) : Prop := StackOk m kinvStack

/-- `kinv`'s postcondition. -/
def KinvPost (m m' : MachineData) : Prop :=
  m'.regs.X0 = kinv m.regs.X0 ∧
    SameOutside m.dmem m'.dmem (InRange (stackBelow m kinvStack) kinvStack) ∧ Saved m m'

/-- `kpow`'s precondition. -/
def KpowPre (m : MachineData) : Prop := StackOk m kpowStack

/-- `kpow`'s postcondition: `2 ^ n`. -/
def KpowPost (m m' : MachineData) : Prop :=
  m'.regs.X0 = gpowK m.regs.X0.toNat ∧
    SameOutside m.dmem m'.dmem (InRange (stackBelow m kpowStack) kpowStack) ∧ Saved m m'

/-- `EW::sq_iter`'s return slot and mutable argument are apart from the stack. -/
def EWSqIterPre (m : MachineData) : Prop :=
  StackOk m ewSqIterStack ∧
    Readable m m.regs.X0.toBitVec 24 ∧ OffStack m m.regs.X0.toBitVec 24 ewSqIterStack ∧
    Readable m m.regs.X2.toBitVec 24 ∧ OffStack m m.regs.X2.toBitVec 24 ewSqIterStack

/-- `EW::sq_iter` updates its argument and copies the result to the return slot. -/
def EWSqIterPost (m m' : MachineData) : Prop :=
  (∀ a, EWAt m.dmem m.regs.X2.toBitVec a →
    EWAt m'.dmem m.regs.X0.toBitVec (EW.sqIter m.regs.X1.toNat a)) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange m.regs.X0.toBitVec 24 p ∨
      InRange m.regs.X2.toBitVec 24 p ∨
      InRange (stackBelow m ewSqIterStack) ewSqIterStack p) ∧ Saved m m'

/-- `bit_length`'s precondition. -/
def BitLengthPre (_ : MachineData) : Prop := True

/-- `bit_length`'s postcondition. -/
def BitLengthPost (m m' : MachineData) : Prop :=
  m'.regs.X0.toNat = LeanVM.bitLength m.regs.X0.toNat ∧
    SameOutside m.dmem m'.dmem (InRange (stackBelow m bitLengthStack) bitLengthStack) ∧ Saved m m'

end

end NativeRustcVmArm
