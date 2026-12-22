module

public import NativeRustcX64.Spec.Keccak
public import NativeVm.Model.Field
public import NativeRustcVm.Arrays.Read
public import NativeRustcVm.Field.Rust
public import Spec.Verifier.Multilinear
public import Bridge.NativeRustcVmX64.Code.Vm.BitLength.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Clmul.Names
public import Bridge.NativeRustcVmX64.Code.Vm.EWMul.Names
public import Bridge.NativeRustcVmX64.Code.Vm.EWSqIter.Names
public import Bridge.NativeRustcVmX64.Code.Vm.EWSquare.Names
public import Bridge.NativeRustcVmX64.Code.Vm.FieldKsquare.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Kinv.Names
public import Bridge.NativeRustcVmX64.Code.Vm.KinvSq.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Kmul.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Kpow.Names

/-!
# The contracts of `field.rs`'s functions on x86-64

Each function uses the stack below RSP (`<fn>Stack` bytes: its pushes, its frame, its callees'
return addresses and stacks; `StackOk` in its precondition, which also maps its return address at
RSP) and returns with the callee-saved registers kept (and RSP 8 above, `Spec`).
Word results are returned in registers; extension results are written at the result pointer.

- `kmul(a, b)` (RDI, RSI): `Model.kmul a b` in RAX.
- `ksquare(a)` (RDI): `Model.ksquare a` in RAX.
- `clmul(a, b)` (RDI, RSI): the low and high carry-less product in RAX, RDX.
- `EW::mul(x, y)` and `EW::square(x)`: result pointer in RDI, input pointers in RSI and RDX.
- `kinv::sq(v, n)` (RDI, ESI, `n ≠ 0`): `v` squared `n` times (`kmul v v`) in RAX.
- `kinv(a)` (RDI): `Model.kinv a` in RAX.
- `kpow(n)` (RDI; rustc specialised `kpow(a, n)` to its only base, `2`): `Model.gpowK n` in RAX.
- `EW::sq_iter(k, x)`: result pointer in RDI, count in RSI, mutable copy of `x` at RDX.
- `bit_length(v)` (RDI): the bit length of `v` (`LeanVM.bitLength`, `0` at `0`) in RAX.
-/

namespace NativeRustcVmX64

open NativeRustcX64 NativeVm.Model
open NativeRustcVm (EWAt ewOf)

@[expose] public section

/-! ## Stacks -/

/-- The stack `kmul` uses: its 6 pushes. -/
def kmulStack : Nat := 48
/-- `ksquare` uses no stack. -/
def ksquareStack : Nat := 0
/-- The stack `clmul` uses: seven pushes. -/
def clmulStack : Nat := 56
/-- `EW::mul`'s six pushes, 72 bytes of locals, and `clmul`'s call and frame. -/
def ewMulStack : Nat := 128 + clmulStack
/-- `EW::square`'s five pushes and `ksquare`'s call and frame. -/
def ewSquareStack : Nat := 48 + ksquareStack
/-- The stack `kinv::sq` uses: its push, `ksquare`'s return address and stack. -/
def kinvSqStack : Nat := 16 + ksquareStack
/-- The stack `kinv` uses: its 3 pushes, its callees' return address and stacks (`kinv::sq`'s or
`kmul`'s, the larger). -/
def kinvStack : Nat := 32 + max kinvSqStack kmulStack
/-- The stack `kpow` uses: its 3 pushes, `kmul`'s (or `ksquare`'s) return address and stack. -/
def kpowStack : Nat := 32 + max kmulStack ksquareStack
/-- `EW::sq_iter`'s four pushes, 24-byte local, and `EW::square`'s call and frame. -/
def ewSqIterStack : Nat := 64 + ewSquareStack
/-- `bit_length` uses no stack. -/
def bitLengthStack : Nat := 0

/-! ## Values -/

/-- `v` squared `n` times in `K`. -/
def ksqIter (n : Nat) (v : UInt64) : UInt64 := Nat.repeat (fun v ↦ kmul v v) n v

/-- `kinv::sq`'s count: ESI. -/
def kinvSqCount (m : MachineData) : Nat := (reg m .rsi).toNat % 2 ^ 32

/-! ## Contracts -/

/-- `kmul`'s precondition. -/
def KmulPre (m : MachineData) : Prop := StackOk m kmulStack

/-- `kmul`'s postcondition. -/
def KmulPost (m m' : MachineData) : Prop :=
  reg m' .rax = (kmul (.ofBitVec (reg m .rdi)) (.ofBitVec (reg m .rsi))).toBitVec ∧
    SameOutside m.dmem m'.dmem (InRange (stackBelow m kmulStack) kmulStack) ∧ Saved m m'

/-- `ksquare`'s precondition. -/
def KsquarePre (m : MachineData) : Prop := StackOk m ksquareStack

/-- `ksquare`'s postcondition. -/
def KsquarePost (m m' : MachineData) : Prop :=
  reg m' .rax = (ksquare (.ofBitVec (reg m .rdi))).toBitVec ∧
    SameOutside m.dmem m'.dmem (InRange (stackBelow m ksquareStack) ksquareStack) ∧ Saved m m'

/-- An `EW` input or result, mapped and disjoint from the callee's frame and return address. -/
def EWArgOk (m : MachineData) (p : BitVec 64) (stack : Nat) : Prop :=
  Mapped m.dmem p 24 ∧ NoWrap p 24 ∧ Apart p 24 (stackBelow m stack) (stack + 8)

/-- The portable carry-less product's stack is mapped. -/
def ClmulPre (m : MachineData) : Prop := StackOk m clmulStack

/-- The two words of the portable carry-less product, with just its private stack writable. -/
def ClmulPost (m m' : MachineData) : Prop :=
  reg m' .rax = (NativeRustcVm.Field.clmul (reg m .rdi) (reg m .rsi)).1 ∧
    reg m' .rdx = (NativeRustcVm.Field.clmul (reg m .rdi) (reg m .rsi)).2 ∧
    SameOutside m.dmem m'.dmem (InRange (stackBelow m clmulStack) clmulStack) ∧ Saved m m'

/-- `EW::square`'s result and input may alias: it reads the input before writing. -/
def EWSquarePre (m : MachineData) : Prop :=
  StackOk m ewSquareStack ∧ EWArgOk m (reg m .rdi) ewSquareStack ∧
    EWArgOk m (reg m .rsi) ewSquareStack

/-- `EW::square`'s postcondition. -/
def EWSquarePost (m m' : MachineData) : Prop :=
  EWAt m'.dmem (reg m .rdi) (ewOf m.dmem (reg m .rsi)).square ∧
    SameOutside m.dmem m'.dmem
      (fun p ↦ InRange (reg m .rdi) 24 p ∨ InRange (stackBelow m ewSquareStack) ewSquareStack p) ∧
    Saved m m'

/-- `EW::mul` reads both inputs before writing, so all three pointers may alias. -/
def EWMulPre (m : MachineData) : Prop :=
  StackOk m ewMulStack ∧ EWArgOk m (reg m .rdi) ewMulStack ∧
    EWArgOk m (reg m .rsi) ewMulStack ∧ EWArgOk m (reg m .rdx) ewMulStack

/-- `EW::mul`'s postcondition. -/
def EWMulPost (m m' : MachineData) : Prop :=
  EWAt m'.dmem (reg m .rdi) ((ewOf m.dmem (reg m .rsi)).mul (ewOf m.dmem (reg m .rdx))) ∧
    SameOutside m.dmem m'.dmem
      (fun p ↦ InRange (reg m .rdi) 24 p ∨ InRange (stackBelow m ewMulStack) ewMulStack p) ∧
    Saved m m'

/-- `kinv::sq`'s precondition: a nonzero count. -/
def KinvSqPre (m : MachineData) : Prop := StackOk m kinvSqStack ∧ kinvSqCount m ≠ 0

/-- `kinv::sq`'s postcondition. -/
def KinvSqPost (m m' : MachineData) : Prop :=
  reg m' .rax = (ksqIter (kinvSqCount m) (.ofBitVec (reg m .rdi))).toBitVec ∧
    SameOutside m.dmem m'.dmem (InRange (stackBelow m kinvSqStack) kinvSqStack) ∧ Saved m m'

/-- `kinv`'s precondition. -/
def KinvPre (m : MachineData) : Prop := StackOk m kinvStack

/-- `kinv`'s postcondition. -/
def KinvPost (m m' : MachineData) : Prop :=
  reg m' .rax = (kinv (.ofBitVec (reg m .rdi))).toBitVec ∧
    SameOutside m.dmem m'.dmem (InRange (stackBelow m kinvStack) kinvStack) ∧ Saved m m'

/-- `kpow`'s precondition. -/
def KpowPre (m : MachineData) : Prop := StackOk m kpowStack

/-- `kpow`'s postcondition: `2 ^ n`. -/
def KpowPost (m m' : MachineData) : Prop :=
  reg m' .rax = (gpowK (reg m .rdi).toNat).toBitVec ∧
    SameOutside m.dmem m'.dmem (InRange (stackBelow m kpowStack) kpowStack) ∧ Saved m m'

/-- `EW::sq_iter` writes the iterative result back to its mutable input before copying it out. -/
def EWSqIterPre (m : MachineData) : Prop :=
  StackOk m ewSqIterStack ∧ EWArgOk m (reg m .rdi) ewSqIterStack ∧
    EWArgOk m (reg m .rdx) ewSqIterStack ∧ Apart (reg m .rdi) 24 (reg m .rdx) 24

/-- The result and the mutable input contain the iterated square. -/
def EWSqIterPost (m m' : MachineData) : Prop :=
  let x := EW.sqIter (reg m .rsi).toNat (ewOf m.dmem (reg m .rdx))
  EWAt m'.dmem (reg m .rdi) x ∧ EWAt m'.dmem (reg m .rdx) x ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange (reg m .rdi) 24 p ∨ InRange (reg m .rdx) 24 p ∨
      InRange (stackBelow m ewSqIterStack) ewSqIterStack p) ∧ Saved m m'

/-- `bit_length`'s precondition: its return address mapped. -/
def BitLengthPre (m : MachineData) : Prop := StackOk m bitLengthStack

/-- `bit_length`'s postcondition. -/
def BitLengthPost (m m' : MachineData) : Prop :=
  (reg m' .rax).toNat = LeanVM.bitLength (reg m .rdi).toNat ∧
    SameOutside m.dmem m'.dmem (InRange (stackBelow m bitLengthStack) bitLengthStack) ∧ Saved m m'

end

end NativeRustcVmX64
