module

public import NativeRustcVmArm.Code.Vm.HashPair.Names
public import NativeRustcVmArm.Code.Vm.Keccak256WordsOfHashWords.Names
public import NativeRustcVmArm.Code.Vm.KeccakF.Names
public import NativeRustcVmArm.Code.Vm.Names
public import NativeRustcArm.Spec.Keccak
public import NativeRustcVm.Mem
public import NativeVm.Model.Verify

/-!
# The contracts of `keccak.rs`'s functions on AArch64

Each function uses the stack below SP (`<fn>Stack` bytes, its callees' included; `StackOk` in its
precondition) and returns with the callee-saved registers and SP kept, no byte
changed outside its output and that stack (`stackBelow`). Those that permute read the round
constants, 192 bytes at `NativeRustcVmArm.Vm.Symbols.rodata1Label` (`RcAt`). A state, a digest and a slice of `u64` are their
words end to end, little-endian (`NativeRustcVm.WordsAt`). Results are the model's
(`NativeVm.Model`):

- `keccak_f(a)` (X0): the 25 words at `a` become `keccakF1600` of them.
- `keccak256_words::<hash_words's closure>(out, ws)` (X0, X1; rustc specialised it to its only
  caller, `hash_pair`, so `ws` is 8 words): the 4 words at `out` become `hashWords ws`.
- `hash_pair(out, left, right)` (X0, X1, X2): the 4 words at `out` become `hashPair left right`.
-/

namespace NativeRustcVmArm

open NativeRustcArm NativeVm.Model LeanVM.Semantics LeanVM.Parameters

@[expose] public section

/-! ## Stacks -/

/-- The stack `keccak_f` uses: its 400-byte frame (`memcpy` uses none). -/
def keccakFStack : Nat := 400
/-- The stack `keccak256_words::<hash_words's closure>` uses: its 224-byte frame and
`keccak_f`'s. -/
def keccak256WordsStack : Nat := 224 + keccakFStack
/-- The stack `hash_pair` uses: its 80-byte frame and `keccak256_words`'s. -/
def hashPairStack : Nat := 80 + keccak256WordsStack

section
variable [Labels]

/-- The address of the round constants. -/
def rcAddr : BitVec 64 := (label NativeRustcVmArm.Vm.Symbols.rodata1Label).toBitVec

/-- The round constants are at their label, apart from the `n` bytes below SP. -/
def RcAt (m : MachineData) (n : Nat) : Prop :=
  NativeRustcVm.WordsAt m.dmem rcAddr keccakRC ∧ NoWrap rcAddr 192 ∧
    Apart rcAddr 192 (stackBelow m n) n

/-! ## `keccak_f` -/

/-- `keccak_f`'s precondition. -/
def KeccakFPre (m : MachineData) : Prop :=
  let a := m.regs.X0.toBitVec
  StackOk m keccakFStack ∧ RcAt m keccakFStack ∧ Mapped m.dmem a 200 ∧ NoWrap a 200 ∧
    Apart a 200 (stackBelow m keccakFStack) keccakFStack ∧ Apart a 200 rcAddr 192

/-- `keccak_f`'s postcondition. -/
def KeccakFPost (m m' : MachineData) : Prop :=
  let a := m.regs.X0.toBitVec
  (∀ A : KeccakState, NativeRustcVm.WordsAt m.dmem a A.toList →
      NativeRustcVm.WordsAt m'.dmem a (keccakF1600 A).toList) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange a 200 p ∨
      InRange (stackBelow m keccakFStack) keccakFStack p) ∧ Saved m m'

/-! ## `keccak256_words` -/

/-- `keccak256_words::<hash_words's closure>`'s precondition: the 8 words at `ws`. -/
def Keccak256WordsHashPre (m : MachineData) : Prop :=
  let out := m.regs.X0.toBitVec; let ws := m.regs.X1.toBitVec
  StackOk m keccak256WordsStack ∧ RcAt m keccak256WordsStack ∧
    Mapped m.dmem ws 64 ∧ NoWrap ws 64 ∧ Mapped m.dmem out 32 ∧ NoWrap out 32 ∧
    Apart ws 64 (stackBelow m keccak256WordsStack) keccak256WordsStack ∧
    Apart out 32 (stackBelow m keccak256WordsStack) keccak256WordsStack ∧ Apart out 32 rcAddr 192

/-- `keccak256_words::<hash_words's closure>`'s postcondition. -/
def Keccak256WordsHashPost (m m' : MachineData) : Prop :=
  let out := m.regs.X0.toBitVec; let ws := m.regs.X1.toBitVec
  (∀ w : List UInt64, w.length = 8 → NativeRustcVm.WordsAt m.dmem ws w →
      NativeRustcVm.WordsAt m'.dmem out (hashWords w.toArray).toList) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange out 32 p ∨
      InRange (stackBelow m keccak256WordsStack) keccak256WordsStack p) ∧ Saved m m'

/-! ## `hash_pair` -/

/-- `hash_pair`'s precondition. -/
def HashPairPre (m : MachineData) : Prop :=
  let out := m.regs.X0.toBitVec; let l := m.regs.X1.toBitVec; let r := m.regs.X2.toBitVec
  StackOk m hashPairStack ∧ RcAt m hashPairStack ∧
    Mapped m.dmem l 32 ∧ NoWrap l 32 ∧ Mapped m.dmem r 32 ∧ NoWrap r 32 ∧
    Mapped m.dmem out 32 ∧ NoWrap out 32 ∧
    Apart l 32 (stackBelow m hashPairStack) hashPairStack ∧
    Apart r 32 (stackBelow m hashPairStack) hashPairStack ∧
    Apart out 32 (stackBelow m hashPairStack) hashPairStack ∧ Apart out 32 rcAddr 192

/-- `hash_pair`'s postcondition. -/
def HashPairPost (m m' : MachineData) : Prop :=
  let out := m.regs.X0.toBitVec; let l := m.regs.X1.toBitVec; let r := m.regs.X2.toBitVec
  (∀ L R : LeanVM.Protocol.Digest256, NativeRustcVm.WordsAt m.dmem l L.toList →
      NativeRustcVm.WordsAt m.dmem r R.toList →
      NativeRustcVm.WordsAt m'.dmem out (hashPair L R).toList) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange out 32 p ∨
      InRange (stackBelow m hashPairStack) hashPairStack p) ∧ Saved m m'

end

end

end NativeRustcVmArm
