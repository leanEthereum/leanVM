module

public import NativeRustcX64.Spec.Keccak
public import Bridge.Elf.X64.Spec.Got
public import NativeRustcVmX64.Rodata.Keccak
public import NativeVm.Model.Verify
public import Bridge.NativeRustcVmX64.Code.Vm.HashPair.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Keccak256WordsOfHashWords.Names
public import Bridge.NativeRustcVmX64.Code.Vm.KeccakF.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Names

/-!
# The contracts of `keccak.rs`'s functions on x86-64

The AArch64 contracts (`NativeRustcVmArm.Spec.Keccak`) with the System V registers: arguments in
RDI, RSI, RDX, RCX, R8, the result in RAX. Each function uses the stack below RSP (`<fn>Stack`
bytes: its pushes, its frame, its callees' return addresses and stacks; `StackOk` in its
precondition also maps the return address at RSP) and returns
with the callee-saved registers kept (and RSP 8 above, `Spec`), no byte changed outside its output
and that stack (`stackBelow`). Those that permute read the 192 bytes of round constants at `rcAddr`
(`RcAt`, `NativeRustcVmX64/Rodata/Keccak.lean`). A state, a digest and a slice of `u64` are their
words end to end, little-endian (`NativeRustcVm.WordsAt`). The raw indirect calls read ordinary
loader-provided GOT slots (`GotAt`): `memcpy`, for `keccak_f` and its callers. The slots are
disjoint from the stack, output and read-only round constants. Results are the model's
(`NativeVm.Model`):

- `keccak_f(a)` (RDI): the 25 words at `a` become `keccakF1600` of them.
- `keccak256_words::<hash_words's closure>(out, ws)` (RDI, RSI; rustc specialised it to its only
  caller, `hash_pair`, so `ws` is 8 words): the 4 words at `out` become `hashWords ws`.
- `hash_pair(out, left, right)` (RDI, RSI, RDX): the 4 words at `out` become
  `hashPair left right`.
-/

namespace NativeRustcVmX64

open NativeRustcX64 NativeVm.Model LeanVM.Semantics LeanVM.Parameters

@[expose] public section

/-! ## Stacks -/

/-- The stack `keccak_f` uses: 6 pushes, its 424-byte frame and `memcpy`'s return address. -/
def keccakFStack : Nat := 48 + 424 + 8
/-- The stack `keccak256_words::<hash_words's closure>` uses: its push, its 208-byte frame, then
`keccak_f`'s return address and stack. -/
def keccak256WordsStack : Nat := 8 + 208 + 8 + keccakFStack
/-- The stack `hash_pair` uses: its 72-byte frame, then `keccak256_words`'s return address and
stack. -/
def hashPairStack : Nat := 72 + 8 + keccak256WordsStack

section
variable [Kraken.Labels]

/-! ## `keccak_f` -/

/-- `keccak_f`'s precondition. -/
def KeccakFPre (m : MachineData) : Prop :=
  let a := reg m .rdi
  StackOk m keccakFStack ∧ RcAt m keccakFStack ∧ Mapped m.dmem a 200 ∧ NoWrap a 200 ∧
    Apart a 200 (stackBelow m keccakFStack) (keccakFStack + 8) ∧ Apart a 200 rcAddr 192 ∧
    GotAt m keccakFStack [(a, 200), (rcAddr, 192)] ["memcpy"]

/-- `keccak_f`'s postcondition. -/
def KeccakFPost (m m' : MachineData) : Prop :=
  let a := reg m .rdi
  (∀ A : KeccakState, NativeRustcVm.WordsAt m.dmem a A.toList →
      NativeRustcVm.WordsAt m'.dmem a (keccakF1600 A).toList) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange a 200 p ∨
      InRange (stackBelow m keccakFStack) keccakFStack p) ∧ Saved m m'

/-! ## `keccak256_words` -/

/-- `keccak256_words::<hash_words's closure>`'s precondition: the 8 words at `ws`. -/
def Keccak256WordsHashPre (m : MachineData) : Prop :=
  let out := reg m .rdi; let ws := reg m .rsi
  StackOk m keccak256WordsStack ∧ RcAt m keccak256WordsStack ∧
    Mapped m.dmem ws 64 ∧ NoWrap ws 64 ∧ Mapped m.dmem out 32 ∧ NoWrap out 32 ∧
    Apart ws 64 (stackBelow m keccak256WordsStack) (keccak256WordsStack + 8) ∧
    Apart out 32 (stackBelow m keccak256WordsStack) (keccak256WordsStack + 8) ∧
    Apart out 32 rcAddr 192 ∧
    GotAt m keccak256WordsStack [(out, 32), (rcAddr, 192)] ["memcpy"]

/-- `keccak256_words::<hash_words's closure>`'s postcondition. -/
def Keccak256WordsHashPost (m m' : MachineData) : Prop :=
  let out := reg m .rdi; let ws := reg m .rsi
  (∀ w : List UInt64, w.length = 8 → NativeRustcVm.WordsAt m.dmem ws w →
      NativeRustcVm.WordsAt m'.dmem out (hashWords w.toArray).toList) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange out 32 p ∨
      InRange (stackBelow m keccak256WordsStack) keccak256WordsStack p) ∧ Saved m m'

/-! ## `hash_pair` -/

/-- `hash_pair`'s precondition. -/
def HashPairPre (m : MachineData) : Prop :=
  let out := reg m .rdi; let l := reg m .rsi; let r := reg m .rdx
  StackOk m hashPairStack ∧ RcAt m hashPairStack ∧
    Mapped m.dmem l 32 ∧ NoWrap l 32 ∧ Mapped m.dmem r 32 ∧ NoWrap r 32 ∧
    Mapped m.dmem out 32 ∧ NoWrap out 32 ∧
    Apart l 32 (stackBelow m hashPairStack) (hashPairStack + 8) ∧
    Apart r 32 (stackBelow m hashPairStack) (hashPairStack + 8) ∧
    Apart out 32 (stackBelow m hashPairStack) (hashPairStack + 8) ∧ Apart out 32 rcAddr 192 ∧
    GotAt m hashPairStack [(out, 32), (rcAddr, 192)] ["memcpy"]

/-- `hash_pair`'s postcondition. -/
def HashPairPost (m m' : MachineData) : Prop :=
  let out := reg m .rdi; let l := reg m .rsi; let r := reg m .rdx
  (∀ L R : LeanVM.Protocol.Digest256, NativeRustcVm.WordsAt m.dmem l L.toList →
      NativeRustcVm.WordsAt m.dmem r R.toList →
      NativeRustcVm.WordsAt m'.dmem out (hashPair L R).toList) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange out 32 p ∨
      InRange (stackBelow m hashPairStack) hashPairStack p) ∧ Saved m m'

end

end

end NativeRustcVmX64
