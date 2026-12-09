module

public import NativeRustcX64.Code.Common.Finalize.Names
public import NativeRustcX64.Code.Common.KeccakF.Names
public import NativeRustcX64.Code.Common.Memcpy.Names
public import NativeRustcX64.Code.Common.Memset.Names
public import NativeRustcX64.Code.Common.Update.Names
public import NativeRustcX64.Code.Common.Hash.Names
public import NativeRustcX64.Rodata.Names

public import NativeRustcX64.Spec.WotsLeaf
public import NativeRustcX64.Callees
public import NativeRustcX64.Code.Sphincs.WotsLeaf

/-!
# `wots_leaf` on x86-64: its frame and its invariant

The prologue pushes RBP, R15, R14, R13, R12, RBX (48 bytes below the return address at `RSP₀`) and
allocates 3640 more: RSP stays `base = RSP₀ - 3688` (`frameSize`), the saved registers are at
`base + 3640`, the return address at `base + 3688`. A call pushes its return address at
`base - 8`; the callees use `finalizeStack` bytes below it at most (`wotsLeafStack`). The
executor's frame: region 0 the frame with the return address (`frameRegion` bytes from `base`, RSP
`ptr 0 0`), region 1 the 16 bytes below it. Offsets from `base` (`r.off`), the assembly's `N(%rsp)`:

- `7`: the key's layer; `8 .. 80`: the 72 digits; `80 .. 640`: the digits' spills; `112`: the key's
  address; `120`: a chain's next position; `136 .. 154`: a chain's value; `160`: the chain; `168`: 9
  times it; `176`, `184`, `192`: the key's leaf (`BE32`), tree (`BE64`) and layer; `200`: the chain
  (`BE32`); `212`: the leaf (`BE32`); `216`: the output's address; `224`: `PK.seed`'s address;
  `234 .. 256`: a step's address; `256`: the tree (`BE64`); `640`: the signature's address.
- `648 .. 784`: the final block of an inlined `finalize`; `784 .. 802`: a step's value;
  `816 .. 1016`: the inlined `finalize`'s state; `1016 .. 1048`: the leaf's hash.
- `1048 .. 1392`: a hasher (state `1048`, buffer `1248`, `buf_len` `1384`); `2344 ..`: the
  encoding's input (62 bytes), then the digits (72), then the chain ends (`72 * 18` bytes).
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustc LeanVM.Protocol.KeccakHash

@[expose] public section

/-- The frame: the 48 bytes of pushed registers and 3640. -/
def frameSize : Nat := 48 + 3640

/-- The executor's frame region: the frame and the return address above it. -/
def frameRegion : Nat := frameSize + 8

/-- The bytes the prologue pushes, from the lowest: RBX, R12, R13, R14, R15, RBP. -/
def savedBytes (m : MachineData) : List UInt8 :=
  Native.Keccak.wordsBytes
    ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].map fun x ↦ UInt64.ofBitVec (reg m x))

/-- A run of `wots_leaf`: the machine at its entry and the function's placement offset. -/
structure Run where
  m0 : MachineData
  k : Nat

namespace Run

variable (r : Run)

/-- The frame's base, RSP inside the function. -/
def base : BitVec 64 := rspOf r.m0 - BitVec.ofNat 64 frameSize

/-- The frame's byte `off`, the assembly's `off(%rsp)`. -/
def off (off : Nat) : BitVec 64 := r.base + BitVec.ofNat 64 off

/-- The stack area: the bytes below the return address the function and its callees use. -/
def StackArea : BitVec 64 → Prop := InRange (stackBelow r.m0 wotsLeafStack) wotsLeafStack

/-- The output's address (`rdi`). -/
def outPtr : BitVec 64 := reg r.m0 .rdi
/-- `PK.seed`'s address (`rsi`). -/
def seedPtr : BitVec 64 := reg r.m0 .rsi
/-- The key's address (`rdx`). -/
def keyPtr : BitVec 64 := reg r.m0 .rdx
/-- The message's address (`rcx`). -/
def msgPtr : BitVec 64 := reg r.m0 .rcx
/-- The signature's address (`r9`). -/
def sigPtr : BitVec 64 := reg r.m0 .r9

/-- `PK.seed`. -/
def seed : List UInt8 := bytesOf r.m0.dmem r.seedPtr 18
/-- The key. -/
def key : Sphincs.OtsKey := keyOfMem r.m0.dmem r.keyPtr
/-- The message. -/
def msg : List UInt8 := bytesOf r.m0.dmem r.msgPtr 18
/-- The counter. -/
def counter : UInt32 := UInt32.ofNat (reg r.m0 .r8).toNat
/-- The signature's digests. -/
def sig : List (List UInt8) := digestsOfMem r.m0.dmem r.sigPtr 72

/-- **The precondition**. -/
def Pre [Labels] : Prop := WotsLeafPre r.m0

/-- **The frame's invariant**: RSP the base, the pushed registers in place, no byte changed
outside the stack area (the return address kept), every mapped byte still mapped. -/
def Frame (m : MachineData) : Prop :=
  rspOf m = r.base ∧ BytesAt m.dmem (r.off 3640) (savedBytes r.m0) ∧
    SameOutside r.m0.dmem m.dmem r.StackArea ∧ Kept r.m0.dmem m.dmem

/-- Register `x` holds `v`. -/
def RegIs (m : MachineData) (x : Reg64) (v : BitVec 64) : Prop := reg m x = v

/-- The frame's 8 bytes at `off` hold `v`. -/
def WordAt (m : MachineData) (off : Nat) (v : UInt64) : Prop :=
  BytesAt m.dmem (r.off off) (wordBytes v)

end Run

end

end NativeRustcX64.WotsLeafProof
