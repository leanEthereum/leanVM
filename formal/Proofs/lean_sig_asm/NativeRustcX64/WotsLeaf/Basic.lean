module

public import Bridge.NativeRustcX64.Code.Common.Finalize.Names
public import Bridge.NativeRustcX64.Code.Common.KeccakF.Names
public import Bridge.NativeRustcX64.Code.Common.Memcpy.Names
public import Bridge.NativeRustcX64.Code.Common.Memset.Names
public import Bridge.NativeRustcX64.Code.Common.Update.Names
public import Bridge.NativeRustcX64.Code.Common.Hash.Names
public import Bridge.NativeRustcX64.Rodata.Names

public import NativeRustcX64.Spec.WotsLeaf
public import NativeRustcX64.Callees
public import Bridge.NativeRustcX64.Code.Sphincs.WotsLeaf

/-!
# `wots_leaf` on x86-64: its frame and its invariant

The prologue pushes RBP, R15, R14, R13, R12, RBX (48 bytes below the return address at `RSP₀`) and
allocates 2360 more: RSP stays `base = RSP₀ - 2408` (`frameSize`), the saved registers are at
`base + 2360`, the return address at `base + 2408`. A call pushes its return address at
`base - 8`; the callees use `finalizeStack` bytes below it at most (`wotsLeafStack`). The
executor's frame: region 0 the frame with the return address (`frameRegion` bytes from `base`, RSP
`ptr 0 0`), region 1 the 16 bytes below it. Offsets from `base` (`r.off`), the assembly's `N(%rsp)`:

- `7`: the key's layer; `8 .. 48`: the 40 digits; `48 .. 352`: the digits' spills; `80`: the key's
  address; `88`: a chain's next position; `104`: the chain; `112 .. 132`: a chain's value; `136`: 5
  times the chain; `144`, `152`, `160`: the key's leaf (`BE32`), tree (`BE64`) and layer; `168`: the
  chain (`BE32`); `180`: the leaf (`BE32`); `184`: the output's address; `192`: `PK.seed`'s address;
  `202 .. 224`: a step's address; `224`: the tree (`BE64`); `352`: the signature's address.
- `360 .. 496`: the final block of an inlined `finalize`; `496 .. 516`: a step's value; `528 ..
  872`: a hasher (state `528`, buffer `728`, `buf_len` `864`); `1328 .. 1528`: the inlined
  `finalize`'s state; `1528 .. 1560`: the leaf's hash.
- `1560 ..`: the encoding's input (66 bytes), then the digits (40), then the chain ends
  (`40 * 20` bytes).
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustc LeanVM.Protocol.KeccakHash

@[expose] public section

/-- The frame: the 48 bytes of pushed registers and 2360. -/
def frameSize : Nat := 48 + 2360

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
def seed : List UInt8 := bytesOf r.m0.dmem r.seedPtr 20
/-- The key. -/
def key : Sphincs.OtsKey := keyOfMem r.m0.dmem r.keyPtr
/-- The message. -/
def msg : List UInt8 := bytesOf r.m0.dmem r.msgPtr 20
/-- The counter. -/
def counter : UInt32 := UInt32.ofNat (reg r.m0 .r8).toNat
/-- The signature's digests. -/
def sig : List (List UInt8) := digestsOfMem r.m0.dmem r.sigPtr 40

/-- **The precondition**. -/
def Pre [Kraken.Labels] : Prop := WotsLeafPre r.m0

/-- **The frame's invariant**: RSP the base, the pushed registers in place, no byte changed
outside the stack area (the return address kept), every mapped byte still mapped. -/
def Frame (m : MachineData) : Prop :=
  rspOf m = r.base ∧ BytesAt m.dmem (r.off 2360) (savedBytes r.m0) ∧
    SameOutside r.m0.dmem m.dmem r.StackArea ∧ Kept r.m0.dmem m.dmem

/-- Register `x` holds `v`. -/
def RegIs (m : MachineData) (x : Reg64) (v : BitVec 64) : Prop := reg m x = v

/-- The frame's 8 bytes at `off` hold `v`. -/
def WordAt (m : MachineData) (off : Nat) (v : UInt64) : Prop :=
  BytesAt m.dmem (r.off off) (wordBytes v)

end Run

end

end NativeRustcX64.WotsLeafProof
