module

public import NativeRustcX64.Code.Common.Finalize.Names
public import NativeRustcX64.Code.Common.KeccakF.Names
public import NativeRustcX64.Code.Common.Memcpy.Names
public import NativeRustcX64.Code.Common.Memset.Names
public import NativeRustcX64.Code.Common.Update.Names
public import NativeRustcX64.Rodata.Names

public import NativeRustcX64.Spec.Keccak
public import NativeRustcX64.Spec.WotsLeaf
public import NativeRustcX64.Spec.TreeFold
public import NativeRustcX64.Callees
public import NativeRustcX64.SphincsVerify.Image
public import NativeRustcX64.Code.Sphincs.SphincsVerify

/-!
# `sphincs_verify` on x86-64: its run, its frame

The machine code of `rustc/sphincs.rs`'s `sphincs_verify` (blocks `b0` to `b117` of
`NativeRustcX64.Sphincs.SphincsVerify`, raw assembly `rustc/asm/signatures-x86_64.s`). It parses
the signature into rustc's layout in its frame, hashes the message (`H_msg`: two Keccak-256 calls
through `Hasher::update` and `Hasher::finalize`), extracts the digest's fields, recovers the FORS
key (28 trees of 10 levels, the hashing inlined with `keccak_f` calls), then calls `wots_leaf` and
`tree_fold` for each of the three layers and compares the last root with `PK.root`. It calls
`memcpy`, `memset`, `Hasher::update`, `Hasher::finalize`, `keccak_f`, `wots_leaf` and `tree_fold`.

## The frame

The prologue pushes RBP, R15, R14, R13, R12, RBX (48 bytes) and allocates `6 · 4096 + 1160` more:
RSP stays `base = RSP₀ - 25784` (`frameSize`), the saved registers are at `base + 25736`
(`savedBytes`: RBX, R12, R13, R14, R15, RBP), the return address at `base + 25784`. A call pushes
its return address at `base - 8`; the deepest callee, `wots_leaf`, uses `wotsLeafStack` bytes
below it (`sphincsStack`, 30160 bytes below `RSP₀`). The executor's frame: region 0 the frame with
the return address (`frameRegion` bytes from `base`, RSP `ptr 0 0`), region 1 the 16 bytes below
it (the slots `call` writes, aliased as `ptr 0 (-8)` and `ptr 0 (-16)`). Offsets from `base`
(`r.off`), the assembly's `N(%rsp)`:

- `8`: the message pointer, later scratch; `16 .. 52`: the public key (`PK.seed` at `16`, `PK.root`
  at `34`); `56`, `64`: spills (the layers' counters in the parse); `72 .. 104`: the FORS key's
  digest, then each layer's root (18 bytes at `72`); `104 .. 124`: the inlined absorptions'
  spills.
- `132`: the key pair's word (`be32`), `136`, `144`, `152`, `160`: the index's words (`Spills`),
  `168`: the tree's word (`be64`), `176`, `184`, `192`, `200`: a FORS tree's spills.
- `208 .. 676`: the three paths while parsing. `680`: the address (22 bytes) of a hash, then the
  `OtsKey` of a layer (layer byte at `680`, tree at `688`, leaf at `696`); `680 .. 712`: the first
  `H_msg` digest, `1976 .. 2008`: the second, then the leaf `tree_fold` reads (`1976`).
- `3272`: hasher A (344 bytes, buffer at `3472`, `buf_len` at `3608`), also the `H_msg` input,
  the FORS leaves (28 words, `3272`), and the output of `wots_leaf` (91 bytes) and `tree_fold`.
- `8816`: a FORS leaf. `10112`: the index (word), `10120`: the FORS leaves (28 words); also
  1296-byte copies while parsing. `11408 .. 11912`: the 28 FORS roots (18 bytes each).
  `13208`: a node's two children.
- `14508 .. 24438`: the parsed signature (`sigImage`: the openings at `14508 + 198 c`, layer `l`'s
  chain values at `20052 + 1300 l`, its counter at `21348 + 1300 l`, the paths at `23952`, the
  randomizer at `24420`). `24440`: a scratch node.
- `25736`: the saved registers, `25784`: the return address.

The regions (`Spec.lean`): the parse `b0 .. b33`, the digest `b34 .. b43`, the FORS recovery
`b44 .. b85`, the layers and the final comparison `b86 .. b117`.
-/

namespace NativeRustcX64.SphincsVerifyProof

open NativeRustc NativeRustc.Keccak NativeRustc.Sphincs LeanVM.Protocol.KeccakHash Native.Keccak

@[expose] public section

/-! ## The frame -/

/-- The frame: the 48 bytes of pushed registers and `6 · 4096 + 1160`. -/
def frameSize : Nat := 48 + 6 * 4096 + 1160

/-- The executor's frame region: the frame and the return address above it. -/
def frameRegion : Nat := frameSize + 8

/-- The stack `sphincs_verify` uses below its return address: its frame, a callee's return
address and the deepest callee's stack (`wots_leaf`). -/
def sphincsStack : Nat := frameSize + 8 + wotsLeafStack

/-- The bytes the prologue pushes, from the lowest: RBX, R12, R13, R14, R15, RBP. -/
def savedBytes (m : MachineData) : List UInt8 :=
  wordsBytes ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].map fun x ↦ UInt64.ofBitVec (reg m x))

/-- The label of the byte `1` in rodata, the second `H_msg` call's input. -/
def oneLabel : String := ".Lanon.cb197ab33080babb539ef87787977ec7.6"

/-! ## A run -/

/-- A run of `sphincs_verify`: the machine at its entry, the raw key, message and signature bytes,
and the function's placement offset. -/
structure Run where
  m0 : MachineData
  pkB : List UInt8
  msgB : List UInt8
  sigB : List UInt8
  hpk : pkB.length = 36
  hmsg : msgB.length = 36
  hsig : sigB.length = 9930
  k : Nat

namespace Run

variable (r : Run)

/-- The frame's base, RSP inside the function. -/
def base : BitVec 64 := rspOf r.m0 - BitVec.ofNat 64 frameSize

/-- The frame's byte `off`, the assembly's `off(%rsp)`. -/
def off (off : Nat) : BitVec 64 := r.base + BitVec.ofNat 64 off

/-- The stack area: the bytes below the return address the function and its callees use. -/
def StackArea : BitVec 64 → Prop := InRange (stackBelow r.m0 sphincsStack) sphincsStack

/-- The public key's address (`rdi`). -/
def pkPtr : BitVec 64 := reg r.m0 .rdi
/-- The message's address (`rsi`). -/
def msgPtr : BitVec 64 := reg r.m0 .rsi
/-- The signature's address (`rdx`). -/
def sigPtr : BitVec 64 := reg r.m0 .rdx

/-- The public key. -/
def pk : PublicKey := PublicKey.fromBytes r.pkB
/-- The signature, parsed. -/
def sig : Signature := Signature.fromBytes r.sigB
/-- `PK.seed`. -/
def seed : List UInt8 := r.pk.pkSeed
/-- The message digest's fields. -/
def digest : UInt64 × List Nat := messageDigest r.pk r.sig.randomizer r.msgB
/-- The index. -/
def idx : UInt64 := r.digest.1
/-- The FORS leaves. -/
def leaves : List Nat := r.digest.2
/-- Layer `l`'s key. -/
def key (l : Nat) : OtsKey := OtsKey.ofIndex l r.idx

/-- The FORS key, the first layer's message. -/
def forsPk : List UInt8 := forsRecover r.seed r.idx r.leaves r.sig.fors

/-- What verification returns from the layers `l` on, with the message `s`. -/
def resultFrom (l : Nat) (s : List UInt8) : Bool :=
  (layersFrom r.seed r.idx r.sig (List.range' l (3 - l)) s).any (· == r.pk.root)

/-! ## The run's facts -/

/-- **The precondition**: the stack, round constants, the byte `1`, key/message/signature
buffers, and the two loader-provided GOT slots, separated from writable memory. -/
def Pre [Labels] : Prop :=
  StackOk r.m0 sphincsStack ∧ RcAt r.m0 sphincsStack ∧
    BytesAt r.m0.dmem (label oneLabel).toBitVec [1] ∧ NoWrap (label oneLabel).toBitVec 1 ∧
    Apart (label oneLabel).toBitVec 1 (stackBelow r.m0 sphincsStack) (sphincsStack + 8) ∧
    BytesAt r.m0.dmem r.pkPtr r.pkB ∧ NoWrap r.pkPtr 36 ∧
    Apart r.pkPtr 36 (stackBelow r.m0 sphincsStack) (sphincsStack + 8) ∧
    BytesAt r.m0.dmem r.msgPtr r.msgB ∧ NoWrap r.msgPtr 36 ∧
    Apart r.msgPtr 36 (stackBelow r.m0 sphincsStack) (sphincsStack + 8) ∧
    BytesAt r.m0.dmem r.sigPtr r.sigB ∧ NoWrap r.sigPtr 9930 ∧
    Apart r.sigPtr 9930 (stackBelow r.m0 sphincsStack) (sphincsStack + 8) ∧
    GotAt r.m0 sphincsStack [] ["memcpy", "memset"]

/-- **The frame's invariant**: RSP the base, the pushed registers in place, no byte changed
outside the stack area (the return address kept), every mapped byte still mapped. -/
def Frame (m : MachineData) : Prop :=
  rspOf m = r.base ∧ BytesAt m.dmem (r.off 25736) (savedBytes r.m0) ∧
    SameOutside r.m0.dmem m.dmem r.StackArea ∧ Kept r.m0.dmem m.dmem

/-- Register `x` holds `v`. -/
def RegIs (m : MachineData) (x : Reg64) (v : BitVec 64) : Prop := reg m x = v

/-- The frame's 8 bytes at `off` hold `v`. -/
def WordAt (m : MachineData) (off : Nat) (v : UInt64) : Prop := BytesAt m.dmem (r.off off) (wordBytes v)

/-- The key and the parsed signature in the frame. -/
def Inputs (m : MachineData) : Prop :=
  BytesAt m.dmem (r.off 16) r.pkB ∧ BytesAt m.dmem (r.off 14508) (sigImage r.sig)

/-- **Done**: returned to the caller, RSP 8 above, with `v` in RAX, no byte changed outside the
stack area, its registers and memory kept. -/
def Done (v : Bool) (st : MachineState) : Prop :=
  st.pc = retOf r.m0 ∧ rspOf st.data = rspOf r.m0 + 8#64 ∧
    reg st.data .rax = (if v then 1 else 0) ∧ SameOutside r.m0.dmem st.data.dmem r.StackArea ∧
    Saved r.m0 st.data

end Run

/-- The pc of the function's directive `j`. -/
def Run.pc [Host] (r : Run) (j : Nat) : Int64 := Host.addrOf (r.k + j)

end

end NativeRustcX64.SphincsVerifyProof
