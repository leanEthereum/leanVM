module

public import Bridge.NativeRustcX64.Code.Common.Finalize.Names
public import Bridge.NativeRustcX64.Code.Common.KeccakF.Names
public import Bridge.NativeRustcX64.Code.Common.Memcpy.Names
public import Bridge.NativeRustcX64.Code.Common.Memset.Names
public import Bridge.NativeRustcX64.Code.Common.Update.Names
public import Bridge.NativeRustcX64.Rodata.Names

public import NativeRustcX64.Spec.Keccak
public import NativeRustcX64.Spec.WotsLeaf
public import NativeRustcX64.Spec.TreeFold
public import NativeRustcX64.Callees
public import NativeRustcX64.SphincsVerify.Image
public import Bridge.NativeRustcX64.Code.Sphincs.SphincsVerify

/-!
# `sphincs_verify` on x86-64: its run, its frame

The machine code of `rustc/sphincs.rs`'s `sphincs_verify` (blocks `b0` to `b104` of
`NativeRustcX64.Sphincs.SphincsVerify`, raw assembly `rustc/asm/signatures-x86_64.s`). It parses
the signature into rustc's layout in its frame, hashes the message (`H_msg`: one call of
`keccak256::hash` on 132 bytes), extracts the digest's fields, recovers the FORS key (16 trees of 10
levels, the hashing through `Hasher::update`, `Hasher::finalize` and `keccak_f`), then calls
`wots_leaf` and `tree_fold` for each of the three layers (heights 5, 5, 18) and compares the last
root with `PK.root`. It calls `memcpy`, `memset`, `keccak256::hash`, `Hasher::update`,
`Hasher::finalize`, `keccak_f`, `wots_leaf` and `tree_fold`.

## The frame

The prologue pushes RBP, R15, R14, R13, R12, RBX (48 bytes) and allocates `3 · 4096 + 2056` more:
RSP stays `base = RSP₀ - 14392` (`frameSize`), the saved registers are at `base + 14344`
(`savedBytes`: RBX, R12, R13, R14, R15, RBP), the return address at `base + 14392`. A call pushes
its return address at `base - 8`; the deepest callee, `wots_leaf`, uses `wotsLeafStack` bytes
below it (`sphincsStack`, 17152 bytes below `RSP₀`). The executor's frame: region 0 the frame with
the return address (`frameRegion` bytes from `base`, RSP `ptr 0 0`), region 1 the 16 bytes below
it (the slots `call` writes, aliased as `ptr 0 (-8)` and `ptr 0 (-16)`). Offsets from `base`
(`r.off`), the assembly's `N(%rsp)`; the regions are in `Spec.lean`:

- `8`, `16`, `24`: spills (the layers' counters in the parse, then scratch); `32`: the message
  pointer, scratch after the parse; `40 .. 76`: the public key (`PK.seed` at `40`, `PK.root` at
  `58`; `Run.Inputs`); `80 .. 98`: the FORS key, then each layer's root (the next layer's message);
  `96`, `112`: scratch.
- `120`: the parse's staging buffer (up to `768`), then the `H_msg` input (132 bytes, `AtHMsg`),
  then a key's address (22 bytes) and the `OtsKey` of a layer (layer word at `120`, tree at `128`,
  leaf at `136`); `848 .. 1352`: the paths while parsing; `1352`: the `H_msg` digest (32 bytes),
  then the leaf `tree_fold` reads (18 bytes).
- `2000`: the `H_msg` input while parsing, then hasher A (344 bytes: the state at `2000`, the buffer
  at `2200`, `buf_len` at `2336`), the FORS leaves while the digest's fields are read (16 words),
  and the outputs of `wots_leaf` (the option tag at `2000`, the 36 digits, the leaf at `2037`) and
  `tree_fold` (18 bytes at `2000`). The parse's staging copies of a layer (648 bytes each) use
  `1352`, `5168`, `5816`, `6752`, `7400` and `8048`.
- `5168`: a FORS node (18 bytes); `5816`: a hash address (22 bytes); `6464 .. 6752`: the 16 FORS
  roots (18 bytes each); `6752`: a node's two children (36 bytes), `7400`: a copy of a node.
- `780`: the leaf word of layer 0's key as `be32` (4 bytes); `784`: the FORS loop's tree counter;
  `792`: `(idx >> 5) << 5`; `800`: `idx & 31`; `808`: `idx >> 5`; `816`: the tree word of layer 0's
  key as `be64`; `824`, `832`, `840`: a FORS tree's opening address, leaf and level counter. The
  words `792`, `800`, `808` (`Spills`) are written by the digest and read by the layers.
- `8048`: the index (word); `8056 .. 8184`: the 16 FORS leaves (words).
- `8696 .. 14342`: the parsed signature (`sigImage`: the openings at `8696 + 198 c`, the paths at
  `11864`, layer `l`'s chain values at `12368 + 652 l`, its counter at `13016 + 652 l`, the
  randomizer at `14324`).
- `14344`: the saved registers, `14392`: the return address.

The regions (`Spec.lean`): the parse `b0 .. b27` and the `H_msg` input (up to `b28`, the call of
`keccak256::hash`), the digest `b28 .. b31` (`H_msg`, `digest_fields`, the copy of the leaves by
`rep movsq`), the FORS recovery `b32 .. b72` (16 trees, the key), the layers and the final
comparison `b73 .. b104`.
-/

namespace NativeRustcX64.SphincsVerifyProof

open NativeRustc NativeRustc.Keccak NativeRustc.Sphincs LeanVM.Protocol.KeccakHash Native.Keccak

@[expose] public section

/-! ## The frame -/

/-- The frame: the 48 bytes of pushed registers and `3 · 4096 + 2056`. -/
def frameSize : Nat := 48 + 3 * 4096 + 2056

/-- The executor's frame region: the frame and the return address above it. -/
def frameRegion : Nat := frameSize + 8

/-- The stack `sphincs_verify` uses below its return address: its frame, a callee's return
address and the deepest callee's stack (`wots_leaf`). -/
def sphincsStack : Nat := frameSize + 8 + wotsLeafStack

/-- The bytes the prologue pushes, from the lowest: RBX, R12, R13, R14, R15, RBP. -/
def savedBytes (m : MachineData) : List UInt8 :=
  wordsBytes ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].map fun x ↦ UInt64.ofBitVec (reg m x))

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
  hsig : sigB.length = 5646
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

/-- The `H_msg` input: `R | PK.seed | PK.root | FRAME | M`, 132 bytes. -/
def hmsgInput : List UInt8 := digestInput r.sig.randomizer r.seed r.pk.root r.msgB

/-- The FORS key, the first layer's message. -/
def forsPk : List UInt8 := forsRecover r.seed r.idx r.leaves r.sig.fors

/-- What verification returns from the layers `l` on, with the message `s`. -/
def resultFrom (l : Nat) (s : List UInt8) : Bool :=
  (layersFrom r.seed r.idx r.sig (List.range' l (3 - l)) s).any (· == r.pk.root)

/-! ## The run's facts -/

/-- **The precondition**: the stack, round constants, key/message/signature buffers, the two
loader-provided GOT slots, separated from writable memory, and the direction flag clear. -/
def Pre [Labels] : Prop :=
  StackOk r.m0 sphincsStack ∧ RcAt r.m0 sphincsStack ∧
    BytesAt r.m0.dmem r.pkPtr r.pkB ∧ NoWrap r.pkPtr 36 ∧
    Apart r.pkPtr 36 (stackBelow r.m0 sphincsStack) (sphincsStack + 8) ∧
    BytesAt r.m0.dmem r.msgPtr r.msgB ∧ NoWrap r.msgPtr 36 ∧
    Apart r.msgPtr 36 (stackBelow r.m0 sphincsStack) (sphincsStack + 8) ∧
    BytesAt r.m0.dmem r.sigPtr r.sigB ∧ NoWrap r.sigPtr 5646 ∧
    Apart r.sigPtr 5646 (stackBelow r.m0 sphincsStack) (sphincsStack + 8) ∧
    GotAt r.m0 sphincsStack [] ["memcpy", "memset"] ∧ r.m0.df = false

/-- **The frame's invariant**: RSP the base, the pushed registers in place, no byte changed
outside the stack area (the return address kept), every mapped byte still mapped. -/
def Frame (m : MachineData) : Prop :=
  rspOf m = r.base ∧ BytesAt m.dmem (r.off 14344) (savedBytes r.m0) ∧
    SameOutside r.m0.dmem m.dmem r.StackArea ∧ Kept r.m0.dmem m.dmem

/-- Register `x` holds `v`. -/
def RegIs (m : MachineData) (x : Reg64) (v : BitVec 64) : Prop := reg m x = v

/-- The frame's 8 bytes at `off` hold `v`. -/
def WordAt (m : MachineData) (off : Nat) (v : UInt64) : Prop := BytesAt m.dmem (r.off off) (wordBytes v)

/-- The key and the parsed signature in the frame. -/
def Inputs (m : MachineData) : Prop :=
  BytesAt m.dmem (r.off 40) r.pkB ∧ BytesAt m.dmem (r.off 8696) (sigImage r.sig)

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
