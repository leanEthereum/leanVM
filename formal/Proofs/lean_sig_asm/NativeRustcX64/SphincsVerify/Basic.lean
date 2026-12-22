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

The machine code of `rustc/sphincs.rs`'s `sphincs_verify` (blocks `b0` to `b109` of
`NativeRustcX64.Sphincs.SphincsVerify`, raw assembly `rustc/asm/signatures-x86_64.s`). It parses
the signature into rustc's layout in its frame, hashes the message (`H_msg`: one call of
`keccak256::hash` on 120 bytes), extracts the digest's fields, recovers the FORS key (17 trees of 10
levels, the hashing through `Hasher::update`, `Hasher::finalize` and `keccak_f`), then calls
`wots_leaf` and `tree_fold` for each of the three layers (heights 5, 5, 20) and compares the last
root with `PK.root`. It calls `memcpy`, `memset`, `keccak256::hash`, `Hasher::update`,
`Hasher::finalize`, `keccak_f`, `wots_leaf` and `tree_fold`.

## The frame

The prologue pushes RBP, R15, R14, R13, R12, RBX (48 bytes) and allocates `4 · 4096 + 504` more:
RSP stays `base = RSP₀ - 16936` (`frameSize`), the saved registers are at `base + 16888`
(`savedBytes`: RBX, R12, R13, R14, R15, RBP), the return address at `base + 16936`. A call pushes
its return address at `base - 8`; the deepest callee, `wots_leaf`, uses `wotsLeafStack` bytes
below it (`sphincsStack`, `sphincsStackSize` bytes below `RSP₀`). The executor's frame: region 0 the frame with
the return address (`frameRegion` bytes from `base`, RSP `ptr 0 0`), region 1 the 16 bytes below
it (the slots `call` writes, aliased as `ptr 0 (-8)` and `ptr 0 (-16)`). Offsets from `base`
(`r.off`), the assembly's `N(%rsp)`; the regions are in `Spec.lean`:

- `8`, `16`, `24`: the layers' counters in the parse, then scratch; `32`: the message pointer,
  scratch after the parse; `40 .. 80`: the public key (`PK.seed` at `40`, `PK.root` at `60`;
  `Run.Inputs`).
- `92`: the leaf word of layer 0's key as `be32`; `108`: `idx & 31` (4 bytes); `112`: `idx`; `120`:
  `idx >> 5`; `128`: the tree word of layer 0's key as `be64`; `136`: the FORS loop's tree counter
  (the loop keeps it in R13 and writes it here); `144`, `152`, `160`: a FORS tree's opening address,
  leaf and level counter. The bytes `108`, `112`, `120` (`Spills`) are written by the digest and
  read by the layers.
- `168 .. 768`: the paths while parsing (layer 0's at `168`, layer 1's at `268`, layer 2's at
  `368`), and a FORS tree's hash address (22 bytes at `168`).
- `768`: the `H_msg` digest (32 bytes), then the leaf `tree_fold` reads (20 bytes); the `OtsKey` of
  a layer (layer word at `768`, tree at `776`, leaf at `784`); a FORS tree's address (`768`).
- `1568 .. 8340`: the parsed signature (`sigImage`: the paths at `1568 + 100 l`, the randomizer at
  `2168`, opening `c` at `2188 + 220 c`, layer `l`'s chain values at `5928 + 804 l`, its counter at
  `6728 + 804 l`).
- `8344`: the parse's staging buffer, then the `H_msg` input (120 bytes, `AtHMsg`), then the 17 FORS
  roots (20 bytes each, `8344 + 20 t`), the FORS key and then each layer's root (the next layer's
  message); the key hash reads a copy of the roots at `768`; the last root is compared with `PK.root` at the end (`8344 .. 8364`).
- `9144`: an opening while parsing, a FORS key's address and a node's children in the parse; `9944`:
  hasher A (344 bytes: the state at `9944`, the buffer at `10144`, `buf_len` at `10280`), and the
  outputs of `wots_leaf` (the option tag at `9944`, the 40 digits, the leaf at `9985`) and
  `tree_fold` (20 bytes at `9944`). The parse's staging copies of a layer's chain values (800
  bytes each) use `13688`, `15288` and `16088`.
- `13688`: a FORS node (20 bytes); `14488`: a node's two children (40 bytes), `15288`: a copy of a
  node.
- `16088`: the index (word); `16096 .. 16232`: the 17 FORS leaves (words).
- `16888`: the saved registers, `16936`: the return address.

The regions (`Spec.lean`): the parse `b0 .. b28` and the `H_msg` input (up to `b29`, the call of
`keccak256::hash`), the digest `b29 .. b33` (`H_msg`, `digest_fields`, the copy of the leaves by
`memcpy`), the FORS recovery `b34 .. b75` (17 trees, the key), the layers and the final comparison
`b76 .. b109`.
-/

namespace NativeRustcX64.SphincsVerifyProof

open NativeRustc NativeRustc.Keccak NativeRustc.Sphincs LeanVM.Protocol.KeccakHash Native.Keccak

@[expose] public section

/-! ## The frame -/

/-- The frame: the 48 bytes of pushed registers and `4 · 4096 + 504`. -/
def frameSize : Nat := 48 + 4 * 4096 + 504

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
  hpk : pkB.length = 40
  hmsg : msgB.length = 40
  hsig : sigB.length = 6772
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

/-- The `H_msg` input: `R | PK.seed | PK.root | FRAME | M`, 120 bytes. -/
def hmsgInput : List UInt8 := digestInput r.sig.randomizer r.seed r.pk.root r.msgB

/-- The FORS key, the first layer's message. -/
def forsPk : List UInt8 := forsRecover r.seed r.idx r.leaves r.sig.fors

/-- What verification returns from the layers `l` on, with the message `s`. -/
def resultFrom (l : Nat) (s : List UInt8) : Bool :=
  (layersFrom r.seed r.idx r.sig (List.range' l (3 - l)) s).any (· == r.pk.root)

/-! ## The run's facts -/

/-- **The precondition**: the stack, round constants, key/message/signature buffers, the two
loader-provided GOT slots, separated from writable memory. -/
def Pre [Kraken.Labels] : Prop :=
  StackOk r.m0 sphincsStack ∧ RcAt r.m0 sphincsStack ∧
    BytesAt r.m0.dmem r.pkPtr r.pkB ∧ NoWrap r.pkPtr 40 ∧
    Apart r.pkPtr 40 (stackBelow r.m0 sphincsStack) (sphincsStack + 8) ∧
    BytesAt r.m0.dmem r.msgPtr r.msgB ∧ NoWrap r.msgPtr 40 ∧
    Apart r.msgPtr 40 (stackBelow r.m0 sphincsStack) (sphincsStack + 8) ∧
    BytesAt r.m0.dmem r.sigPtr r.sigB ∧ NoWrap r.sigPtr 6772 ∧
    Apart r.sigPtr 6772 (stackBelow r.m0 sphincsStack) (sphincsStack + 8) ∧
    GotAt r.m0 sphincsStack [] ["memcpy", "memset"]

/-- **The frame's invariant**: RSP the base, the pushed registers in place, no byte changed
outside the stack area (the return address kept), every mapped byte still mapped. -/
def Frame (m : MachineData) : Prop :=
  rspOf m = r.base ∧ BytesAt m.dmem (r.off 16888) (savedBytes r.m0) ∧
    SameOutside r.m0.dmem m.dmem r.StackArea ∧ Kept r.m0.dmem m.dmem

/-- Register `x` holds `v`. -/
def RegIs (m : MachineData) (x : Reg64) (v : BitVec 64) : Prop := reg m x = v

/-- The frame's 8 bytes at `off` hold `v`. -/
def WordAt (m : MachineData) (off : Nat) (v : UInt64) : Prop := BytesAt m.dmem (r.off off) (wordBytes v)

/-- The key and the parsed signature in the frame. -/
def Inputs (m : MachineData) : Prop :=
  BytesAt m.dmem (r.off 40) r.pkB ∧ BytesAt m.dmem (r.off 1568) (sigImage r.sig)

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
