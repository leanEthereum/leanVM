module

public import Bridge.NativeRustcX64.Code.Common.Finalize.Names
public import Bridge.NativeRustcX64.Code.Common.Hash.Names
public import Bridge.NativeRustcX64.Code.Common.KeccakF.Names
public import Bridge.NativeRustcX64.Code.Common.Memcpy.Names
public import Bridge.NativeRustcX64.Code.Common.Memset.Names
public import Bridge.NativeRustcX64.Code.Common.Update.Names

public import NativeRustcX64.Spec.Keccak
public import NativeRustcX64.Callees
public import NativeRustc.Xmss.SigMem
public import Bridge.NativeRustcX64.Code.Xmss.XmssVerify

/-!
# `xmss_verify` on x86-64: its map, its frame, its regions

rustc compiles `rustc/xmss.rs`'s `xmss_verify` (blocks `b0` to `b82` of
`NativeRustcX64.Xmss.XmssVerify`, raw assembly `rustc/asm/signatures-x86_64.s`) with all of
`lean_xmss` inlined, a chain step's hasher included; it calls `memcpy`, `memset`,
`Hasher::update`, `Hasher::finalize`, `keccak256::hash` and `keccak_f` only. Its arguments are the
key in RDI, the message in RSI and the signature in RDX; the leaf index `e` is the signature's
first four bytes.

## The frame

The prologue pushes RBP, R15, R14, R13, R12, RBX (48 bytes below the return address at `RSP₀`),
probes and allocates `4096 + 2504` more bytes: RSP stays `base = RSP₀ - 6648` (`frameSize`), the
saved registers are at `base + 6600` (`savedBytes`: RBX, R12, R13, R14, R15, RBP), the return
address at `base + 6648`. A call pushes its return address at `base - 8`; the callees use
`finalizeStack` bytes below it at most (`xmssStack`). The executor's frame: region 0 the frame
with the return address (`frameRegion` bytes from `base`, RSP `ptr 0 0`), region 1 the 16 bytes
below it, regions 2 and 3 the GOT slots of `memcpy` and `memset` (`Run.frameRegs`). Offsets from
`base` (`r.off`), the assembly's `N(%rsp)`:

- `160`: the public key in rustc's layout (`Run.keyMem`, 40 bytes: the root at `160`, `P` at
  `180`; R15 holds `base + 180` from the prologue to the leaf). `16`: the key's address plus 20,
  the root's, until the digest. The message is read through RBX until the digest's input is
  built.
- `4336`: the parsed signature in rustc's layout (`sigMem`, 2264 bytes): the path at `4336`, the
  chain values at `4976`, the leaf index at `6576`, the randomizer at `6580`. While parsing, the
  chain values pass through `2736` and the path through `1136`. The signature's first four bytes,
  `be32(e)`, at `12` (RBP holds them until the digest); `e` byte-swapped, its 4 little-endian
  bytes, at `276` until the fold.
- `1136`: the digest's input (randomizer, `P`, root, the framed context, the message: 120 bytes),
  copied to `2736` with `be32(e)` after it (124 bytes, `be32(e)` at `2856`). `440`: the digest
  (32 bytes, the 80 digits' bytes are its first 20).
- `2736`: the 80 digits while they are summed (the loop `b7`), spilled at `16 .. 64`, `152`,
  `232`, `264` and `648 .. 1096`; the sum at `640` (a word, `160`); `72`: the 80 digits kept. A
  chain step: its hasher at `1136` (state `1136`, buffer `1336`, `buf_len` `1472`; R13 holds
  `base + 1336`), the address at `282` (22 bytes), the payload at `1104`, the chain index at `232`
  (`5 i` at `264`, `be32(i)` at `152`, the digit as a word at `1128`), the clone at `440`
  (200 bytes), the last block at `304` (136 bytes), the value at `240`. The chain ends at `2736`
  (1600 bytes).
- The leaf: the ends copied to `1136`, the address at `440` (22 bytes), the hasher at `2736`, the
  leaf at `200` (20 bytes). The fold: the leaf index as a word at `152` (from `276`), the node in
  registers and at `16`, `48`, `40`, `32`, `24`, `64`, `56`, `12`, the children at `1136` and
  `1156`, the address at `72`, the node staged at `440`, the hasher at `2736`, the parent at
  `304`, the leaf index read from `152` at every level; R13 the path's node (`4336 + 20 level`),
  R12 the level. The root compared with is at `160`.

## The blocks

`b0` prologue, the key to `160`, the root's address to `16`, the signature's first four bytes to
`12`; `b1` the chain values' copy (20 rounds of 4, from the signature's byte 24); `b2` the path's
first nodes, `be32(e)` to RBP, `e` to `276` and `6576`, the randomizer, `memcpy` of the chain
values; `b3` `memcpy` of the path; `b4` the digest's input, `memcpy`; `b5` `keccak256::hash`; `b6`
the loop counters; `b7` the digit loop (40 turns of two digits); `b8` the sum of the 80 digits,
compared with `160` (else `b80`); `b9` the digits to `72`; `b10`, `b13`, `b19`, `b27`, `b36`
alignment; `b11` a chain's end stored, the next chain or `b45`; `b12` a chain's head (digit 3:
`b11`); `b14` a step's head, `memset`; `b15` `P` into the buffer; `b16` its `keccak_f` (not taken),
`b17`; `b18` and `b20` to `b26` the address absorbed (`memcpy`); `b28` to `b35` the payload
absorbed; `b37` to `b41` the inlined `finalize` (`memcpy`, `memset`, `memcpy`, `keccak_f`); `b42`
the next step, `b43` the chain's end. `b45` to `b50` the leaf (`memcpy`, `memset`, `update` three
times, `finalize`); `b51` the digit sum compared with `160` again; `b52` the leaf loaded, the leaf
index's word to `152`; `b53` to `b58` a fold level (`memset`, `update` three times, `finalize`; loop
to `b53` while R12 < 32); `b59` to `b78` the 20 bytes compared with the root (else `b80`); `b79`
RAX 1. `b80` RAX 0; `b81` the epilogue, `retq`. Panics `b44`, `b82` (`slice_index_fail`), not
reached.

## The regions

1. **Parse** `b0` to `b3`. Exit: `AtDigest` at `b4`.
2. **Digest** `b4`, `b5`. Exit: `AtCodeword` at `b6`.
3. **Codeword** `b6` to `b9`, or `b80` without a codeword. Exit: `AtChains x` at `b12`.
4. **Chains** `b10` to `b44`, `b82`. Exit: `AtLeaf ends` at `b45`.
5. **Leaf** `b45` to `b50`. Exit: `AtFold leaf` at `b51`.
6. **Fold** `b51` to `b79`, the comparison with the root included, then the epilogue.
7. **Epilogue** `b80`, `b81`.

Each region's statement is a `RegionSpec` below; `NativeRustcX64.XmssVerify.Compose` composes
them.
-/

namespace NativeRustcX64.XmssVerifyProof

open NativeRustc NativeRustc.Keccak NativeRustc.Xmss LeanVM.Protocol.KeccakHash Native.Keccak

@[expose] public section

/-! ## The frame -/

/-- The frame: the 48 bytes of pushed registers and `4096 + 2504`. -/
def frameSize : Nat := 48 + 4096 + 2504

/-- The executor's frame region: the frame and the return address above it. -/
def frameRegion : Nat := frameSize + 8

/-- The stack `xmss_verify` uses below its return address: its frame, a callee's return address
and the deepest callee's stack (`Hasher::finalize`'s; `keccak256::hash`, `Hasher::update`,
`keccak_f`, `memcpy` and `memset` use less). -/
def xmssStack : Nat := frameSize + 8 + finalizeStack

/-- The bytes the prologue pushes, from the lowest: RBX, R12, R13, R14, R15, RBP. -/
def savedBytes (m : MachineData) : List UInt8 :=
  wordsBytes ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].map fun x ↦ UInt64.ofBitVec (reg m x))

/-! ## A run -/

/-- A run of `xmss_verify`: the machine at its entry, the raw key, message and signature bytes,
and the function's placement offset. -/
structure Run where
  m0 : MachineData
  pkB : List UInt8
  msgB : List UInt8
  sigB : List UInt8
  hpk : pkB.length = 40
  hmsg : msgB.length = 40
  hsig : sigB.length = 2264
  k : Nat

namespace Run

variable (r : Run)

/-- The frame's base, RSP inside the function. -/
def base : BitVec 64 := rspOf r.m0 - BitVec.ofNat 64 frameSize

/-- The frame's byte `off`, the assembly's `off(%rsp)`. -/
def off (off : Nat) : BitVec 64 := r.base + BitVec.ofNat 64 off

/-- The stack area: the bytes below the return address the function and its callees use. -/
def StackArea : BitVec 64 → Prop := InRange (stackBelow r.m0 xmssStack) xmssStack

/-- The public key's address (`rdi`). -/
def pkPtr : BitVec 64 := reg r.m0 .rdi
/-- The message's address (`rsi`). -/
def msgPtr : BitVec 64 := reg r.m0 .rsi
/-- The signature's address (`rdx`). -/
def sigPtr : BitVec 64 := reg r.m0 .rdx

/-- The public key. -/
def pk : PublicKey := PublicKey.fromBytes r.pkB
/-- The parsed signature. -/
def sig : Signature := Signature.fromBytes r.sigB
/-- The leaf index `e`, the signature's first four bytes. -/
def e : UInt32 := r.sig.leafIndex
/-- The public parameter `P`. -/
def pp : List UInt8 := r.pk.publicParam
/-- The message digest. -/
def digest : List UInt8 := messageDigest r.sig.randomizer r.pp r.pk.merkleRoot r.e r.msgB

/-! ## The run's facts -/

/-- **The precondition**: the stack, the round constants, the key, message and signature buffers
apart from the stack, and the two loader-provided GOT slots. -/
def Pre [Kraken.Labels] : Prop :=
  StackOk r.m0 xmssStack ∧ RcAt r.m0 xmssStack ∧
    BytesAt r.m0.dmem r.pkPtr r.pkB ∧ NoWrap r.pkPtr 40 ∧
    Apart r.pkPtr 40 (stackBelow r.m0 xmssStack) (xmssStack + 8) ∧
    BytesAt r.m0.dmem r.msgPtr r.msgB ∧ NoWrap r.msgPtr 40 ∧
    Apart r.msgPtr 40 (stackBelow r.m0 xmssStack) (xmssStack + 8) ∧
    BytesAt r.m0.dmem r.sigPtr r.sigB ∧ NoWrap r.sigPtr 2264 ∧
    Apart r.sigPtr 2264 (stackBelow r.m0 xmssStack) (xmssStack + 8) ∧
    GotAt r.m0 xmssStack [] ["memcpy", "memset"]

/-- **The frame's invariant**: RSP the base, the pushed registers in place, no byte changed
outside the stack area (the return address kept), every mapped byte still mapped. -/
def Frame (m : MachineData) : Prop :=
  rspOf m = r.base ∧ BytesAt m.dmem (r.off 6600) (savedBytes r.m0) ∧
    SameOutside r.m0.dmem m.dmem r.StackArea ∧ Kept r.m0.dmem m.dmem

/-- Register `x` holds `v`. -/
def RegIs (m : MachineData) (x : Reg64) (v : BitVec 64) : Prop := reg m x = v

/-- The frame's 8 bytes at `off` hold `v`. -/
def WordAt (m : MachineData) (off : Nat) (v : UInt64) : Prop := BytesAt m.dmem (r.off off) (wordBytes v)

/-- The leaf index as a register holds it (`movl`, zero-extended). -/
def eReg : BitVec 64 := BitVec.ofNat 64 r.e.toNat

/-- The leaf index as the word the frame keeps (`movq` of the zero-extended register). -/
def eWord : UInt64 := UInt64.ofNat r.e.toNat

/-- The key in rustc's layout, its fields in order: the root, then `P`. -/
def keyMem : List UInt8 := r.pk.merkleRoot ++ r.pp

/-- The key and the parsed signature in the frame. -/
def Inputs (m : MachineData) : Prop :=
  BytesAt m.dmem (r.off 160) r.keyMem ∧ BytesAt m.dmem (r.off 4336) (sigMem r.sig)

/-- What the chains and the leaf keep for the fold: the digit sum `160` as a word at `640`, the leaf
index's 4 little-endian bytes at `276`. -/
def Carry (m : MachineData) : Prop :=
  r.WordAt m 640 160 ∧ BytesAt m.dmem (r.off 276) (u32Bytes r.e)

/-- **Done**: returned to the caller, RSP 8 above, with `v` in RAX, no byte changed outside the
stack area, its registers and memory kept. -/
def Done (v : Bool) (st : MachineState) : Prop :=
  st.pc = retOf r.m0 ∧ rspOf st.data = rspOf r.m0 + 8#64 ∧
    reg st.data .rax = (if v then 1 else 0) ∧ SameOutside r.m0.dmem st.data.dmem r.StackArea ∧
    Saved r.m0 st.data

/-! ## The states between regions -/

/-- `be32(e)`, the signature's first four bytes, as `movl` loads them into a register. -/
def beReg : BitVec 64 := BitVec.ofNat 64 (leNat (be32 r.e))

/-- **At `b4`** (after the parse): R13 the signature's address, R12 the key's, RBX the message's,
R14 `memcpy`, RBP `be32(e)` (`beReg`), R15 `P`'s address; the root's address at `16`, `be32(e)`
at `12`, `e`'s bytes at `276`. -/
def AtDigest [Kraken.Labels] (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ RegIs m .r13 r.sigPtr ∧ RegIs m .r12 r.pkPtr ∧
    RegIs m .rbx r.msgPtr ∧ RegIs m .r14 (Kraken.Labels.label! "memcpy").toBitVec ∧
    RegIs m .rbp r.beReg ∧ RegIs m .r15 (r.off 180) ∧
    r.WordAt m 16 (UInt64.ofBitVec (r.pkPtr + 20#64)) ∧ BytesAt m.dmem (r.off 12) (be32 r.e) ∧
    BytesAt m.dmem (r.off 276) (u32Bytes r.e)

/-- **At `b6`**: the message digest at `440`, `be32(e)` at `12`, `e`'s bytes at `276`, R15 `P`'s
address. -/
def AtCodeword (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ BytesAt m.dmem (r.off 440) r.digest ∧
    BytesAt m.dmem (r.off 12) (be32 r.e) ∧ BytesAt m.dmem (r.off 276) (u32Bytes r.e) ∧
    RegIs m .r15 (r.off 180)

/-- **At `b12`, chain 0**, the codeword's digits `x` at `72`, `be32(e)` at `12`: RAX the chain,
R13 the step's hasher's buffer (`1336`), R12 `memcpy`, RBP `memset`, R15 `P`'s address. -/
def AtChains [Kraken.Labels] (x : List UInt8) (m : MachineData) : Prop :=
  x.length = 80 ∧ r.Frame m ∧ r.Inputs m ∧ r.Carry m ∧ BytesAt m.dmem (r.off 12) (be32 r.e) ∧
    BytesAt m.dmem (r.off 72) x ∧ RegIs m .rax 0 ∧ RegIs m .r13 (r.off 1336) ∧
    RegIs m .r12 (Kraken.Labels.label! "memcpy").toBitVec ∧ RegIs m .rbp (Kraken.Labels.label! "memset").toBitVec ∧
    RegIs m .r15 (r.off 180)

/-- **At `b45`, the chain ends** at `2736`, `be32(e)` at `12`, R15 `P`'s address. -/
def AtLeaf (ends : List (List UInt8)) (m : MachineData) : Prop :=
  ends.flatten.length = 1600 ∧ r.Frame m ∧ r.Inputs m ∧ r.Carry m ∧
    BytesAt m.dmem (r.off 12) (be32 r.e) ∧ RegIs m .r15 (r.off 180) ∧
    BytesAt m.dmem (r.off 2736) ends.flatten

/-- **At `b51`, the leaf** at `200`. -/
def AtFold (leaf : List UInt8) (m : MachineData) : Prop :=
  leaf.length = 20 ∧ r.Frame m ∧ r.Inputs m ∧ r.Carry m ∧ BytesAt m.dmem (r.off 200) leaf

end Run

/-! ## The callees and the regions -/

section
variable [Host]

/-- **A region**: placed at `r.k`, given the callees' contracts and the run's precondition, from
directive `j` of the function in a state `P r` the machine inevitably reaches `Q r`. -/
def RegionSpec (P : Run → MachineData → Prop) (j : Nat) (Q : Run → MachineState → Prop) : Prop :=
  ∀ r : Run, Placed Xmss.XmssVerify.code r.k → Callees → r.Pre → ∀ m, P r m →
    Eventually (step1 Host.exe) (Q r) ⟨m, Host.addrOf (r.k + j)⟩

/-- The pc of the function's directive `j`. -/
def Run.pc (r : Run) (j : Nat) : Int64 := Host.addrOf (r.k + j)

open NativeRustcX64.Xmss.XmssVerify

/-- Region 1, the parse: from the entry to `b4`. -/
def ParseSpec : Prop := RegionSpec (fun r m ↦ m = r.m0) b0Offset fun r st ↦
  st.pc = r.pc b4Offset ∧ r.AtDigest st.data

/-- Region 2, the digest: from `b4` to `b6`. -/
def DigestSpec : Prop := RegionSpec (fun r ↦ r.AtDigest) b4Offset fun r st ↦
  st.pc = r.pc b6Offset ∧ r.AtCodeword st.data

/-- Region 3, the codeword: from `b6` to the chains at `b12` with the digits, or returned 0
without a codeword. -/
def CodewordSpec : Prop := RegionSpec (fun r ↦ r.AtCodeword) b6Offset fun r st ↦
  (codeword r.digest = none ∧ r.Done false st) ∨
    ∃ x, codeword r.digest = some x ∧ st.pc = r.pc b12Offset ∧ r.AtChains x st.data

/-- Region 4, the chains: from `b12` to `b45`, the ends at `2736`. -/
def ChainsSpec : Prop := ∀ x, RegionSpec (fun r ↦ r.AtChains x) b12Offset fun r st ↦
  st.pc = r.pc b45Offset ∧ r.AtLeaf (chainEnds r.pp r.e x r.sig.chainValues) st.data

/-- Region 5, the leaf: from `b45` to `b51`, the leaf at `200`. -/
def LeafSpec : Prop := ∀ ends, RegionSpec (fun r ↦ r.AtLeaf ends) b45Offset fun r st ↦
  st.pc = r.pc b51Offset ∧ r.AtFold (wotsLeafHash r.pp r.e ends) st.data

/-- Region 6, the fold: from `b51`, returned the comparison of the root with the key's. -/
def FoldSpec : Prop := ∀ leaf, RegionSpec (fun r ↦ r.AtFold leaf) b51Offset fun r st ↦
  r.Done (root r.pp r.e r.sig.path leaf == r.pk.merkleRoot) st

end

end

end NativeRustcX64.XmssVerifyProof
