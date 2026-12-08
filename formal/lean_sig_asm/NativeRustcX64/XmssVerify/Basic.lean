module

public import NativeRustcX64.Code.Common.Finalize.Names
public import NativeRustcX64.Code.Common.KeccakF.Names
public import NativeRustcX64.Code.Common.Memcpy.Names
public import NativeRustcX64.Code.Common.Memset.Names
public import NativeRustcX64.Code.Common.Update.Names

public import NativeRustcX64.Spec.Keccak
public import NativeRustcX64.Callees
public import NativeRustc.Xmss.SigMem
public import NativeRustcX64.Code.Xmss.XmssVerify

/-!
# `xmss_verify` on x86-64: its map, its frame, its regions

rustc compiles `rustc/xmss.rs`'s `xmss_verify` (blocks `b0` to `b70` of
`NativeRustcX64.Xmss.XmssVerify`, raw assembly `rustc/asm/signatures-x86_64.s`) with all of
`lean_xmss` inlined, a chain step's `Hasher::update` and `Hasher::finalize` included; it calls
`memcpy`, `memset`, `Hasher::update`, `Hasher::finalize` and `keccak_f` only.

## The frame

The prologue pushes RBP, R15, R14, R13, R12, RBX (48 bytes below the return address at `RSP₀`),
probes and allocates `4096 + 632` more bytes: RSP stays `base = RSP₀ - 4776` (`frameSize`), the
saved registers are at `base + 4728` (`savedBytes`: RBX, R12, R13, R14, R15, RBP), the return
address at `base + 4776`. A call pushes its return address at `base - 8`; the callees use
`finalizeStack` bytes below it at most (`xmssStack`). The executor's frame: region 0 the frame
with the return address (`frameRegion` bytes from `base`, RSP `ptr 0 0`), region 1 the 16 bytes
below it, regions 2 and 3 the GOT slots of `memcpy` and `memset` (`Run.frameRegs`). Offsets from `base` (`r.off`), the assembly's `N(%rsp)`:

- `8`: the message pointer. `80`: the public key's 32 bytes (the root at `80`, the parameter at
  `96`; RBP holds `base + 96`). R13 holds the leaf index `e`, `128` a copy of it.
- `2812`: the parsed signature in rustc's layout (`sigMem`, 1556 bytes): the chain values at
  `2812`, the path at `3836`, the randomizer at `4348`, the leaf index at `4364`.
- `1776`: hasher A (344 bytes), then the message digest (its first 16 bytes), then the 64 chain
  ends (1024 bytes), then a node. `280`: hasher B (344 bytes, buffer at `480`, `buf_len` at
  `616`), then the ends' copy. `4368`: the leaf's hasher. `1336`: the message's address; a chain
  step's hasher (buffer `1536`, `buf_len` `1672`); in the fold, the two children (32 bytes).
- `1680`: the 64 digits; in the fold, the node's address. `144`: a chain step's address and its
  last block; in the fold, the current node. `1304`: a chain step's payload (the value, then the
  chain index as 16 bytes). `64`: the current chain value. `120`: `16 i`. `136`: the chain
  index. `40`: the step counter. `1744`: the leaf.

## The regions (blocks, what the Rust code does)

1. **Parse** `b0` to `b3`: prologue; the key to `80`; the leaf index to R13; the chain values and
   the path copied into the frame (loop `b1`), the randomizer and the leaf index to `4348`, two
   `memcpy`s assembling the parsed signature at `2812`. Exit: `AtDigest` at `b4`.
2. **Digest** `b4` to `b10`: the message address (type 12) at `1336`; hasher A (`1776`)
   `memset`, updated with `P` and the address, copied to hasher B (`280`), updated with the
   message and the randomizer, finalized to `1776`. Exit: `AtCodeword` at `b11`.
3. **Codeword** `b11` to `b14`: the SWAR popcounts of the digest's two words, compared with 133
   (else `b51`); the 64 digits to `1680` (loop `b13`). Exit: `AtChains x` at `b17`.
4. **Chains** `b15` to `b50`: chain `i` (`b17`, its end stored by `b16`), its `3 - x_i` steps
   (loop `b19` to `b49`), each an inlined `th` (hasher B `memset`, `P` written into its buffer,
   the address absorbed by the inlined `update` loop `b26` to `b31`, the clone to `1336`, the
   payload absorbed by the loop `b37` to `b42`, the inlined `finalize` `b44` to `b48`). Three of
   the four `keccak_f` calls and the `slice_index_fail` branches are not taken. The ends go to
   `1776`. Exit: `AtLeaf ends` at `b55`.
5. **Leaf** `b55` to `b61`: the ends copied to `280`, the leaf address (type 2) at `1776`, the
   leaf's hasher (`4368`) `memset`, updated with `P`, the address and the ends, finalized to
   `1744`. Exit: `AtFold 0 leaf` at `b62`.
6. **Fold** `b62` to `b69`: level `z` (loop `b62` to `b68`): the children by bit `z` of `e` to
   `1336`, the node address (type 3, level `z + 1`, index `e >> (z + 1)`) at `1680`, hasher A
   `memset`, updated with `P` and the address, copied to hasher B, updated with the children,
   finalized to `1776`; then the comparison with the root (`b69`).
7. **Epilogue** `b51` (`xorl %eax, %eax`), `b52`: RSP back, the registers popped, `retq`.
   **Panics** `b53`, `b54`, `b70`: `slice_index_fail`, not reached.

Each region's statement is a `RegionSpec` below; `NativeRustcX64.XmssVerify.Compose` composes
them.
-/

namespace NativeRustcX64.XmssVerifyProof

open NativeRustc NativeRustc.Keccak NativeRustc.Xmss LeanVM.Protocol.KeccakHash Native.Keccak

@[expose] public section

/-! ## The frame -/

/-- The frame: the 48 bytes of pushed registers and `4096 + 632`. -/
def frameSize : Nat := 48 + 4096 + 632

/-- The executor's frame region: the frame and the return address above it. -/
def frameRegion : Nat := frameSize + 8

/-- The stack `xmss_verify` uses below its return address: its frame, a callee's return address
and the deepest callee's stack (`Hasher::finalize`). -/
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
  hpk : pkB.length = 32
  hmsg : msgB.length = 32
  hsig : sigB.length = 1556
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
/-- The public parameter `P`. -/
def pp : List UInt8 := r.pk.publicParam
/-- The leaf index `e`. -/
def e : UInt32 := r.sig.leafIndex
/-- The message digest. -/
def digest : List UInt8 := messageDigest r.pp r.e r.sig.randomizer r.msgB

/-! ## The run's facts -/

/-- **The precondition**: the stack, the round constants, the key, message and signature buffers
apart from the stack, and the two loader-provided GOT slots. -/
def Pre [Labels] : Prop :=
  StackOk r.m0 xmssStack ∧ RcAt r.m0 xmssStack ∧
    BytesAt r.m0.dmem r.pkPtr r.pkB ∧ NoWrap r.pkPtr 32 ∧
    Apart r.pkPtr 32 (stackBelow r.m0 xmssStack) (xmssStack + 8) ∧
    BytesAt r.m0.dmem r.msgPtr r.msgB ∧ NoWrap r.msgPtr 32 ∧
    Apart r.msgPtr 32 (stackBelow r.m0 xmssStack) (xmssStack + 8) ∧
    BytesAt r.m0.dmem r.sigPtr r.sigB ∧ NoWrap r.sigPtr 1556 ∧
    Apart r.sigPtr 1556 (stackBelow r.m0 xmssStack) (xmssStack + 8) ∧
    GotAt r.m0 xmssStack [] ["memcpy", "memset"]

/-- **The frame's invariant**: RSP the base, the pushed registers in place, no byte changed
outside the stack area (the return address kept), every mapped byte still mapped. -/
def Frame (m : MachineData) : Prop :=
  rspOf m = r.base ∧ BytesAt m.dmem (r.off 4728) (savedBytes r.m0) ∧
    SameOutside r.m0.dmem m.dmem r.StackArea ∧ Kept r.m0.dmem m.dmem

/-- Register `x` holds `v`. -/
def RegIs (m : MachineData) (x : Reg64) (v : BitVec 64) : Prop := reg m x = v

/-- The frame's 8 bytes at `off` hold `v`. -/
def WordAt (m : MachineData) (off : Nat) (v : UInt64) : Prop := BytesAt m.dmem (r.off off) (wordBytes v)

/-- The leaf index as a register holds it (`movl`, zero-extended). -/
def eReg : BitVec 64 := BitVec.ofNat 64 r.e.toNat

/-- The key and the parsed signature in the frame. -/
def Inputs (m : MachineData) : Prop :=
  BytesAt m.dmem (r.off 80) r.pkB ∧ BytesAt m.dmem (r.off 2812) (sigMem r.sig)

/-- **Done**: returned to the caller, RSP 8 above, with `v` in RAX, no byte changed outside the
stack area, its registers and memory kept. -/
def Done (v : Bool) (st : MachineState) : Prop :=
  st.pc = retOf r.m0 ∧ rspOf st.data = rspOf r.m0 + 8#64 ∧
    reg st.data .rax = (if v then 1 else 0) ∧ SameOutside r.m0.dmem st.data.dmem r.StackArea ∧
    Saved r.m0 st.data

/-! ## The states between regions -/

/-- **At `b4`** (after the parse): R13 the leaf index, RBP `P`'s address, RBX the randomizer's
address, R15 `memcpy`; the message pointer at `8`. -/
def AtDigest [Labels] (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ RegIs m .r13 r.eReg ∧ RegIs m .rbp (r.off 96) ∧
    RegIs m .rbx (r.off 4348) ∧ RegIs m .r15 (Labels.label "memcpy").toBitVec ∧
    r.WordAt m 8 (UInt64.ofBitVec r.msgPtr)

/-- **At `b11`**: the message digest at `1776`, R13 the leaf index, RBP `P`'s address. -/
def AtCodeword (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ BytesAt m.dmem (r.off 1776) r.digest ∧ RegIs m .r13 r.eReg ∧
    RegIs m .rbp (r.off 96)

/-- **At `b17`, chain 0**, the codeword's digits `x` at `1680`: RDX the chain, R15 hasher B,
RBX `memset`, R12 `memcpy`, R13 the leaf index (also at `128`), RBP `P`'s address. -/
def AtChains [Labels] (x : List UInt8) (m : MachineData) : Prop :=
  x.length = 64 ∧ r.Frame m ∧ r.Inputs m ∧ BytesAt m.dmem (r.off 1680) x ∧ RegIs m .rdx 0 ∧
    RegIs m .r15 (r.off 280) ∧ RegIs m .rbx (Labels.label "memset").toBitVec ∧
    RegIs m .r12 (Labels.label "memcpy").toBitVec ∧ RegIs m .r13 r.eReg ∧
    r.WordAt m 128 (UInt64.ofBitVec r.eReg) ∧ RegIs m .rbp (r.off 96)

/-- **At `b55`, the chain ends** at `1776`: R13 the leaf index, RBP `P`'s address. -/
def AtLeaf (ends : List (List UInt8)) (m : MachineData) : Prop :=
  ends.flatten.length = 1024 ∧ r.Frame m ∧ r.Inputs m ∧ BytesAt m.dmem (r.off 1776) ends.flatten ∧
    RegIs m .r13 r.eReg ∧ RegIs m .rbp (r.off 96)

/-- **At `b62`, level `z`** with the node `node` in RCX and RDX: RAX and RBX `z`, R14 the leaf
index, R13 the path's node `z`, R12 hasher A, R15 hasher B, RBP `P`'s address. -/
def AtFold (z : Nat) (node : List UInt8) (m : MachineData) : Prop :=
  z < 32 ∧ r.Frame m ∧ r.Inputs m ∧
    wordsBytes [UInt64.ofBitVec (reg m .rcx), UInt64.ofBitVec (reg m .rdx)] = node ∧
    RegIs m .rax (BitVec.ofNat 64 z) ∧ RegIs m .rbx (BitVec.ofNat 64 z) ∧ RegIs m .r14 r.eReg ∧
    RegIs m .r13 (r.off (3836 + 16 * z)) ∧ RegIs m .r12 (r.off 1776) ∧ RegIs m .r15 (r.off 280) ∧
    RegIs m .rbp (r.off 96)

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

/-- Region 2, the digest: from `b4` to `b11`. -/
def DigestSpec : Prop := RegionSpec (fun r ↦ r.AtDigest) b4Offset fun r st ↦
  st.pc = r.pc b11Offset ∧ r.AtCodeword st.data

/-- Region 3, the codeword: from `b11` to the chains at `b17` with the digits, or returned 0
without a codeword. -/
def CodewordSpec : Prop := RegionSpec Run.AtCodeword b11Offset fun r st ↦
  (codeword r.digest = none ∧ r.Done false st) ∨
    ∃ x, codeword r.digest = some x ∧ st.pc = r.pc b17Offset ∧ r.AtChains x st.data

/-- Region 4, the chains: from `b17` to `b55`, the ends at `1776`. -/
def ChainsSpec : Prop := ∀ x, RegionSpec (fun r ↦ r.AtChains x) b17Offset fun r st ↦
  st.pc = r.pc b55Offset ∧ r.AtLeaf (chainEnds r.pp r.e x r.sig.chainValues) st.data

/-- Region 5, the leaf: from `b55` to `b62`, the fold's level 0. -/
def LeafSpec : Prop := ∀ ends, RegionSpec (fun r ↦ r.AtLeaf ends) b55Offset fun r st ↦
  st.pc = r.pc b62Offset ∧ r.AtFold 0 (wotsLeafHash r.pp r.e ends) st.data

/-- Region 6, the fold: from `b62`, returned the comparison of the root with the key's. -/
def FoldSpec : Prop := ∀ leaf, RegionSpec (fun r ↦ r.AtFold 0 leaf) b62Offset fun r st ↦
  r.Done (root r.pp r.e r.sig.path leaf == r.pk.merkleRoot) st

end

end

end NativeRustcX64.XmssVerifyProof
