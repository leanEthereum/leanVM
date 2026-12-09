module

public import NativeRustcX64.Code.Common.Finalize.Names
public import NativeRustcX64.Code.Common.Hash.Names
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

rustc compiles `rustc/xmss.rs`'s `xmss_verify` (blocks `b0` to `b84` of
`NativeRustcX64.Xmss.XmssVerify`, raw assembly `rustc/asm/signatures-x86_64.s`) with all of
`lean_xmss` inlined, a chain step's hasher included; it calls `memcpy`, `memset`,
`Hasher::update`, `Hasher::finalize`, `keccak256::hash` and `keccak_f` only.

## The frame

The prologue pushes RBP, R15, R14, R13, R12, RBX (48 bytes below the return address at `RSP₀`),
probes and allocates `4096 + 1544` more bytes: RSP stays `base = RSP₀ - 5688` (`frameSize`), the
saved registers are at `base + 5640` (`savedBytes`: RBX, R12, R13, R14, R15, RBP), the return
address at `base + 5688`. A call pushes its return address at `base - 8`; the callees use
`finalizeStack` bytes below it at most (`xmssStack`). The executor's frame: region 0 the frame
with the return address (`frameRegion` bytes from `base`, RSP `ptr 0 0`), region 1 the 16 bytes
below it, regions 2 and 3 the GOT slots of `memcpy` and `memset` (`Run.frameRegs`). Offsets from
`base` (`r.off`), the assembly's `N(%rsp)`:

- `8`: the message pointer (until the digest). `72`: the public key's 36 bytes (the root at `72`,
  `P` at `90`; R15 holds `base + 90`).
- `3400`: the parsed signature in rustc's layout (`sigMem`, 1894 bytes): the path at `3400`, the
  chain values at `3976`, the leaf index at `5272`, the randomizer at `5276`. While parsing, the
  chain values pass through `2104` and the path through `704`.
- `704`: the digest's input (randomizer, `P`, root, the framed context, the message: 118 bytes),
  copied to `2104` with `be32(e)` after it (122 bytes); `be32(e)` also at `68`. `360`: the digest
  (32 bytes). `168`: the digit sum `147` (`u32`). `208`: the leaf index (a word).
- `2032`: the 72 digits. A chain step: its hasher at `704` (buffer `904`, `buf_len` `1040`), the
  address at `186` (22 bytes), the clone at `360` (buffer `560`, `buf_len` `696`), the payload at
  `2000`, the last block at `224`, the value at `112`, the chain index at `176`. The chain ends at
  `2104` (1296 bytes).
- The leaf: the ends copied to `704`, the address at `2104`, the hasher at `5296`, the leaf at
  `136`. The fold: the node at `360` (then in registers and at `8`, `16`, `24`, `32`, `40`, `48`,
  `56`), the children at `224`, the address at `2032`, the hasher at `2104`, its clone at `704`;
  RBP the path's node, R12 the level.

## The blocks

`b0` prologue, the key to `72`, `e` to R14 and RBP; `b1` the chain values' copy (18 rounds of 4);
`b2` the path, `e` and the randomizer, `memcpy` of the chain values; `b3` `memcpy` of the path;
`b4` the digest's input, `memcpy`; `b5` `keccak256::hash`; `b6` the SWAR digit sum, compared
with 147 (else `b82`); `b7`; `b8` the digits (loop); `b9`; `b10` alignment; `b11` a chain's end
stored, the next chain or `b48`; `b12` a chain's head (digit 3: `b11`); `b13`; `b14` a step's
head, `memset`; `b15` `P` into the buffer; `b16`, `b17` its `keccak_f` (not taken); `b18` to
`b24` the address absorbed (`memcpy`), `b25`, `b26` its `keccak_f` (not taken); `b28` the clone
(`memcpy`); `b29` to `b35` the payload absorbed, `b36`, `b37` its `keccak_f` (not taken); `b39`
to `b43` the inlined `finalize` (`memcpy`, `memset`, `memcpy`, `keccak_f`); `b44` the next step
or `b45` the chain's end; `b19`, `b27`, `b30`, `b38` alignment. `b48` to `b53` the leaf
(`memcpy`, `memset`, `update` three times, `finalize`); `b54` the digit sum again; `b55` the leaf
loaded; `b56` to `b62` a fold level (`memset`, `update` twice, `memcpy`, `update`, `finalize`;
loop while R12 < 32); `b63` to `b80` the 18 bytes compared with the root (else `b82`); `b81`
RAX 1. `b82` RAX 0; `b83` the epilogue, `retq`. Panics `b46`, `b47`, `b84` (`slice_index_fail`),
not reached.

## The regions

1. **Parse** `b0` to `b3`. Exit: `AtDigest` at `b4`.
2. **Digest** `b4`, `b5`. Exit: `AtCodeword` at `b6`.
3. **Codeword** `b6` to `b9`, or `b82` without a codeword. Exit: `AtChains x` at `b12`.
4. **Chains** `b10` to `b47`. Exit: `AtLeaf ends` at `b48`.
5. **Leaf** `b48` to `b53`. Exit: `AtFold leaf` at `b54`.
6. **Fold** `b54` to `b81`, the comparison with the root included, then the epilogue.
7. **Epilogue** `b82`, `b83`.

Each region's statement is a `RegionSpec` below; `NativeRustcX64.XmssVerify.Compose` composes
them.
-/

namespace NativeRustcX64.XmssVerifyProof

open NativeRustc NativeRustc.Keccak NativeRustc.Xmss LeanVM.Protocol.KeccakHash Native.Keccak

@[expose] public section

/-! ## The frame -/

/-- The frame: the 48 bytes of pushed registers and `4096 + 1544`. -/
def frameSize : Nat := 48 + 4096 + 1544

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
  hpk : pkB.length = 36
  hmsg : msgB.length = 36
  hsig : sigB.length = 1894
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
def digest : List UInt8 := messageDigest r.sig.randomizer r.pp r.pk.merkleRoot r.e r.msgB

/-! ## The run's facts -/

/-- **The precondition**: the stack, the round constants, the key, message and signature buffers
apart from the stack, and the two loader-provided GOT slots. -/
def Pre [Labels] : Prop :=
  StackOk r.m0 xmssStack ∧ RcAt r.m0 xmssStack ∧
    BytesAt r.m0.dmem r.pkPtr r.pkB ∧ NoWrap r.pkPtr 36 ∧
    Apart r.pkPtr 36 (stackBelow r.m0 xmssStack) (xmssStack + 8) ∧
    BytesAt r.m0.dmem r.msgPtr r.msgB ∧ NoWrap r.msgPtr 36 ∧
    Apart r.msgPtr 36 (stackBelow r.m0 xmssStack) (xmssStack + 8) ∧
    BytesAt r.m0.dmem r.sigPtr r.sigB ∧ NoWrap r.sigPtr 1894 ∧
    Apart r.sigPtr 1894 (stackBelow r.m0 xmssStack) (xmssStack + 8) ∧
    GotAt r.m0 xmssStack [] ["memcpy", "memset"]

/-- **The frame's invariant**: RSP the base, the pushed registers in place, no byte changed
outside the stack area (the return address kept), every mapped byte still mapped. -/
def Frame (m : MachineData) : Prop :=
  rspOf m = r.base ∧ BytesAt m.dmem (r.off 5640) (savedBytes r.m0) ∧
    SameOutside r.m0.dmem m.dmem r.StackArea ∧ Kept r.m0.dmem m.dmem

/-- Register `x` holds `v`. -/
def RegIs (m : MachineData) (x : Reg64) (v : BitVec 64) : Prop := reg m x = v

/-- The frame's 8 bytes at `off` hold `v`. -/
def WordAt (m : MachineData) (off : Nat) (v : UInt64) : Prop := BytesAt m.dmem (r.off off) (wordBytes v)

/-- The leaf index as a register holds it (`movl`, zero-extended). -/
def eReg : BitVec 64 := BitVec.ofNat 64 r.e.toNat

/-- The key and the parsed signature in the frame. -/
def Inputs (m : MachineData) : Prop :=
  BytesAt m.dmem (r.off 72) r.pkB ∧ BytesAt m.dmem (r.off 3400) (sigMem r.sig)

/-- What the chains, the leaf and the fold keep: R15 `P`'s address, the digit sum `147` at `168`,
the leaf index as a word at `208`. -/
def Carry (m : MachineData) : Prop :=
  RegIs m .r15 (r.off 90) ∧ BytesAt m.dmem (r.off 168) (u32Bytes 147) ∧
    r.WordAt m 208 (UInt64.ofBitVec r.eReg)

/-- **Done**: returned to the caller, RSP 8 above, with `v` in RAX, no byte changed outside the
stack area, its registers and memory kept. -/
def Done (v : Bool) (st : MachineState) : Prop :=
  st.pc = retOf r.m0 ∧ rspOf st.data = rspOf r.m0 + 8#64 ∧
    reg st.data .rax = (if v then 1 else 0) ∧ SameOutside r.m0.dmem st.data.dmem r.StackArea ∧
    Saved r.m0 st.data

/-! ## The states between regions -/

/-- **At `b4`** (after the parse): RBX the signature's address, R12 the key's, R13 `memcpy`, R14
and RBP the leaf index, R15 `P`'s address; the message pointer at `8`. -/
def AtDigest [Labels] (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ RegIs m .rbx r.sigPtr ∧ RegIs m .r12 r.pkPtr ∧
    RegIs m .r13 (Labels.label "memcpy").toBitVec ∧ RegIs m .r14 r.eReg ∧ RegIs m .rbp r.eReg ∧
    RegIs m .r15 (r.off 90) ∧ r.WordAt m 8 (UInt64.ofBitVec r.msgPtr)

/-- **At `b6`**: the message digest at `360`, `be32(e)` at `68`, R13 `memcpy`, RBP the leaf
index, R15 `P`'s address. -/
def AtCodeword [Labels] (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ BytesAt m.dmem (r.off 360) r.digest ∧
    BytesAt m.dmem (r.off 68) (be32 r.e) ∧ RegIs m .r13 (Labels.label "memcpy").toBitVec ∧
    RegIs m .rbp r.eReg ∧ RegIs m .r15 (r.off 90)

/-- **At `b12`, chain 0**, the codeword's digits `x` at `2032`, `be32(e)` at `68`: RAX the chain,
R12 the step's hasher (`704`), R13 `memcpy`, R14 `memset`. -/
def AtChains [Labels] (x : List UInt8) (m : MachineData) : Prop :=
  x.length = 72 ∧ r.Frame m ∧ r.Inputs m ∧ r.Carry m ∧ BytesAt m.dmem (r.off 68) (be32 r.e) ∧
    BytesAt m.dmem (r.off 2032) x ∧ RegIs m .rax 0 ∧ RegIs m .r12 (r.off 704) ∧
    RegIs m .r13 (Labels.label "memcpy").toBitVec ∧ RegIs m .r14 (Labels.label "memset").toBitVec

/-- **At `b48`, the chain ends** at `2104`, `be32(e)` at `68`. -/
def AtLeaf (ends : List (List UInt8)) (m : MachineData) : Prop :=
  ends.flatten.length = 1296 ∧ r.Frame m ∧ r.Inputs m ∧ r.Carry m ∧
    BytesAt m.dmem (r.off 68) (be32 r.e) ∧ BytesAt m.dmem (r.off 2104) ends.flatten

/-- **At `b54`, the leaf** at `136`. -/
def AtFold (leaf : List UInt8) (m : MachineData) : Prop :=
  leaf.length = 18 ∧ r.Frame m ∧ r.Inputs m ∧ r.Carry m ∧ BytesAt m.dmem (r.off 136) leaf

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

/-- Region 4, the chains: from `b12` to `b48`, the ends at `2104`. -/
def ChainsSpec : Prop := ∀ x, RegionSpec (fun r ↦ r.AtChains x) b12Offset fun r st ↦
  st.pc = r.pc b48Offset ∧ r.AtLeaf (chainEnds r.pp r.e x r.sig.chainValues) st.data

/-- Region 5, the leaf: from `b48` to `b54`, the leaf at `136`. -/
def LeafSpec : Prop := ∀ ends, RegionSpec (fun r ↦ r.AtLeaf ends) b48Offset fun r st ↦
  st.pc = r.pc b54Offset ∧ r.AtFold (wotsLeafHash r.pp r.e ends) st.data

/-- Region 6, the fold: from `b54`, returned the comparison of the root with the key's. -/
def FoldSpec : Prop := ∀ leaf, RegionSpec (fun r ↦ r.AtFold leaf) b54Offset fun r st ↦
  r.Done (root r.pp r.e r.sig.path leaf == r.pk.merkleRoot) st

end

end

end NativeRustcX64.XmssVerifyProof
