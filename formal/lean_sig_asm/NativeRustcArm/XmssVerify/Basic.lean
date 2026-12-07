module

public import NativeRustcArm.Code.Common.Finalize.Names
public import NativeRustcArm.Code.Common.KeccakF.Names
public import NativeRustcArm.Code.Common.Memcpy.Names
public import NativeRustcArm.Code.Common.Memset.Names
public import NativeRustcArm.Code.Common.Update.Names
public import NativeRustcArm.Rodata.Names

public import NativeRustcArm.Spec.Keccak
public import NativeRustcArm.Callees
public import NativeRustc.Xmss.SigMem
public import NativeRustcArm.Code.Xmss.XmssVerify

/-!
# `xmss_verify` on AArch64: its map, its frame, its regions

rustc compiles `rustc/xmss.rs`'s `xmss_verify(pk, msg, sig)` (blocks `b0` to `b63` of
`NativeRustcArm.Xmss.XmssVerify`, assembly `rustc/asm/signatures-aarch64.s`) with all of
`lean_xmss` inlined, the chains' hasher included; it calls `memcpy`, `memset`, `Hasher::update`,
`Hasher::finalize` and `keccak_f` only.

## The frame

The prologue stores X29, X30, X28 ... X19 at `SP₀ - 96` (`savedBytes`), probes and allocates
`4096 + 592` more bytes: the frame is the `frameSize = 4784` bytes from `base = SP₀ - 4784`, SP
stays `base`, X29 is `base + 4688`. The callees use `finalizeStack` bytes below `base`, the most of
the three (`xmssStack = 5360`). Offsets from `base`:

- `0`: the path's address `base + 1084`; `8`: the leaf index `e` as a word (both stored by `b12`).
- `16`: the public key's 32 bytes (the root at `16`, the parameter at `32`); X26 holds `base + 16`.
- `60`: the parsed signature in rustc's layout (`sigMem`, 1556 bytes): the chain values (1024) at
  `60`, the path (512) at `1084`, the randomizer (16) at `1596`, the leaf index (4) at `1612`.
  X20 holds `base + 60` and X22 `base + 1084` until the codeword.
- `1616`: hasher B (344 bytes: state, buffer at `1816`, `buf_len` at `1952`); during the parse, the
  path's bytes; in the leaf, the copy of the 64 ends (1024).
- `2640`: the 64 digits; in the fold, the node's address (16).
- `2704`: hasher A (344); during the parse, the chain values' bytes; the digest (16, out of 32);
  in the chains, the 64 chain ends (1024); in the leaf, the leaf's address; in the fold, the
  node's output.
- `3752`: a chain's current value (16). `3768`: a chain step's payload: the value, then the chain
  index (`3784`) and 8 zero bytes (`3792`).
- `3800`: the digest's address (16); in the chains, the clone of hasher B (buffer at `4000`,
  `buf_len` at `4136`); in the fold, the two children (32).
- `4144`: the leaf's output (32); `4184`: the leaf's hasher (344).
- `4528` (X25 until the leaf, X21 in the fold, `X29 - 160`): a chain step's address, then the
  inlined `finalize`'s 136-byte block; in the fold, the current node.
- `4688`: the saved registers (96).

## The regions

| region | what the code does | blocks (entry) |
| --- | --- | --- |
| Parse | prologue, stack probe, copy `pk` and the signature into the frame, two `memcpy` | `b0` to `b3` (`b0`) |
| Digest | address of type 12, `memset`, `update` x2, `memcpy` of the hasher, `update` x2, `finalize` | `b4` to `b10` (`b4`) |
| Codeword | SWAR popcount, compare with 133, the 64 two-bit digits | `b11` to `b14`, fail `b44` |
| Chains | 64 chains, each `3 - digit` steps of an inlined hasher | `b15` to `b43` (head `b16`, `.LXmssVerify_7`) |
| Leaf | `memcpy` of the 64 ends, `memset`, `update` x3, `finalize` | `b48` to `b54` (`b48`, `.LXmssVerify_28`) |
| Fold | 32 levels: children by bit `z` of `e`, address of type 3, `memset`, `update` x2, `memcpy`, `update`, `finalize`; then compare with the root | `b55` to `b62` (`b55`, `.LXmssVerify_29`) |
| Epilogue | restore and return | `b45` |
| Panics | `slice_index_fail`, never reached | `b46`, `b47`, `b63` |

The states between regions (`AtDigest`, `AtCodeword`, `AtChains`, `AtLeaf`, `AtFold`) hold the frame's
invariant, the inputs in the frame (`Inputs`), and the registers and slots the regions after them
read.
-/

namespace NativeRustcArm.XmssVerifyProof

open NativeRustc NativeRustc.Keccak NativeRustc.Xmss LeanVM.Protocol.KeccakHash Native.Keccak

@[expose] public section

/-! ## The frame -/

/-- The frame: the 96 bytes of saved registers and `4096 + 592`. -/
def frameSize : Nat := 96 + 4096 + 592

/-- The stack `xmss_verify` uses: its frame and the deepest callee's (`Hasher::finalize`). -/
def xmssStack : Nat := frameSize + finalizeStack

/-- The bytes the prologue saves at `SP₀ - 96`: X29, X30, X28, X27, ..., X19. -/
def savedBytes (m : MachineData) : List UInt8 :=
  wordsBytes ([XReg.X29, .X30, .X28, .X27, .X26, .X25, .X24, .X23, .X22, .X21, .X20, .X19].map
    m.regs.getXReg)

/-! ## A run -/

/-- A run of `xmss_verify`: the machine at its entry, the raw input byte slices (`pk`, `msg`,
`sig`) with their fixed lengths, and the function's placement. -/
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

/-- The frame's base, SP inside the function. -/
def base : BitVec 64 := r.m0.regs.SP.toBitVec - BitVec.ofNat 64 frameSize

/-- The frame's byte `off`. -/
def off (off : Nat) : BitVec 64 := r.base + BitVec.ofNat 64 off

/-- The stack area: the frame and the callees' stack below it. -/
def StackArea : BitVec 64 → Prop := InRange (stackBelow r.m0 xmssStack) xmssStack

/-- The public key pointer (`X0`). -/
def pkPtr : BitVec 64 := r.m0.regs.X0.toBitVec

/-- The message pointer (`X1`). -/
def msgPtr : BitVec 64 := r.m0.regs.X1.toBitVec

/-- The signature pointer (`X2`). -/
def sigPtr : BitVec 64 := r.m0.regs.X2.toBitVec

/-- The public key. -/
def pk : PublicKey := PublicKey.fromBytes r.pkB
/-- The parsed signature. -/
def sig : Signature := Signature.fromBytes r.sigB
/-- The public parameter. -/
def pp : List UInt8 := r.pk.publicParam
/-- The leaf index. -/
def e : UInt32 := r.sig.leafIndex
/-- The message digest. -/
def digest : List UInt8 := messageDigest r.pp r.e r.sig.randomizer r.msgB

/-! ## The run's facts -/

/-- **The precondition**: the stack, the round constants, and the three raw-byte input buffers
(`pk`, `msg`, `sig`) in place, apart from the stack. -/
def Pre [Labels] : Prop :=
  StackOk r.m0 xmssStack ∧ RcAt r.m0 xmssStack ∧
    BytesAt r.m0.dmem r.pkPtr r.pkB ∧ NoWrap r.pkPtr 32 ∧
    Apart r.pkPtr 32 (stackBelow r.m0 xmssStack) xmssStack ∧
    BytesAt r.m0.dmem r.msgPtr r.msgB ∧ NoWrap r.msgPtr 32 ∧
    Apart r.msgPtr 32 (stackBelow r.m0 xmssStack) xmssStack ∧
    BytesAt r.m0.dmem r.sigPtr r.sigB ∧ NoWrap r.sigPtr 1556 ∧
    Apart r.sigPtr 1556 (stackBelow r.m0 xmssStack) xmssStack

/-- **The frame's invariant**: SP and X29, the saved registers in place, no byte changed outside
the stack area, every mapped byte still mapped. -/
def Frame (m : MachineData) : Prop :=
  m.regs.SP.toBitVec = r.base ∧ (m.regs.getXReg .X29).toBitVec = r.off 4688 ∧
    BytesAt m.dmem (r.off 4688) (savedBytes r.m0) ∧ SameOutside r.m0.dmem m.dmem r.StackArea ∧
    Kept r.m0.dmem m.dmem

/-- Register `x` holds `v`. -/
def RegIs (m : MachineData) (x : XReg) (v : BitVec 64) : Prop := (m.regs.getXReg x).toBitVec = v

/-- The frame's 8 bytes at `off` hold `v`. -/
def WordAt (m : MachineData) (off : Nat) (v : UInt64) : Prop := BytesAt m.dmem (r.off off) (wordBytes v)

/-- The frame's address `a`, as a word. -/
def addr (off : Nat) : UInt64 := UInt64.ofBitVec (r.off off)

/-- The key and the parsed signature in the frame. -/
def Inputs (m : MachineData) : Prop :=
  BytesAt m.dmem (r.off 16) r.pkB ∧ BytesAt m.dmem (r.off 60) (sigMem r.sig)

/-- **Done**: returned to the caller with `v` in X0, no byte changed outside the stack area, its
registers and memory kept. -/
def Done (v : Bool) (st : MachineState) : Prop :=
  st.pc = retOf r.m0 ∧ st.data.regs.X0 = (if v then 1 else 0) ∧
    SameOutside r.m0.dmem st.data.dmem r.StackArea ∧ Saved r.m0 st.data

/-! ## The states between regions -/

/-- **At `b4`** (after the parse): X19 the message pointer, X20 the parsed signature `base + 60`,
X21 the leaf index, X22 the path `base + 1084`, X25 `base + 4528`, X26 the key `base + 16`. -/
def AtDigest (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ RegIs m .X19 r.msgPtr ∧ RegIs m .X20 (r.off 60) ∧
    RegIs m .X21 r.e.toUInt64.toBitVec ∧ RegIs m .X22 (r.off 1084) ∧ RegIs m .X25 (r.off 4528) ∧
    RegIs m .X26 (r.off 16)

/-- **At `b11`** (after the digest): the digest at `2704`; X21 the leaf index, X22 the path, X25
`base + 4528`, X26 the key. -/
def AtCodeword (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ BytesAt m.dmem (r.off 2704) r.digest ∧
    RegIs m .X21 r.e.toUInt64.toBitVec ∧ RegIs m .X22 (r.off 1084) ∧ RegIs m .X25 (r.off 4528) ∧
    RegIs m .X26 (r.off 16)

/-- **At `b16`, chain 0** of the codeword `x`, its 64 digits at `2640`: X10 the digits, X27 the
chain `0`, X28 hasher B's buffer `base + 1816`, X19 its clone's `base + 4000`, X23 `136`, X25
`base + 4528`, X26 the key; `0` the path's address, `8` the leaf index. -/
def AtChains (x : List UInt8) (m : MachineData) : Prop :=
  x.length = 64 ∧ r.Frame m ∧ r.Inputs m ∧ BytesAt m.dmem (r.off 2640) x ∧
    RegIs m .X10 (r.off 2640) ∧ RegIs m .X27 0 ∧ RegIs m .X28 (r.off 1816) ∧
    RegIs m .X19 (r.off 4000) ∧ RegIs m .X23 136 ∧ RegIs m .X25 (r.off 4528) ∧
    RegIs m .X26 (r.off 16) ∧ r.WordAt m 0 (r.addr 1084) ∧ r.WordAt m 8 r.e.toUInt64

/-- **At `b48`, the chain ends `ends`** at `2704`: X26 the key; `0` the path's address, `8` the
leaf index. -/
def AtLeaf (ends : List (List UInt8)) (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ BytesAt m.dmem (r.off 2704) ends.flatten ∧
    ends.flatten.length = 1024 ∧ RegIs m .X26 (r.off 16) ∧ r.WordAt m 0 (r.addr 1084) ∧
    r.WordAt m 8 r.e.toUInt64

/-- **At `b55`, level `z < 32`** with the current node `node` in X9 (its low 8 bytes) and X8: X23
the level, X24 the leaf index, X25 path node `z` `base + 1084 + 16 z`, X20 `1`, X22 `3`, X19
`base + 3800`, X21 `base + 4528`, X26 the key. -/
def AtFold (z : Nat) (node : List UInt8) (m : MachineData) : Prop :=
  z < 32 ∧ r.Frame m ∧ r.Inputs m ∧
    node = wordBytes (m.regs.getXReg .X9) ++ wordBytes (m.regs.getXReg .X8) ∧
    RegIs m .X23 (BitVec.ofNat 64 z) ∧ RegIs m .X24 r.e.toUInt64.toBitVec ∧
    RegIs m .X25 (r.off (1084 + 16 * z)) ∧ RegIs m .X20 1 ∧ RegIs m .X22 3 ∧
    RegIs m .X19 (r.off 3800) ∧ RegIs m .X21 (r.off 4528) ∧ RegIs m .X26 (r.off 16)

end Run

/-! ## The callees and the regions -/

section
variable [NativeRustcArm.Host]

/-- **A region**: placed at `r.k`, given the callees' contracts and the run's precondition, from
directive `j` of the function in a state `P r` the machine inevitably reaches `Q r`. -/
def RegionSpec (P : Run → MachineData → Prop) (j : Nat) (Q : Run → MachineState → Prop) : Prop :=
  ∀ r : Run, Placed Xmss.XmssVerify.code r.k → Callees → r.Pre → ∀ m, P r m →
    Eventually (step1 NativeRustcArm.Host.exe) (Q r) ⟨m, NativeRustcArm.Host.addrOf (r.k + j)⟩

/-- The pc of the function's directive `j`. -/
def Run.pc (r : Run) (j : Nat) : Int64 := NativeRustcArm.Host.addrOf (r.k + j)

/-- Region 1, the parse: from the entry to `b4`. -/
def ParseSpec : Prop :=
  RegionSpec (fun r m ↦ m = r.m0) NativeRustcArm.Xmss.XmssVerify.b0Offset fun r st ↦
    st.pc = r.pc NativeRustcArm.Xmss.XmssVerify.b4Offset ∧ r.AtDigest st.data

/-- Region 2, the message digest: from `b4` to `b11`. -/
def DigestSpec : Prop :=
  RegionSpec Run.AtDigest NativeRustcArm.Xmss.XmssVerify.b4Offset fun r st ↦
    st.pc = r.pc NativeRustcArm.Xmss.XmssVerify.b11Offset ∧ r.AtCodeword st.data

/-- Region 3, the codeword: returned `0` without one, or at `b16` with its digits. -/
def CodewordSpec : Prop :=
  RegionSpec Run.AtCodeword NativeRustcArm.Xmss.XmssVerify.b11Offset fun r st ↦
    (codeword r.digest = none ∧ r.Done false st) ∨
      ∃ x, codeword r.digest = some x ∧ st.pc = r.pc NativeRustcArm.Xmss.XmssVerify.b16Offset ∧
        r.AtChains x st.data

/-- Region 4, the chains: from `b16` to `b48` with the chain ends. -/
def ChainsSpec : Prop :=
  ∀ x, RegionSpec (fun r ↦ r.AtChains x) NativeRustcArm.Xmss.XmssVerify.b16Offset fun r st ↦
    st.pc = r.pc NativeRustcArm.Xmss.XmssVerify.b48Offset ∧
      r.AtLeaf (chainEnds r.pp r.e x r.sig.chainValues) st.data

/-- Region 5, the one-time leaf: from `b48` to `b55`, level 0 with the leaf. -/
def LeafSpec : Prop :=
  ∀ ends, RegionSpec (fun r ↦ r.AtLeaf ends) NativeRustcArm.Xmss.XmssVerify.b48Offset fun r st ↦
    st.pc = r.pc NativeRustcArm.Xmss.XmssVerify.b55Offset ∧
      r.AtFold 0 (wotsLeafHash r.pp r.e ends) st.data

/-- Region 6, the fold up the path: from `b55` at level 0, returned the comparison of the root
with the key's. -/
def FoldSpec : Prop :=
  ∀ leaf, RegionSpec (fun r ↦ r.AtFold 0 leaf) NativeRustcArm.Xmss.XmssVerify.b55Offset fun r st ↦
    r.Done (root r.pp r.e r.sig.path leaf == r.pk.merkleRoot) st

end

end

end NativeRustcArm.XmssVerifyProof
