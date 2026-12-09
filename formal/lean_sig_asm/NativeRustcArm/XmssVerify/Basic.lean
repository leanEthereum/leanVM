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
public import NativeRustcArm.Code.Xmss
public import NativeRustcArm.Code.Xmss.XmssVerify

/-!
# `xmss_verify` on AArch64: its map, its frame, its regions

rustc compiles `rustc/xmss.rs`'s `xmss_verify(pk, msg, sig)` (blocks `b0` to `b76` of
`NativeRustcArm.Xmss.XmssVerify`, assembly `rustc/asm/signatures-aarch64.s`) with all of
`lean_xmss` inlined, the chains' hasher included; it calls `memcpy`, `memset`, `Hasher::update`,
`Hasher::finalize`, `keccak256::hash`, `keccak_f` and `slice_index_fail` (never reached). It reads
`FRAME` from rustc's data at `framedContextLabel` (`framedContext_data`), which `Pre` requires in
place.

## The frame

The prologue stores X29, X30, X28 ... X19 at `SP₀ - 96` (`savedBytes`), probes and allocates
`4096 + 1472` more bytes: the frame is the `frameSize = 5664` bytes from `base = SP₀ - 5664`, SP
stays `base`, X29 is `base + 5568`. The callees use at most `hashStack` bytes below `base`
(`xmssStack = 6256`). Offsets from `base`:

- `0`: the leaf index `e` as a word (stored by `b6`, loaded into X27 by `b47`); `8`: the chain
  values' address `base + 640` (stored by `b2`); `16`: a chain's index, big-endian (`b11`);
  `20`: `e` big-endian (`b4`).
- `24`: the public key's 36 bytes (the root at `24`, the parameter at `42`).
- `64`: the parsed signature in rustc's layout (`sigMem`, 1894 bytes): the path (576) at `64`, the
  chain values (1296) at `640`, the leaf index (4) at `1936`, the randomizer (18) at `1940`.
- `1960`: hasher A (344 bytes: state, buffer at `2160`, `buf_len` at `2296`); during the parse, the
  path's bytes; in the digest, the input's first 118 bytes; in the leaf, the copy of the 72 ends
  (1296); in the fold, the copy of the node's hasher.
- `3256`: the 72 digits; in the fold, the node's address (22).
- `3328`: during the parse, the chain values' bytes; the digest's input (122); in the chains, the
  72 chain ends (1296); in the leaf, the leaf's address (22); in the fold, the node's hasher (344)
  and its output (32).
- `4624`: the leaf's output (32); `4656`: the leaf's hasher (344).
- `5000`: a chain's current value (18); `5024`: a chain step's payload (18).
- `5056` (X23): a chain step's address (22).
- `5080`: the digest (32); in the chains, the clone of hasher A (buffer at `5280`, `buf_len` at
  `5416`); in the fold, the current node (18).
- `5424` (`X29 - 144`): the inlined `finalize`'s 136-byte block; in the fold, the two children
  (36).
- `5568`: the saved registers (96).

## The blocks

| blocks | what the code does |
| --- | --- |
| `b0` | prologue, stack probe, the key into the frame |
| `b1` (`.LXmssVerify_1`) | the 72 chain values' bytes to `3328`, 18 a pass |
| `b2`, `b3` | the path's bytes, the leaf index and the randomizer; `memcpy` of the chain values and the path into the parsed signature |
| `b4` | the digest's input `R ‖ P ‖ root ‖ FRAME ‖ M ‖ BE32(e)` at `3328`, `keccak256::hash` of its 122 bytes into `5080` |
| `b5` | SWAR popcount of the three lanes, compare with 147 (to `b74`) |
| `b6`, `b7` (`.LXmssVerify_4`), `b8` | `e` to `0`; the 72 digits, four a byte; the chains' registers |
| `b9` (`.LXmssVerify_6`) | a chain's end to `3328 + 18 i`, the next chain, after the last to `b41` |
| `b10` (`.LXmssVerify_7`) | a chain's head: its value from the signature, to `b9` if its digit is `3` |
| `b11` to `b38` | a chain step: address, `memset` of hasher A, its inlined update with `P`, the address and the value (`b16` to `b32`, `keccak_f` on a full buffer), the inlined finalize (`b33` to `b36`), the next step (`b37`) |
| `b39`, `b40`, `b76` | `slice_index_fail`, never reached |
| `b41` (`.LXmssVerify_27`) to `b47` | the leaf: `memcpy` of the ends, address of type 1, `memset`, `update` x3, `finalize`; its 18 bytes into registers, `e` into X27 |
| `b48` (`.LXmssVerify_28`) to `b54` | a fold level: children by bit `z` of `e`, address of type 2, `memset`, `update` x2, `memcpy`, `update`, `finalize`; 32 levels |
| `b55` to `b73` | the root compared with the key's, byte by byte (to `b74`); `1` in X0 |
| `b74` (`.LXmssVerify_48`) | `0` in X0 |
| `b75` (`.LXmssVerify_49`) | restore and return |

## The regions

| region | blocks (entry) |
| --- | --- |
| Parse | `b0` to `b3` (`b0`) |
| Digest | `b4` (`b4`) |
| Codeword | `b5` to `b8`, fail `b74` (`b5`) |
| Chains | `b9` to `b40` (head `b10`) |
| Leaf | `b41` to `b47` (`b41`) |
| Fold | `b48` to `b75` (`b48`) |

The states between regions (`AtDigest`, `AtCodeword`, `AtChains`, `AtLeaf`, `AtFold`) hold the
frame's invariant, the inputs in the frame (`Inputs`), and the registers and slots the regions after
them read.
-/

namespace NativeRustcArm.XmssVerifyProof

open NativeRustc NativeRustc.Keccak NativeRustc.Xmss LeanVM.Protocol.KeccakHash Native.Keccak

@[expose] public section

/-! ## The frame -/

/-- The frame: the 96 bytes of saved registers and `4096 + 1472`. -/
def frameSize : Nat := 96 + 4096 + 1472

/-- The stack `xmss_verify` uses: its frame and the deepest callee's (`keccak256::hash`). -/
def xmssStack : Nat := frameSize + hashStack

/-- The bytes the prologue saves at `SP₀ - 96`: X29, X30, X28, X27, ..., X19. -/
def savedBytes (m : MachineData) : List UInt8 :=
  wordsBytes ([XReg.X29, .X30, .X28, .X27, .X26, .X25, .X24, .X23, .X22, .X21, .X20, .X19].map
    m.regs.getXReg)

/-- The registers that hold a fold level's current node, its bytes `0` to `17` (`b47`, `b54`). -/
def nodeRegs : List XReg :=
  [.X6, .X5, .X4, .X3, .X1, .X18, .X17, .X16, .X15, .X13, .X11, .X2, .X0, .X12, .X9, .X14, .X10, .X8]

/-- The label of `FRAME` (`0 | 26 | CONTEXT`, 28 bytes) in rustc's data, which `b4` loads. -/
def framedContextLabel : String := ".Lanon.c48eeebe51df58ee18da8956fd5a3c7c.0"

/-- The address of `FRAME`. -/
def framedContextAddr [Labels] : BitVec 64 := (label framedContextLabel).toBitVec

/-! ## A run -/

/-- A run of `xmss_verify`: the machine at its entry, the raw input byte slices (`pk`, `msg`,
`sig`) with their fixed lengths, and the function's placement. -/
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
def digest : List UInt8 := messageDigest r.sig.randomizer r.pp r.pk.merkleRoot r.e r.msgB

/-! ## The run's facts -/

/-- **The precondition**: the stack, the round constants, the three raw-byte input buffers
(`pk`, `msg`, `sig`) and `FRAME` at its label in place, apart from the stack. -/
def Pre [Labels] : Prop :=
  StackOk r.m0 xmssStack ∧ RcAt r.m0 xmssStack ∧
    BytesAt r.m0.dmem r.pkPtr r.pkB ∧ NoWrap r.pkPtr 36 ∧
    Apart r.pkPtr 36 (stackBelow r.m0 xmssStack) xmssStack ∧
    BytesAt r.m0.dmem r.msgPtr r.msgB ∧ NoWrap r.msgPtr 36 ∧
    Apart r.msgPtr 36 (stackBelow r.m0 xmssStack) xmssStack ∧
    BytesAt r.m0.dmem r.sigPtr r.sigB ∧ NoWrap r.sigPtr 1894 ∧
    Apart r.sigPtr 1894 (stackBelow r.m0 xmssStack) xmssStack ∧
    BytesAt r.m0.dmem framedContextAddr frame ∧ NoWrap framedContextAddr 28 ∧
    Apart framedContextAddr 28 (stackBelow r.m0 xmssStack) xmssStack

/-- **The frame's invariant**: SP and X29, the saved registers in place, no byte changed outside
the stack area, every mapped byte still mapped. -/
def Frame (m : MachineData) : Prop :=
  m.regs.SP.toBitVec = r.base ∧ (m.regs.getXReg .X29).toBitVec = r.off 5568 ∧
    BytesAt m.dmem (r.off 5568) (savedBytes r.m0) ∧ SameOutside r.m0.dmem m.dmem r.StackArea ∧
    Kept r.m0.dmem m.dmem

/-- Register `x` holds `v`. -/
def RegIs (m : MachineData) (x : XReg) (v : BitVec 64) : Prop := (m.regs.getXReg x).toBitVec = v

/-- The frame's 8 bytes at `off` hold `v`. -/
def WordAt (m : MachineData) (off : Nat) (v : UInt64) : Prop := BytesAt m.dmem (r.off off) (wordBytes v)

/-- The frame's address `a`, as a word. -/
def addr (off : Nat) : UInt64 := UInt64.ofBitVec (r.off off)

/-- The key and the parsed signature in the frame. -/
def Inputs (m : MachineData) : Prop :=
  BytesAt m.dmem (r.off 24) r.pkB ∧ BytesAt m.dmem (r.off 64) (sigMem r.sig)

/-- **Done**: returned to the caller with `v` in X0, no byte changed outside the stack area, its
registers and memory kept. -/
def Done (v : Bool) (st : MachineState) : Prop :=
  st.pc = retOf r.m0 ∧ st.data.regs.X0 = (if v then 1 else 0) ∧
    SameOutside r.m0.dmem st.data.dmem r.StackArea ∧ Saved r.m0 st.data

/-! ## The states between regions -/

/-- **At `b4`** (after the parse): X19 the message pointer, X20 the key pointer, X21 the signature
pointer, X24 the key's parameter `pk + 18`, X25 the leaf index, X22 `base + 1960`, X23
`base + 5056`, X28 `base + 3256`; `8` the chain values' address. -/
def AtDigest (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ RegIs m .X19 r.msgPtr ∧ RegIs m .X20 r.pkPtr ∧
    RegIs m .X21 r.sigPtr ∧ RegIs m .X24 (r.pkPtr + 18) ∧ RegIs m .X25 r.e.toUInt64.toBitVec ∧
    RegIs m .X22 (r.off 1960) ∧ RegIs m .X23 (r.off 5056) ∧ RegIs m .X28 (r.off 3256) ∧
    r.WordAt m 8 (r.addr 640)

/-- **At `b5`** (after the digest): the digest at `5080`; X25 the leaf index, X23 `base + 5056`,
X28 `base + 3256`; `8` the chain values' address, `20` the leaf index big-endian. -/
def AtCodeword (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ BytesAt m.dmem (r.off 5080) r.digest ∧
    RegIs m .X25 r.e.toUInt64.toBitVec ∧ RegIs m .X23 (r.off 5056) ∧ RegIs m .X28 (r.off 3256) ∧
    r.WordAt m 8 (r.addr 640) ∧ BytesAt m.dmem (r.off 20) (be32 r.e)

/-- **At `b10`, chain 0** of the codeword `x`, its 72 digits at `3256`: X27 the chain `0`, X10 the
digits `base + 3256`, X12 `18`, X26 hasher A's buffer `base + 2160`, X19 its clone's `base + 5280`,
X24 `136`, X23 `base + 5056`, X28 `base + 3256`; `0` the leaf index, `8` the chain values' address,
`20` the leaf index big-endian. -/
def AtChains (x : List UInt8) (m : MachineData) : Prop :=
  x.length = 72 ∧ r.Frame m ∧ r.Inputs m ∧ BytesAt m.dmem (r.off 3256) x ∧
    RegIs m .X27 0 ∧ RegIs m .X10 (r.off 3256) ∧ RegIs m .X12 18 ∧ RegIs m .X26 (r.off 2160) ∧
    RegIs m .X19 (r.off 5280) ∧ RegIs m .X24 136 ∧ RegIs m .X23 (r.off 5056) ∧
    RegIs m .X28 (r.off 3256) ∧ r.WordAt m 0 r.e.toUInt64 ∧ r.WordAt m 8 (r.addr 640) ∧
    BytesAt m.dmem (r.off 20) (be32 r.e)

/-- **At `b41`, the chain ends `ends`** at `3328`: X23 `base + 5056`, X28 `base + 3256`; `0` the
leaf index, `20` the leaf index big-endian. -/
def AtLeaf (ends : List (List UInt8)) (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ BytesAt m.dmem (r.off 3328) ends.flatten ∧
    ends.flatten.length = 1296 ∧ RegIs m .X23 (r.off 5056) ∧ RegIs m .X28 (r.off 3256) ∧
    r.WordAt m 0 r.e.toUInt64 ∧ BytesAt m.dmem (r.off 20) (be32 r.e)

/-- **At `b48`, level `z < 32`** with the current node `node` byte by byte in `nodeRegs`: X20 the
level, X27 the leaf index, X22 path node `z` `base + 64 + 18 z`, X19 `1`, X25 `2`, X21
`base + 5424`, X23 `base + 5056`, X24 `base + 5080`, X26 the key `base + 24`, X28 `base + 3256`. -/
def AtFold (z : Nat) (node : List UInt8) (m : MachineData) : Prop :=
  z < 32 ∧ r.Frame m ∧ r.Inputs m ∧ nodeRegs.map m.regs.getXReg = node.map UInt8.toUInt64 ∧
    RegIs m .X20 (BitVec.ofNat 64 z) ∧ RegIs m .X27 r.e.toUInt64.toBitVec ∧
    RegIs m .X22 (r.off (64 + 18 * z)) ∧ RegIs m .X19 1 ∧ RegIs m .X25 2 ∧
    RegIs m .X21 (r.off 5424) ∧ RegIs m .X23 (r.off 5056) ∧ RegIs m .X24 (r.off 5080) ∧
    RegIs m .X26 (r.off 24) ∧ RegIs m .X28 (r.off 3256)

end Run

/-- The table rustc's data holds at `framedContextLabel` is `FRAME`. -/
theorem framedContext_data :
    dataAt framedContextLabel NativeRustcArm.Xmss.rodata = some frame := by
  decide +kernel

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

/-- Region 2, the message digest: from `b4` to `b5`. -/
def DigestSpec : Prop :=
  RegionSpec Run.AtDigest NativeRustcArm.Xmss.XmssVerify.b4Offset fun r st ↦
    st.pc = r.pc NativeRustcArm.Xmss.XmssVerify.b5Offset ∧ r.AtCodeword st.data

/-- Region 3, the codeword: returned `0` without one, or at `b10` with its digits. -/
def CodewordSpec : Prop :=
  RegionSpec Run.AtCodeword NativeRustcArm.Xmss.XmssVerify.b5Offset fun r st ↦
    (codeword r.digest = none ∧ r.Done false st) ∨
      ∃ x, codeword r.digest = some x ∧ st.pc = r.pc NativeRustcArm.Xmss.XmssVerify.b10Offset ∧
        r.AtChains x st.data

/-- Region 4, the chains: from `b10` to `b41` with the chain ends. -/
def ChainsSpec : Prop :=
  ∀ x, RegionSpec (fun r ↦ r.AtChains x) NativeRustcArm.Xmss.XmssVerify.b10Offset fun r st ↦
    st.pc = r.pc NativeRustcArm.Xmss.XmssVerify.b41Offset ∧
      r.AtLeaf (chainEnds r.pp r.e x r.sig.chainValues) st.data

/-- Region 5, the one-time leaf: from `b41` to `b48`, level 0 with the leaf. -/
def LeafSpec : Prop :=
  ∀ ends, RegionSpec (fun r ↦ r.AtLeaf ends) NativeRustcArm.Xmss.XmssVerify.b41Offset fun r st ↦
    st.pc = r.pc NativeRustcArm.Xmss.XmssVerify.b48Offset ∧
      r.AtFold 0 (wotsLeafHash r.pp r.e ends) st.data

/-- Region 6, the fold up the path: from `b48` at level 0, returned the comparison of the root
with the key's. -/
def FoldSpec : Prop :=
  ∀ leaf, RegionSpec (fun r ↦ r.AtFold 0 leaf) NativeRustcArm.Xmss.XmssVerify.b48Offset fun r st ↦
    r.Done (root r.pp r.e r.sig.path leaf == r.pk.merkleRoot) st

end

end

end NativeRustcArm.XmssVerifyProof
