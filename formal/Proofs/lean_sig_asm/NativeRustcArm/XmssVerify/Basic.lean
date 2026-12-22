module

public import Bridge.NativeRustcArm.Code.Common.Finalize.Names
public import Bridge.NativeRustcArm.Code.Common.KeccakF.Names
public import Bridge.NativeRustcArm.Code.Common.Memcpy.Names
public import Bridge.NativeRustcArm.Code.Common.Memset.Names
public import Bridge.NativeRustcArm.Code.Common.Update.Names
public import Bridge.NativeRustcArm.Rodata.Names

public import NativeRustcArm.Spec.Keccak
public import NativeRustcArm.Callees
public import NativeRustc.Xmss.SigMem
public import Bridge.NativeRustcArm.Code.Xmss
public import Bridge.NativeRustcArm.Code.Xmss.XmssVerify
public meta import Bridge.NativeRustcArm.Code.Xmss
public meta import NativeRustc.Xmss.Model

/-!
# `xmss_verify` on AArch64: its map, its frame, its regions

rustc compiles `rustc/xmss.rs`'s `xmss_verify(pk, msg, sig)` (blocks `b0` to `b75` of
`NativeRustcArm.Xmss.XmssVerify`, assembly `rustc/asm/signatures-aarch64.s`) with all of
`lean_xmss` inlined, the chains' hasher included; it calls `memcpy`, `memset`, `Hasher::update`,
`Hasher::finalize`, `keccak256::hash`, `keccak_f` and `slice_index_fail` (never reached). The
arguments are the key (X0), the message (X1) and the signature (X2), whose first four bytes are
the leaf index (big-endian). It reads the first 16 bytes of `FRAME` from rustc's data at `framedContextLabel`
(`framedContext_data`), which `Pre` requires in place, and writes the last four as an immediate.

## The frame

The prologue stores X29, X30, X28 ... X19 at `SP₀ - 96` (`savedBytes`), probes and allocates
`4096 + 2416` more bytes with a probe each: the frame is the `frameSize = 6608` bytes from
`base = SP₀ - 6608`, SP stays `base`, X29 is `base + 6512`. The callees use at most `hashStack`
bytes below `base` (`xmssStack = 7200`). Offsets from `base`:

- `8`: the leaf index `e` zero-extended to 8 bytes (`b2`, read back by `b45`); `448`: the chain
  values' address `base + 1152` (`b2`); `456`: a chain's index big-endian (4, `b11`); `468`: the
  signature's first four bytes, `e` big-endian (4, `b0`).
- `16` to `456`: spill slots of 8 bytes for the codeword's digits (`b7` writes, `b8` reads back to
  `2776`); `440` and `456` among them, `456` also a chain's big-endian index later.
- `472`: the public key in rustc's layout (`keyMem`, 40 bytes): the root at `472`, the parameter
  `P` at `492`.
- `512`: the parsed signature in rustc's layout (`sigMem`, 2264 bytes): the path (640) at `512`, the
  chain values (1600) at `1152`, the leaf index (4) at `2752`, the randomizer (20) at `2756`.
- `2776`: the 80 digits of the codeword (80, from `b8`); in the fold, the node's address (22).
- `2856`: during the parse, the path's bytes (640); the digest input's staging copy (124, `b4`); in
  the chains, hasher A (344: state, buffer at `3056`, `buf_len` at `3192`); in the leaf, the copy of
  the chain ends (1600); in the fold, the two children (40).
- `4456`: during the parse, the chain values' bytes (1600); the digest's input (124); in the
  codeword and the chains, the 80 digits and then the chain ends (20 each, 1600); in the leaf and
  the fold, hasher B (344).
- `6056`: the leaf's output (32).
- `6088`: a chain's current value (20); `6112`: a chain step's payload (20); `6136`: the step's
  position (8); `6144` (`X24`): a chain step's address (22).
- `6168`: the digest (32, X19 in the digest and the codeword); in the chains, the inlined finalize's
  state (200); in the leaf, the leaf's address (22); in the fold, the current node (20, X21).
- `6368` (`X29 - 144`): the inlined finalize's 136-byte block; in the fold, the node's output (32).
- `6512`: the saved registers (96).

## The blocks

| blocks | what the code does |
| --- | --- |
| `b0` | prologue, the two stack probes, the key into the frame, the signature's first four bytes (`BE32(e)`) to `468`, the entry's registers |
| `b1` (`.LXmssVerify_1`) | the 80 chain values' bytes (from the signature's byte 24) to `4456`, 20 a pass |
| `b2`, `b3` | the path's bytes (from the signature's byte 1624) to `2856`, `BE32(e)` from `468` into X25, `e` (its `REV`) to `8` and with the randomizer into `sigMem`; `memcpy` of the chain values to `1152`, of the path to `512` |
| `b4` | the digest's input `R ‖ P ‖ root ‖ FRAME ‖ M ‖ BE32(e)` at `4456`, `keccak256::hash` of its 124 bytes into `6168` |
| `b5`, `b6` (`.LXmssVerify_3`) | the 80 digits, four a byte, to `4456` (to `b7`) |
| `b7` | the digits' sum, compared with 160 (to `b73`), the digits spilled to `16` .. `456` |
| `b8` | the 80 digits from the spill slots to `2776`, the chains' registers, to `b10` |
| `b9` (`.LXmssVerify_6`) | a chain's end to `4456 + 20 i`, the next chain, after the last to `b39` |
| `b10` (`.LXmssVerify_7`) | a chain's head: its value from the signature to `6088`, to `b9` if its digit is `3` |
| `b11` | the chain's index big-endian to `456` |
| `b12` (`.LXmssVerify_9`) to `b36` | a chain step: payload, address and `memset` of hasher A (`b12`), its inlined update with `P` (`b13` to `b15`), the address (`b16` to `b23`) and the payload (`b24` to `b31`), each in chunks with `memcpy` and `keccak_f` on a full buffer, the inlined finalize (`b32` to `b35`), the next step (`b36`) |
| `b37` | after the last step, to `b9` |
| `b38` (`.LXmssVerify_25`), `b75` (`.LXmssVerify_51`) | `slice_index_fail`, never reached |
| `b39` (`.LXmssVerify_26`) to `b45` | the leaf: `memcpy` of the ends to `2856`, address of type 1, `memset` of hasher B, `update` x3 (`b41` sets X28 `base + 472`, `b42` sets X21 `base + 6168`), `finalize`; its 20 bytes into registers, `e` from `8` into X20 |
| `b46` (`.LXmssVerify_27`) to `b51` | a fold level: node and children by bit `z` of `e`, address of type 2, `memset`, `update` x3, `finalize`; 32 levels |
| `b52` to `b71` | the root compared with the key's, byte by byte (to `b73`) |
| `b72` | `1` in X0, to `b74` |
| `b73` (`.LXmssVerify_49`) | `0` in X0 |
| `b74` (`.LXmssVerify_50`) | restore and return |

## The regions

| region | blocks (entry) |
| --- | --- |
| Parse | `b0` to `b3` (`b0`) |
| Digest | `b4` (`b4`) |
| Codeword | `b5` to `b8`, fail `b73` (`b5`) |
| Chains | `b9` to `b38`, `b75` (head `b10`) |
| Leaf | `b39` to `b45` (`b39`) |
| Fold | `b46` to `b72`, `b74` (`b46`) |

The states between regions (`AtDigest`, `AtCodeword`, `AtChains`, `AtLeaf`, `AtFold`) hold the
frame's invariant, the inputs in the frame (`Inputs`), and the registers and slots the regions after
them read.

## The registers

- Entry: X0 the key, X1 the message, X2 the signature. After `b0`: X19 the message, X20 the key
  (its parameter `P`), X21 the signature, X22 `pk + 20` (the root), X23 `base + 6144`, X26
  `base + 2856`, X29 `base + 6512`.
- `b2` also sets X24 `base + 4456` and X25 the signature's first four bytes (`BE32(e)` read
  little-endian). At `b4` they all hold (`AtDigest`); `b4` sets X19 `base + 6168`.
- At `b5` (`AtCodeword`) X19 `base + 6168`, X23 `base + 6144`, X24 `base + 4456`, X26 `base + 2856`.
- At `b10` (`AtChains`, chain `i`): X28 the chain `i`, X10 `base + 2776`, X12 `20`, X19 `base +
  3056` (the buffer), X23 `base + 6144`, X24 `136`, X26 `base + 2856`; a chain step uses X27 for
  the digit and the step, X22 for hasher A's `buf_len`.
- At `b39` (`AtLeaf`): X23 `base + 6144`, X26 `base + 2856`; `8` holds `e`.
- At `b46` (`AtFold`, level `z`): X22 `z`, X20 `e`, X24 the path node `base + 512 + 20 z`, X25 `2`,
  X19 `base + 2856`, X28 the key `base + 472`, X21 `base + 6168`, X23 `base + 6144`, X26
  `base + 2776`; the current node's bytes `0` to `19` in `nodeRegs`.
-/

namespace NativeRustcArm.XmssVerifyProof

open NativeRustc NativeRustc.Keccak NativeRustc.Xmss LeanVM.Protocol.KeccakHash Native.Keccak

@[expose] public section

/-! ## The frame -/

/-- The frame: the 96 bytes of saved registers and `4096 + 2416`. -/
def frameSize : Nat := 96 + 4096 + 2416

/-- The stack `xmss_verify` uses: its frame and the deepest callee's (`keccak256::hash`). -/
def xmssStack : Nat := frameSize + hashStack

/-- The bytes the prologue saves at `SP₀ - 96`: X29, X30, X28, X27, ..., X19. -/
def savedBytes (m : MachineData) : List UInt8 :=
  wordsBytes ([XReg.X29, .X30, .X28, .X27, .X26, .X25, .X24, .X23, .X22, .X21, .X20, .X19].map
    m.regs.getXReg)

/-- The registers that hold a fold level's current node, its bytes `0` to `19` (`b45`, `b51`). -/
def nodeRegs : List XReg :=
  [.X27, .X7, .X6, .X5, .X4, .X3, .X2, .X1, .X0, .X18, .X17, .X16, .X15, .X14, .X13, .X10, .X9, .X12,
    .X11, .X8]

/-- The label of `FRAME` (`0 | 18 | CONTEXT`, 20 bytes) in rustc's data, whose first 16 bytes `b4`
loads. -/
def framedContextLabel : String := ".Lanon.810959939c50a2dc974efe8625271b19.0"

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
  hpk : pkB.length = 40
  hmsg : msgB.length = 40
  hsig : sigB.length = 2264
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
/-- The leaf index: the signature's first four bytes. -/
def e : UInt32 := r.sig.leafIndex
/-- The public parameter. -/
def pp : List UInt8 := r.pk.publicParam
/-- The message digest. -/
def digest : List UInt8 := messageDigest r.sig.randomizer r.pp r.pk.merkleRoot r.e r.msgB

/-! ## The run's facts -/

/-- **The precondition**: the stack, the round constants, the three raw-byte input buffers
(`pk`, `msg`, `sig`) and the first 16 bytes of `FRAME` at its label in place, apart from the stack. -/
def Pre [Labels] : Prop :=
  StackOk r.m0 xmssStack ∧ RcAt r.m0 xmssStack ∧
    BytesAt r.m0.dmem r.pkPtr r.pkB ∧ NoWrap r.pkPtr 40 ∧
    Apart r.pkPtr 40 (stackBelow r.m0 xmssStack) xmssStack ∧
    BytesAt r.m0.dmem r.msgPtr r.msgB ∧ NoWrap r.msgPtr 40 ∧
    Apart r.msgPtr 40 (stackBelow r.m0 xmssStack) xmssStack ∧
    BytesAt r.m0.dmem r.sigPtr r.sigB ∧ NoWrap r.sigPtr 2264 ∧
    Apart r.sigPtr 2264 (stackBelow r.m0 xmssStack) xmssStack ∧
    BytesAt r.m0.dmem framedContextAddr (frame.take 16) ∧ NoWrap framedContextAddr 16 ∧
    Apart framedContextAddr 16 (stackBelow r.m0 xmssStack) xmssStack

/-- **The frame's invariant**: SP and X29, the saved registers in place, no byte changed outside
the stack area, every mapped byte still mapped. -/
def Frame (m : MachineData) : Prop :=
  m.regs.SP.toBitVec = r.base ∧ (m.regs.getXReg .X29).toBitVec = r.off 6512 ∧
    BytesAt m.dmem (r.off 6512) (savedBytes r.m0) ∧ SameOutside r.m0.dmem m.dmem r.StackArea ∧
    Kept r.m0.dmem m.dmem

/-- Register `x` holds `v`. -/
def RegIs (m : MachineData) (x : XReg) (v : BitVec 64) : Prop := (m.regs.getXReg x).toBitVec = v

/-- The frame's 8 bytes at `off` hold `v`. -/
def WordAt (m : MachineData) (off : Nat) (v : UInt64) : Prop := BytesAt m.dmem (r.off off) (wordBytes v)

/-- The frame's address `a`, as a word. -/
def addr (off : Nat) : UInt64 := UInt64.ofBitVec (r.off off)

/-- The key in rustc's layout (`LeanXmssPublicKey`): the root, then the public parameter. -/
def keyMem : List UInt8 := r.pk.merkleRoot ++ r.pp

/-- The key and the parsed signature in the frame. -/
def Inputs (m : MachineData) : Prop :=
  BytesAt m.dmem (r.off 472) r.keyMem ∧ BytesAt m.dmem (r.off 512) (sigMem r.sig)

/-- **Done**: returned to the caller with `v` in X0, no byte changed outside the stack area, its
registers and memory kept. -/
def Done (v : Bool) (st : MachineState) : Prop :=
  st.pc = retOf r.m0 ∧ st.data.regs.X0 = (if v then 1 else 0) ∧
    SameOutside r.m0.dmem st.data.dmem r.StackArea ∧ Saved r.m0 st.data

/-! ## The states between regions -/

/-- The frame's 8 bytes at `off` hold `v` zero-extended to 64 bits (a 32-bit value `str` as `X`). -/
def Word32At (m : MachineData) (off : Nat) (v : UInt32) : Prop :=
  r.WordAt m off v.toUInt64

/-- **At `b4`** (after the parse): X19 the message pointer, X20 the key pointer (its parameter),
X21 the signature pointer, X22 the key's root `pk + 20`, X23 `base + 6144`, X24 `base + 4456`, X25
the leaf index's big-endian bytes read little-endian, X26 `base + 2856`; `8` the leaf index
(zero-extended), `448` the chain values' address, `468` the leaf index big-endian. -/
def AtDigest (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ RegIs m .X19 r.msgPtr ∧ RegIs m .X20 r.pkPtr ∧
    RegIs m .X21 r.sigPtr ∧ RegIs m .X22 (r.pkPtr + 20) ∧ RegIs m .X23 (r.off 6144) ∧
    RegIs m .X24 (r.off 4456) ∧ RegIs m .X25 (BitVec.ofNat 64 (u32Of (be32 r.e)).toNat) ∧
    RegIs m .X26 (r.off 2856) ∧ r.Word32At m 8 r.e ∧ r.WordAt m 448 (r.addr 1152) ∧
    BytesAt m.dmem (r.off 468) (be32 r.e)

/-- **At `b5`** (after the digest): the digest at `6168`; X19 `base + 6168`, X23 `base + 6144`, X24
`base + 4456`, X26 `base + 2856`; `8` the leaf index (zero-extended), `448` the chain values'
address, `468` the leaf index big-endian. -/
def AtCodeword (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ BytesAt m.dmem (r.off 6168) r.digest ∧
    RegIs m .X19 (r.off 6168) ∧ RegIs m .X23 (r.off 6144) ∧ RegIs m .X24 (r.off 4456) ∧
    RegIs m .X26 (r.off 2856) ∧ r.Word32At m 8 r.e ∧ r.WordAt m 448 (r.addr 1152) ∧
    BytesAt m.dmem (r.off 468) (be32 r.e)

/-- **At `b10`, chain 0** of the codeword `x`, its 80 digits at `2776`: X28 the chain `0`, X10 the
digits `base + 2776`, X12 `20`, X19 hasher A's buffer `base + 3056`, X23 `base + 6144`, X24 `136`,
X26 `base + 2856`; `8` the leaf index, `448` the chain values' address, `468` the leaf index
big-endian. -/
def AtChains (x : List UInt8) (m : MachineData) : Prop :=
  x.length = 80 ∧ r.Frame m ∧ r.Inputs m ∧ BytesAt m.dmem (r.off 2776) x ∧
    RegIs m .X28 0 ∧ RegIs m .X10 (r.off 2776) ∧ RegIs m .X12 20 ∧ RegIs m .X19 (r.off 3056) ∧
    RegIs m .X23 (r.off 6144) ∧ RegIs m .X24 136 ∧ RegIs m .X26 (r.off 2856) ∧
    r.Word32At m 8 r.e ∧ r.WordAt m 448 (r.addr 1152) ∧ BytesAt m.dmem (r.off 468) (be32 r.e)

/-- **At `b39`, the chain ends `ends`** at `4456`: X23 `base + 6144`, X26 `base + 2856`; `8` the
leaf index (zero-extended), `468` the leaf index big-endian. -/
def AtLeaf (ends : List (List UInt8)) (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ BytesAt m.dmem (r.off 4456) ends.flatten ∧
    ends.flatten.length = 1600 ∧ RegIs m .X23 (r.off 6144) ∧ RegIs m .X26 (r.off 2856) ∧
    r.Word32At m 8 r.e ∧ BytesAt m.dmem (r.off 468) (be32 r.e)

/-- **At `b46`, level `z < 32`** with the current node `node` byte by byte in `nodeRegs`: X22 the
level, X20 the leaf index, X24 path node `z` `base + 512 + 20 z`, X25 `2`, X19 `base + 2856`, X28
the key `base + 472`, X21 `base + 6168`, X23 `base + 6144`, X26 `base + 2776`. -/
def AtFold (z : Nat) (node : List UInt8) (m : MachineData) : Prop :=
  z < 32 ∧ r.Frame m ∧ r.Inputs m ∧ nodeRegs.map m.regs.getXReg = node.map UInt8.toUInt64 ∧
    RegIs m .X22 (BitVec.ofNat 64 z) ∧ RegIs m .X20 r.e.toUInt64.toBitVec ∧
    RegIs m .X24 (r.off (512 + 20 * z)) ∧ RegIs m .X25 2 ∧ RegIs m .X19 (r.off 2856) ∧
    RegIs m .X28 (r.off 472) ∧ RegIs m .X21 (r.off 6168) ∧ RegIs m .X23 (r.off 6144) ∧
    RegIs m .X26 (r.off 2776)

end Run

/-- The table rustc's data holds at `framedContextLabel` is `FRAME`. -/
theorem framedContext_data :
    dataAt framedContextLabel NativeRustcArm.Xmss.rodata = some frame := by
  native_decide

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

/-- Region 4, the chains: from `b10` to `b39` with the chain ends. -/
def ChainsSpec : Prop :=
  ∀ x, RegionSpec (fun r ↦ r.AtChains x) NativeRustcArm.Xmss.XmssVerify.b10Offset fun r st ↦
    st.pc = r.pc NativeRustcArm.Xmss.XmssVerify.b39Offset ∧
      r.AtLeaf (chainEnds r.pp r.e x r.sig.chainValues) st.data

/-- Region 5, the one-time leaf: from `b39` to `b46`, level 0 with the leaf. -/
def LeafSpec : Prop :=
  ∀ ends, RegionSpec (fun r ↦ r.AtLeaf ends) NativeRustcArm.Xmss.XmssVerify.b39Offset fun r st ↦
    st.pc = r.pc NativeRustcArm.Xmss.XmssVerify.b46Offset ∧
      r.AtFold 0 (wotsLeafHash r.pp r.e ends) st.data

/-- Region 6, the fold up the path: from `b46` at level 0, returned the comparison of the root
with the key's. -/
def FoldSpec : Prop :=
  ∀ leaf, RegionSpec (fun r ↦ r.AtFold 0 leaf) NativeRustcArm.Xmss.XmssVerify.b46Offset fun r st ↦
    r.Done (root r.pp r.e r.sig.path leaf == r.pk.merkleRoot) st

end

end

end NativeRustcArm.XmssVerifyProof
