module

public import NativeRustcArm.Rodata.Names

public import NativeRustcArm.Spec.Keccak
public import NativeRustcArm.Spec.WotsLeaf
public import NativeRustcArm.Spec.TreeFold
public import NativeRustcArm.Callees
public import NativeRustc.Sphincs.Model
public import NativeRustc.Sphincs.SigMem
public import NativeRustcArm.Code.Sphincs.SphincsVerify
public import NativeRustcArm.Code.Sphincs.WotsLeaf
public import NativeRustcArm.Code.Sphincs.TreeFold

/-!
# `sphincs_verify` on AArch64: its map, its frame, its regions

rustc compiles `rustc/sphincs.rs`'s `sphincs_verify(pk, msg, sig)` (blocks `b0` to `b103` of
`NativeRustcArm.Sphincs.SphincsVerify`, assembly `rustc/asm/signatures-aarch64.s`). It calls
`memcpy` (the parse, the leaves), `memset`, `Hasher::update`, `Hasher::finalize`, `keccak_f` (the
FORS trees inline `Hasher::update`'s buffer loop and `Hasher::finalize`), `keccak256::hash`
(`H_msg`, once), `wots_leaf` and `tree_fold` (three calls each, the layers unrolled).

## The frame

The prologue saves X29, X30, X28 to X19 at `SP₀ - 96` (`savedBytes`), probes four pages and
allocates `864` more bytes: the frame is the `frameSize = 17344` bytes from `base = SP₀ - 17344`,
SP stays `base`, X29 is `base + 17248`. The callees use at most `calleeStack` (`wots_leaf`'s)
bytes below `base`. Offsets from `base`, in the order the regions use them:

- `12`: the bottom layer's tree as a `u32`; `16`: the index; `24`: the bottom layer's tree; `36`:
  its leaf (4 bytes) (`IdxWords`); `40`: the leaves' address `base + 15272`; `48`: the openings'
  address `base + 740`; `56`, `64`: the current FORS opening and leaf (a tree's scratch); `72`: the
  message pointer (the parse writes it, the digest reads it), then the tree's big-endian bytes
  (`ForsWords`). The other words below `80` are the parse's scratch.
- `80`: `pk` (40 bytes: `PK.seed`, then `PK.root` at `100`).
- `120`: the parsed signature (6772 bytes, `Inputs`), `LeanSphincsSignature` as rustc lays it out:
  the 30 path nodes (`120`), the randomizer (`720`), the 17 FORS openings (path, then secret: 220
  each, from `740`), the three layers (`4480 + 804 l`: 40 chain values, then the counter as a
  little-endian word at `+ 800`).
- `6892` to `7520`: the parse's scratch (the randomizer's copy at `6896`).
- `7520`: hasher A (344 bytes; state, buffer `7720`, `buf_len` `7856`); also the parse's FORS
  openings (3740 bytes from `7520`), the digest input (120 bytes), the leaves before their copy,
  `wots_leaf`'s output (61 bytes) and `tree_fold`'s.
- the FORS levels' scratch below `14464`; `14464`: the digest (32 bytes), then the layer leaf (20
  bytes, a copy of `wots_leaf`'s); `15264`: `digest_fields`' result, the index word and the 17
  leaves as words (`15272`); `16064`: the digest input copy (120 bytes), then the 22-byte address of
  a FORS node and the key `OtsKey` of a layer (24 bytes: layer, tree at `8`, leaf at `16`);
  `16868`: the 17 FORS roots (340 bytes); `17208`: `signed`, the current layer's message (a 40-byte
  buffer, 20 bytes used); `17248`: the saved registers.

## The regions

1. **Parse** `b0` to `b27`: prologue, `pk` copy, the 17 openings' loop `b1` to `b4` (three
   `memcpy`s each), the layers' copies (`memcpy`s of 800 and 600 bytes, `rev` of the counters),
   the assembly of the parsed signature. Exit: `AtDigest` at `b28`.
2. **Digest** `b28` to `b33`: the digest input at `7520` and its copy at `16064`,
   `keccak256::hash` to `14464`, `digest_fields` (the loop `b30`), the index word and the leaves
   at `15264`, the index's words. Exit: `AtFors` at `b33`.
3. **FORS** `b33` to `b70`: 17 trees (loop `b33` to `b64`), each a leaf hash by calls (`b33` to
   `b37`) and ten levels of an inlined hash (loop `b39` to `b63`); the roots at `16868`; the key's
   hash (`b65` to `b69`). Exit: `AtForsEnd` at `b65`, then `AtLayers` at `b70`.
4. **Layers** `b70` to `b99`: `wots_leaf` then `tree_fold`, three times (`b70` to `b78`; a layer
   without codeword goes to `b102`); the comparison with `PK.root` (20 bytes, `b79` to `b98`),
   `b99` (`mov w0, #1`).
5. **Return** `b102` (`mov x0, xzr`) and `b103` (the epilogue). **Panics** `b100`, `b101`:
   `slice_index_fail`.
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustc.Keccak NativeRustc.Sphincs LeanVM.Protocol.KeccakHash Native.Keccak

@[expose] public section

/-! ## The frame -/

/-- The frame: the 96 bytes of saved registers, four pages of probes and `864`. -/
def frameSize : Nat := 96 + 4 * 4096 + 864

/-- The saved registers' offset in the frame. -/
def savedOff : Nat := frameSize - 96

/-- The stack the deepest callee uses, `wots_leaf`'s. -/
def calleeStack : Nat := wotsLeafStack

/-- The stack `sphincs_verify` uses: its frame and the deepest callee's. -/
def sphincsStack : Nat := frameSize + calleeStack

/-- The bytes the prologue saves at `SP₀ - 96`: X29, X30, X28, X27, ..., X19. -/
def savedBytes (m : MachineData) : List UInt8 :=
  wordsBytes ([XReg.X29, .X30, .X28, .X27, .X26, .X25, .X24, .X23, .X22, .X21, .X20, .X19].map
    m.regs.getXReg)

/-! ## A run -/

/-- A run of `sphincs_verify`: the machine at its entry, the raw input byte slices (`pk`, `msg`,
`sig`) with their fixed lengths, and the function's placement. -/
structure Run where
  m0 : MachineData
  pkBytes : List UInt8
  msgBytes : List UInt8
  sigBytes : List UInt8
  hpk : pkBytes.length = 40
  hmsg : msgBytes.length = 40
  hsig : sigBytes.length = 6772
  k : Nat

namespace Run

variable (r : Run)

/-- The frame's base, SP inside the function. -/
def base : BitVec 64 := r.m0.regs.SP.toBitVec - BitVec.ofNat 64 frameSize

/-- The frame's byte `off`. -/
def off (off : Nat) : BitVec 64 := r.base + BitVec.ofNat 64 off

/-- The stack area: the frame and the callees' stack below it. -/
def StackArea : BitVec 64 → Prop := InRange (stackBelow r.m0 sphincsStack) sphincsStack

/-- The public key pointer (`X0`). -/
def pkPtr : BitVec 64 := r.m0.regs.X0.toBitVec

/-- The message pointer (`X1`). -/
def msgPtr : BitVec 64 := r.m0.regs.X1.toBitVec

/-- The signature pointer (`X2`). -/
def sigPtr : BitVec 64 := r.m0.regs.X2.toBitVec

/-- The public key. -/
def pk : PublicKey := PublicKey.fromBytes r.pkBytes
/-- The message. -/
def msg : List UInt8 := r.msgBytes
/-- The parsed signature. -/
def sig : Signature := Signature.fromBytes r.sigBytes
/-- `PK.seed`. -/
def seed : List UInt8 := r.pk.pkSeed
/-- `H_msg`'s 32 bytes. -/
def dg : List UInt8 := hMsg r.sig.randomizer r.pk.pkSeed r.pk.root r.msg
/-- The message digest's fields. -/
def digest : UInt64 × List Nat := messageDigest r.pk r.sig.randomizer r.msg
/-- The index. -/
def idx : UInt64 := r.digest.1
/-- The FORS leaves. -/
def leaves : List Nat := r.digest.2
/-- Layer `l`'s signature. -/
def layerSig (l : Nat) : LayerSignature := r.sig.layers.getD l ⟨0, []⟩
/-- Layer `l`'s key. -/
def key (l : Nat) : OtsKey := OtsKey.ofIndex l r.idx

/-- The bottom layer's tree: digest bytes `22 .. 25` cut to 25 bits. -/
def tree0 : UInt64 := digestInt (slice r.dg 22 4) 25
/-- The bottom layer's leaf: digest byte `26` cut to 5 bits. -/
def leaf0 : UInt64 := digestInt (slice r.dg 26 1) 5
/-- The index's tree part, shifted into place: `tree0 << 5`. -/
def treeHi : UInt64 := r.tree0 <<< 5

theorem idx_eq : r.idx = r.treeHi ||| r.leaf0 := rfl

/-- FORS tree `c`'s root, as `forsRecover` computes it. -/
def forsRoot (c : Nat) : List UInt8 :=
  pathFold (forsLeaf r.seed r.idx c (r.leaves.getD c 0) (r.sig.fors.getD c ⟨[], []⟩).secret)
    (r.leaves.getD c 0) (r.sig.fors.getD c ⟨[], []⟩).path fun z j pair ↦ forsNode r.seed r.idx c z j pair

/-- The FORS key, the first layer's message. -/
def forsPk : List UInt8 := forsRecover r.seed r.idx r.leaves r.sig.fors

/-- What verification returns from layer `l` on, its message `s`. -/
def resultFrom (l : Nat) (s : List UInt8) : Bool :=
  match layersFrom r.seed r.idx r.sig (List.range' l (3 - l)) s with
  | none => false
  | some root => root == r.pk.root

/-! ## The run's facts -/

/-- **The precondition**: the stack, the round constants, `FRAME` in rustc's data, and the three
raw-byte input buffers (`pk`, `msg`, `sig`) in place, apart from the stack. -/
def Pre [Labels] : Prop :=
  StackOk r.m0 sphincsStack ∧ RcAt r.m0 sphincsStack ∧
    BytesAt r.m0.dmem (label frameLabel).toBitVec NativeRustc.Sphincs.frame ∧
    NoWrap (label frameLabel).toBitVec 20 ∧
    Apart (label frameLabel).toBitVec 20 (stackBelow r.m0 sphincsStack) sphincsStack ∧
    BytesAt r.m0.dmem r.pkPtr r.pkBytes ∧ NoWrap r.pkPtr 40 ∧
    Apart r.pkPtr 40 (stackBelow r.m0 sphincsStack) sphincsStack ∧
    BytesAt r.m0.dmem r.msgPtr r.msgBytes ∧ NoWrap r.msgPtr 40 ∧
    Apart r.msgPtr 40 (stackBelow r.m0 sphincsStack) sphincsStack ∧
    BytesAt r.m0.dmem r.sigPtr r.sigBytes ∧ NoWrap r.sigPtr 6772 ∧
    Apart r.sigPtr 6772 (stackBelow r.m0 sphincsStack) sphincsStack

/-- **The frame's invariant**: SP and X29, the saved registers in place, no byte changed outside
the stack area, every mapped byte still mapped. -/
def Frame (m : MachineData) : Prop :=
  m.regs.SP.toBitVec = r.base ∧ (m.regs.getXReg .X29).toBitVec = r.off savedOff ∧
    BytesAt m.dmem (r.off savedOff) (savedBytes r.m0) ∧ SameOutside r.m0.dmem m.dmem r.StackArea ∧
    Kept r.m0.dmem m.dmem

/-- Register `x` holds `v`. -/
def RegIs (m : MachineData) (x : XReg) (v : BitVec 64) : Prop := (m.regs.getXReg x).toBitVec = v

/-- The frame's 8 bytes at `off` hold `v`. -/
def WordAt (m : MachineData) (off : Nat) (v : UInt64) : Prop := BytesAt m.dmem (r.off off) (wordBytes v)

/-- The frame's address `a`, as a word. -/
def addr (off : Nat) : UInt64 := UInt64.ofBitVec (r.off off)

/-- The FORS openings in rustc's layout, 17 of 220 bytes. -/
def forsMem : List UInt8 := (r.sig.fors.map openingMem).flatten

/-- Layer `l`'s signature in rustc's layout, 804 bytes. -/
def layerBytes (l : Nat) : List UInt8 := layerMem (r.layerSig l)

/-- The 30 path nodes, 600 bytes. -/
def pathsMem : List UInt8 := r.sig.paths.flatten

/-- **The key and the parsed signature in the frame**: `LeanSphincsSignature` as rustc lays it
out from `120`: the path nodes at `120`, the randomizer at `720`, the FORS openings at `740`, the
layers at `4480`, `5284` and `6088`; the key at `80`. -/
def Inputs (m : MachineData) : Prop :=
  BytesAt m.dmem (r.off 80) r.pkBytes ∧ BytesAt m.dmem (r.off 740) r.forsMem ∧
    BytesAt m.dmem (r.off 120) r.pathsMem ∧
    BytesAt m.dmem (r.off 4480) (r.layerBytes 0) ∧ BytesAt m.dmem (r.off 5284) (r.layerBytes 1) ∧
    BytesAt m.dmem (r.off 6088) (r.layerBytes 2) ∧ BytesAt m.dmem (r.off 720) r.sig.randomizer

/-- The index's words the layers read: the index at `16`, the bottom layer's tree at `24` and its
low four bytes at `12`, its leaf's low four bytes at `36`. -/
def IdxWords (m : MachineData) : Prop :=
  r.WordAt m 16 r.idx ∧ r.WordAt m 24 r.tree0 ∧
    BytesAt m.dmem (r.off 12) ((wordBytes r.tree0).take 4) ∧
    BytesAt m.dmem (r.off 36) ((wordBytes r.leaf0).take 4)

/-- The words the FORS trees read: the leaves' address at `40`, the openings' address at `48`,
the tree's big-endian bytes at `72`. -/
def ForsWords (m : MachineData) : Prop :=
  r.WordAt m 40 (r.addr 15272) ∧ r.WordAt m 48 (r.addr 740) ∧
    BytesAt m.dmem (r.off 72) (be64 r.tree0)

/-- **Done**: returned to the caller with `v` in X0, no byte changed outside the stack area, its
registers and memory kept. -/
def Done (v : Bool) (st : MachineState) : Prop :=
  st.pc = retOf r.m0 ∧ st.data.regs.X0 = (if v then 1 else 0) ∧
    SameOutside r.m0.dmem st.data.dmem r.StackArea ∧ Saved r.m0 st.data

/-! ## The states between regions -/

/-- **At `b28`** (after the parse): the key at `80`, the parsed signature (`Inputs`), the message
pointer at `72`, the openings' address at `48`; X22 `base + 7520`, X23 `base + 14464`, X24
`base + 16064`. -/
def AtDigest (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ r.WordAt m 72 (UInt64.ofBitVec r.msgPtr) ∧ r.WordAt m 48 (r.addr 740) ∧
    RegIs m .X22 (r.off 7520) ∧ RegIs m .X23 (r.off 14464) ∧ RegIs m .X24 (r.off 16064)

/-- The registers of the FORS loop at its head `b33` before tree `c`: X9 `220`, X10 `3`, X11 the
tree's big-endian word, X21 `base + 14464`, X23 the leaf shifted by 24, X24 `base + 16064` (the
node address), X25 the leaves' address `base + 15272`, X26 `c`, X28 `136` (the buffer's size),
X20 hasher A's buffer `base + 7720`, X22 hasher A `base + 7520`. -/
def ForsRegs (c : Nat) (m : MachineData) : Prop :=
  RegIs m .X9 220 ∧ RegIs m .X10 3 ∧ wordBytes (m.regs.getXReg .X11) = be64 r.tree0 ∧
    RegIs m .X21 (r.off 14464) ∧ RegIs m .X23 ((r.leaf0 <<< 24).toBitVec) ∧
    RegIs m .X24 (r.off 16064) ∧ RegIs m .X25 (r.off 15272) ∧
    RegIs m .X26 (BitVec.ofNat 64 c) ∧ RegIs m .X28 136 ∧ RegIs m .X20 (r.off 7720) ∧
    RegIs m .X22 (r.off 7520)

/-- **At `b33`** (after the digest), the FORS loop's head with no tree done: the index's words,
`digest_fields`' result at `15264` (the index word, then the 17 leaves as words), the words the
trees read. -/
def AtFors (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ r.IdxWords m ∧ r.ForsWords m ∧ r.ForsRegs 0 m ∧
    r.WordAt m 15264 r.idx ∧ BytesAt m.dmem (r.off 15272) (wordsBytes (r.leaves.map Nat.toUInt64))

/-- **At `b65`** (after the 17 trees): the 17 roots at `16868`; X11 the tree's big-endian word,
X22 `base + 7520`, X23 the leaf shifted by 24, X24 `base + 16064`. -/
def AtForsEnd (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ r.IdxWords m ∧
    BytesAt m.dmem (r.off 16868) ((List.range 17).map r.forsRoot).flatten ∧
    wordBytes (m.regs.getXReg .X11) = be64 r.tree0 ∧ RegIs m .X22 (r.off 7520) ∧
    RegIs m .X23 ((r.leaf0 <<< 24).toBitVec) ∧ RegIs m .X24 (r.off 16064)

/-- **At `b70`** (after the FORS key): `signed`, the first layer's message, at `17208`; X19 and X22
`base + 7520`, X24 `base + 16064`. -/
def AtLayers (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ r.IdxWords m ∧ BytesAt m.dmem (r.off 17208) r.forsPk ∧
    RegIs m .X19 (r.off 7520) ∧ RegIs m .X22 (r.off 7520) ∧ RegIs m .X24 (r.off 16064)

end Run

/-! ## The callees and the regions -/

section
variable [NativeRustcArm.Host]

/-- **The contracts of the two functions the layers call**: `wots_leaf` and `tree_fold` at their
entries. -/
def LayerCallees : Prop :=
  Spec (label NativeRustcArm.Sphincs.WotsLeaf.entryLabel) WotsLeafPre WotsLeafPost ∧
    Spec (label NativeRustcArm.Sphincs.TreeFold.entryLabel) TreeFoldPre TreeFoldPost

/-- **Every callee's contract**: the six shared functions' and the layers'. -/
def AllCallees : Prop := Callees ∧ LayerCallees

/-- **A region**: placed at `r.k`, given the callees' contracts and the run's precondition, from
directive `j` of the function in a state `P r` the machine inevitably reaches `Q r`. -/
def RegionSpec (P : Run → MachineData → Prop) (j : Nat) (Q : Run → MachineState → Prop) : Prop :=
  ∀ r : Run, Placed Sphincs.SphincsVerify.code r.k → AllCallees → r.Pre → ∀ m, P r m →
    Eventually (step1 NativeRustcArm.Host.exe) (Q r) ⟨m, NativeRustcArm.Host.addrOf (r.k + j)⟩

/-- The pc of the function's directive `j`. -/
def Run.pc (r : Run) (j : Nat) : Int64 := NativeRustcArm.Host.addrOf (r.k + j)

/-- Region 1, the parse: from the entry to `b28`. -/
def ParseSpec : Prop :=
  RegionSpec (fun r m ↦ m = r.m0) NativeRustcArm.Sphincs.SphincsVerify.b0Offset
    fun r st ↦ st.pc = r.pc NativeRustcArm.Sphincs.SphincsVerify.b28Offset ∧ r.AtDigest st.data

/-- Region 2, the digest: from `b28` to `b33`. -/
def DigestSpec : Prop :=
  RegionSpec Run.AtDigest NativeRustcArm.Sphincs.SphincsVerify.b28Offset
    fun r st ↦ st.pc = r.pc NativeRustcArm.Sphincs.SphincsVerify.b33Offset ∧ r.AtFors st.data

/-- Region 3a, the FORS trees: from `b33` to `b65`. -/
def ForsTreesSpec : Prop :=
  RegionSpec Run.AtFors NativeRustcArm.Sphincs.SphincsVerify.b33Offset
    fun r st ↦ st.pc = r.pc NativeRustcArm.Sphincs.SphincsVerify.b65Offset ∧ r.AtForsEnd st.data

/-- Region 3b, the FORS key: from `b65` to `b70`. -/
def ForsKeySpec : Prop :=
  RegionSpec Run.AtForsEnd NativeRustcArm.Sphincs.SphincsVerify.b65Offset
    fun r st ↦ st.pc = r.pc NativeRustcArm.Sphincs.SphincsVerify.b70Offset ∧ r.AtLayers st.data

/-- Region 3, FORS: from `b33` to `b70`. -/
def ForsSpec : Prop :=
  RegionSpec Run.AtFors NativeRustcArm.Sphincs.SphincsVerify.b33Offset
    fun r st ↦ st.pc = r.pc NativeRustcArm.Sphincs.SphincsVerify.b70Offset ∧ r.AtLayers st.data

/-- Region 4, the layers: from `b70` the machine returns what verification gives from layer 0 on,
its message the FORS key. -/
def LayersSpec : Prop :=
  RegionSpec Run.AtLayers NativeRustcArm.Sphincs.SphincsVerify.b70Offset
    fun r st ↦ r.Done (r.resultFrom 0 r.forsPk) st

end

end

end NativeRustcArm.SphincsVerifyProof
