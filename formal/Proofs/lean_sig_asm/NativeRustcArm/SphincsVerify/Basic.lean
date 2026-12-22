module

public import Bridge.NativeRustcArm.Rodata.Names

public import NativeRustcArm.Spec.Keccak
public import NativeRustcArm.Spec.WotsLeaf
public import NativeRustcArm.Spec.TreeFold
public import NativeRustcArm.Callees
public import NativeRustc.Sphincs.Model
public import NativeRustc.Sphincs.SigMem
public import Bridge.NativeRustcArm.Code.Sphincs.SphincsVerify
public import Bridge.NativeRustcArm.Code.Sphincs.WotsLeaf
public import Bridge.NativeRustcArm.Code.Sphincs.TreeFold

/-!
# `sphincs_verify` on AArch64: its map, its frame, its regions

rustc compiles `rustc/sphincs.rs`'s `sphincs_verify(pk, msg, sig)` (blocks `b0` to `b104` of
`NativeRustcArm.Sphincs.SphincsVerify`, assembly `rustc/asm/signatures-aarch64.s`). It calls
`memcpy` (the parse, the leaves), `memset`, `Hasher::update`, `Hasher::finalize`, `keccak_f` (the
FORS trees inline `Hasher::update`'s buffer loop and `Hasher::finalize`), `keccak256::hash`
(`H_msg`, once), `wots_leaf` and `tree_fold` (three calls each, the layers unrolled).

## The frame

The prologue saves X29, X30, X28 to X19 at `SP₀ - 96` (`savedBytes`), probes four pages and
allocates `480` more bytes: the frame is the `frameSize = 16960` bytes from `base = SP₀ - 16960`,
SP stays `base`, X29 is `base + 16864`. The callees use at most `calleeStack` (`wots_leaf`'s)
bytes below `base`. Offsets from `base`, in the order the regions use them:

- `12`: the bottom layer's tree as a `u32`; `16`: the index; `24`: the bottom layer's tree; `36`:
  its leaf (4 bytes) (`IdxWords`); `40`: the leaves' address `base + 14464`; `48`: the openings'
  address `base + 732` (`ForsWords`); `56`, `64`: the current FORS opening and leaf (a tree's
  scratch); `64` is first the message pointer (the parse writes it, the digest reads it). The
  other words below `72` are the parse's scratch.
- `72`: `pk` (40 bytes: `PK.seed`, then `PK.root` at `92`).
- `112`: the parsed signature (6772 bytes, `Inputs`), `LeanSphincsSignature` as rustc lays it out:
  the 30 path nodes (`112`), the randomizer (`712`), the 17 FORS openings (path, then secret: 220
  each, from `732`), the three layers (`4472 + 804 l`: 40 chain values, then the counter as a
  little-endian word at `+ 800`).
- `6884` to `7512`: the parse's scratch (the randomizer's copy at `6888`), then the 22-byte
  address of a FORS node above a leaf (`6912`).
- `7512`: hasher A (344 bytes; state, buffer `7712`, `buf_len` `7848`); also the parse's FORS
  openings (3740 bytes from `7512`), the digest input (120 bytes), the leaves before their copy,
  `wots_leaf`'s output (61 bytes) and `tree_fold`'s.
- the FORS levels' scratch below `13656`; `13656`: a FORS node's hash, then the layer leaf (20
  bytes, a copy of `wots_leaf`'s) and the FORS key's node address (22 bytes); `14456`:
  `digest_fields`' result, the index word and the 17 leaves as words (`14464`); `15256`: the digest
  (32 bytes), then the 22-byte address of a FORS leaf, the copy of the 17 FORS roots that the key
  hashes (340 bytes), and the key `OtsKey` of a layer (24 bytes: layer, tree at `8`, leaf at
  `16`); `16056`: the digest input copy (120 bytes), then the 17 FORS roots (340 bytes), then
  `signed`, the current layer's message (20 bytes); `16864`: the saved registers.

## The regions

1. **Parse** `b0` to `b27`: prologue, `pk` copy, the 17 openings' loop `b1` to `b4` (three
   `memcpy`s each), the layers' copies (`memcpy`s of 800 and 600 bytes, `rev` of the counters),
   the assembly of the parsed signature. Exit: `AtDigest` at `b28`.
2. **Digest** `b28` to `b33`: the digest input at `7512` and its copy at `16056`,
   `keccak256::hash` to `15256`, `digest_fields` (the loop `b30`), the index word at `14456` and
   the leaves at `14464`, the index's words. Exit: `AtFors` at `b33`.
3. **FORS** `b33` to `b71`: 17 trees (loop `b33` to `b64`), each a leaf hash by calls (`b33` to
   `b37`) and ten levels of an inlined hash (loop `b39` to `b63`); the roots at `16056`; the key's
   hash (`b65` to `b70`: the copy of the roots, then the hash). Exit: `AtForsEnd` at `b65`, then
   `AtLayers` at `b71`.
4. **Layers** `b71` to `b100`: `wots_leaf` then `tree_fold`, three times (`b71` to `b79`; a layer
   without codeword goes to `b103`); the comparison with `PK.root` (20 bytes, `b80` to `b99`),
   `b100` (`mov w0, #1`).
5. **Return** `b103` (`mov x0, xzr`) and `b104` (the epilogue). **Panics** `b101`, `b102`:
   `slice_index_fail`.
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustc.Keccak NativeRustc.Sphincs LeanVM.Protocol.KeccakHash Native.Keccak

@[expose] public section

/-! ## The frame -/

/-- The frame: the 96 bytes of saved registers, four pages of probes and `480`. -/
def frameSize : Nat := 96 + 4 * 4096 + 480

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
def Pre [Kraken.Labels] : Prop :=
  StackOk r.m0 sphincsStack ∧ RcAt r.m0 sphincsStack ∧
    BytesAt r.m0.dmem (Kraken.label! frameLabel).toBitVec NativeRustc.Sphincs.frame ∧
    NoWrap (Kraken.label! frameLabel).toBitVec 20 ∧
    Apart (Kraken.label! frameLabel).toBitVec 20 (stackBelow r.m0 sphincsStack) sphincsStack ∧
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
out from `112`: the path nodes at `112`, the randomizer at `712`, the FORS openings at `732`, the
layers at `4472`, `5276` and `6080`; the key at `72`. -/
def Inputs (m : MachineData) : Prop :=
  BytesAt m.dmem (r.off 72) r.pkBytes ∧ BytesAt m.dmem (r.off 732) r.forsMem ∧
    BytesAt m.dmem (r.off 112) r.pathsMem ∧
    BytesAt m.dmem (r.off 4472) (r.layerBytes 0) ∧ BytesAt m.dmem (r.off 5276) (r.layerBytes 1) ∧
    BytesAt m.dmem (r.off 6080) (r.layerBytes 2) ∧ BytesAt m.dmem (r.off 712) r.sig.randomizer

/-- The index's words the layers read: the index at `16`, the bottom layer's tree at `24` and its
low four bytes at `12`, its leaf's low four bytes at `36`. -/
def IdxWords (m : MachineData) : Prop :=
  r.WordAt m 16 r.idx ∧ r.WordAt m 24 r.tree0 ∧
    BytesAt m.dmem (r.off 12) ((wordBytes r.tree0).take 4) ∧
    BytesAt m.dmem (r.off 36) ((wordBytes r.leaf0).take 4)

/-- The words the FORS trees read: the leaves' address at `40`, the openings' address at `48`. -/
def ForsWords (m : MachineData) : Prop :=
  r.WordAt m 40 (r.addr 14464) ∧ r.WordAt m 48 (r.addr 732)

/-- **Done**: returned to the caller with `v` in X0, no byte changed outside the stack area, its
registers and memory kept. -/
def Done (v : Bool) (st : MachineState) : Prop :=
  st.pc = retOf r.m0 ∧ st.data.regs.X0 = (if v then 1 else 0) ∧
    SameOutside r.m0.dmem st.data.dmem r.StackArea ∧ Saved r.m0 st.data

/-! ## The states between regions -/

/-- **At `b28`** (after the parse): the key at `72`, the parsed signature (`Inputs`), the message
pointer at `64`, the openings' address at `48`; X23 `base + 15256`. -/
def AtDigest (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ r.WordAt m 64 (UInt64.ofBitVec r.msgPtr) ∧ r.WordAt m 48 (r.addr 732) ∧
    RegIs m .X23 (r.off 15256)

/-- The registers of the FORS loop at its head `b33` before tree `c`: X9 `220`, X19 `c`, X20 hasher
A's buffer `base + 7712`, X21 `base + 15256` (the node address), X22 the leaf shifted by 24, X23
the tree's big-endian word, X24 `136` (the buffer's size), X25 the leaves' address `base + 14464`,
X26 `3`. -/
def ForsRegs (c : Nat) (m : MachineData) : Prop :=
  RegIs m .X9 220 ∧ RegIs m .X19 (BitVec.ofNat 64 c) ∧ RegIs m .X20 (r.off 7712) ∧
    RegIs m .X21 (r.off 15256) ∧ RegIs m .X22 ((r.leaf0 <<< 24).toBitVec) ∧
    wordBytes (m.regs.getXReg .X23) = be64 r.tree0 ∧ RegIs m .X24 136 ∧
    RegIs m .X25 (r.off 14464) ∧ RegIs m .X26 3

/-- **At `b33`** (after the digest), the FORS loop's head with no tree done: the index's words,
`digest_fields`' result at `14456` (the index word, then the 17 leaves as words), the words the
trees read. -/
def AtFors (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ r.IdxWords m ∧ r.ForsWords m ∧ r.ForsRegs 0 m ∧
    r.WordAt m 14456 r.idx ∧ BytesAt m.dmem (r.off 14464) (wordsBytes (r.leaves.map Nat.toUInt64))

/-- **At `b65`** (after the 17 trees): the 17 roots at `16056`; X21 `base + 15256`, X22 the leaf
shifted by 24, X23 the tree's big-endian word. -/
def AtForsEnd (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ r.IdxWords m ∧
    BytesAt m.dmem (r.off 16056) ((List.range 17).map r.forsRoot).flatten ∧
    RegIs m .X21 (r.off 15256) ∧ RegIs m .X22 ((r.leaf0 <<< 24).toBitVec) ∧
    wordBytes (m.regs.getXReg .X23) = be64 r.tree0

/-- **At `b71`** (after the FORS key): `signed`, the first layer's message, at `16056`; X19
`base + 7512`, X21 `base + 15256`. -/
def AtLayers (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ r.IdxWords m ∧ BytesAt m.dmem (r.off 16056) r.forsPk ∧
    RegIs m .X19 (r.off 7512) ∧ RegIs m .X21 (r.off 15256)

end Run

/-! ## The callees and the regions -/

section
variable [NativeRustcArm.Host]

/-- **The contracts of the two functions the layers call**: `wots_leaf` and `tree_fold` at their
entries. -/
def LayerCallees : Prop :=
  Spec (Kraken.label! NativeRustcArm.Sphincs.WotsLeaf.entryLabel) WotsLeafPre WotsLeafPost ∧
    Spec (Kraken.label! NativeRustcArm.Sphincs.TreeFold.entryLabel) TreeFoldPre TreeFoldPost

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

/-- Region 3b, the FORS key: from `b65` to `b71`. -/
def ForsKeySpec : Prop :=
  RegionSpec Run.AtForsEnd NativeRustcArm.Sphincs.SphincsVerify.b65Offset
    fun r st ↦ st.pc = r.pc NativeRustcArm.Sphincs.SphincsVerify.b71Offset ∧ r.AtLayers st.data

/-- Region 3, FORS: from `b33` to `b71`. -/
def ForsSpec : Prop :=
  RegionSpec Run.AtFors NativeRustcArm.Sphincs.SphincsVerify.b33Offset
    fun r st ↦ st.pc = r.pc NativeRustcArm.Sphincs.SphincsVerify.b71Offset ∧ r.AtLayers st.data

/-- Region 4, the layers: from `b71` the machine returns what verification gives from layer 0 on,
its message the FORS key. -/
def LayersSpec : Prop :=
  RegionSpec Run.AtLayers NativeRustcArm.Sphincs.SphincsVerify.b71Offset
    fun r st ↦ r.Done (r.resultFrom 0 r.forsPk) st

end

end

end NativeRustcArm.SphincsVerifyProof
