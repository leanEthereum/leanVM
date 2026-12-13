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

rustc compiles `rustc/sphincs.rs`'s `sphincs_verify(pk, msg, sig)` (directives `0` to `2156` of
`NativeRustcArm.Sphincs.SphincsVerify`, blocks `b0` to `b100`, assembly
`rustc/asm/signatures-aarch64.s`). It calls `memcpy` (the parse), `memset`, `Hasher::update`,
`Hasher::finalize`, `keccak_f` (the FORS trees inline `Hasher::update`'s buffer loop and
`Hasher::finalize`), `keccak256::hash` (`H_msg`, once), `wots_leaf` and `tree_fold` (three calls
each, the layers unrolled).

## The frame

The prologue saves X29, X30, X28 to X19 at `SP₀ - 96` (`savedBytes`), probes three pages and
allocates `2208` more bytes: the frame is the `frameSize = 14592` bytes from `base = SP₀ - 14592`,
SP stays `base`, X29 is `base + 14496`. The callees use at most `calleeStack` (`wots_leaf`'s)
bytes below `base`. Offsets from `base`, in the order the regions use them:

- `192`: the message pointer (the parse writes it, the digest reads it), then `tree << 5`
  (`IdxWords`); `200`: the first layer's leaf; `208`: its tree; `216`: the leaves' address
  `base + 12232`; `224`: the current FORS opening (a tree's scratch); `232`: the leaf shifted by 24
  (4 bytes); `240`: the tree's big-endian bytes (`ForsWords`). The words below `192` are the
  parse's scratch.
- `248`: `pk` (36 bytes: `PK.seed`, then `PK.root` at `266`).
- `288`: the parsed signature (5646 bytes, `Inputs`), `LeanSphincsSignature` as rustc lays it out
  (`sigMem`): the 16 FORS openings (path, then secret: 198 each), the 28 path nodes (`3456`), the
  three layers (`3960 + 652 l`: 36 chain values, then the counter as a little-endian word at
  `+ 648`), the randomizer (`5916`).
- `5934` to `6464`: the parse's scratch (the randomizer's copy at `5936`).
- `6464`: hasher A (344 bytes; state, buffer `6664`, `buf_len` `6800`); also the parse's FORS
  openings (3168 bytes from `6464`), the digest input (132 bytes), the leaves before their copy,
  `wots_leaf`'s output (55 bytes) and `tree_fold`'s.
- `9632`: a FORS level's scratch: the node chain (`10280`, `10928`, `11576`), the second child;
  `12224`: `digest_fields`' result, the index word and the 16 leaves as words (`12232`);
  `12872`: the digest (32 bytes), then the layer leaf (18 bytes, a copy of `wots_leaf`'s);
  `13520`: the digest input copy (132 bytes), then the 22-byte address of a FORS node and the
  key `OtsKey` of a layer (24 bytes: layer, tree at `8`, leaf at `16`).
- `14168`: the 16 FORS roots (288 bytes); `14456`: `signed`, the current layer's message (a
  32-byte buffer, 18 bytes used); `14496`: the saved registers.

## The regions

1. **Parse** `b0` to `b26`: prologue, `pk` copy, the 16 openings' loop `b1` to `b4` (three
   `memcpy`s each), the layers' copies (`memcpy`s of 648 and 504 bytes, `rev` of the counters),
   the assembly of the parsed signature. Exit: `AtDigest` at `b27`.
2. **Digest** `b27` to `b32`: the digest input at `6464`, its copy to `13520`, `keccak256::hash`
   to `12872`, `digest_fields` (the loop `b30`), the index word and the leaves at `12224`, the
   index's words. Exit: `AtFors` at `b32`.
3. **FORS** `b32` to `b69`: 16 trees (loop `b32` to `b63`), each a leaf hash by calls (`b32` to
   `b36`) and ten levels of an inlined hash (loop `b38` to `b62`); the roots at `14168`; the key's
   hash (`b64` to `b68`). Exit: `AtForsEnd` at `b64`, then `AtLayers` at `b69`.
4. **Layers** `b69` to `b96`: `wots_leaf` then `tree_fold`, three times (`b69` to `b77`; a layer
   without codeword goes to `b99`); the comparison with `PK.root` (18 bytes, `b78` to `b95`),
   `b96` (`mov w0, #1`).
5. **Return** `b99` (`mov x0, xzr`) and `b100` (the epilogue). **Panics** `b97`, `b98`:
   `slice_index_fail`.
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustc.Keccak NativeRustc.Sphincs LeanVM.Protocol.KeccakHash Native.Keccak

@[expose] public section

/-! ## The frame -/

/-- The frame: the 96 bytes of saved registers, three pages of probes and `2208`. -/
def frameSize : Nat := 96 + 3 * 4096 + 2208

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
  hpk : pkBytes.length = 36
  hmsg : msgBytes.length = 36
  hsig : sigBytes.length = 5646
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

/-- The bottom layer's tree: digest bytes `20 .. 22` cut to 23 bits. -/
def tree0 : UInt64 := digestInt (slice r.dg 20 3) 23
/-- The bottom layer's leaf: digest byte `23` cut to 5 bits. -/
def leaf0 : UInt64 := digestInt (slice r.dg 23 1) 5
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
    NoWrap (label frameLabel).toBitVec 42 ∧
    Apart (label frameLabel).toBitVec 42 (stackBelow r.m0 sphincsStack) sphincsStack ∧
    BytesAt r.m0.dmem r.pkPtr r.pkBytes ∧ NoWrap r.pkPtr 36 ∧
    Apart r.pkPtr 36 (stackBelow r.m0 sphincsStack) sphincsStack ∧
    BytesAt r.m0.dmem r.msgPtr r.msgBytes ∧ NoWrap r.msgPtr 36 ∧
    Apart r.msgPtr 36 (stackBelow r.m0 sphincsStack) sphincsStack ∧
    BytesAt r.m0.dmem r.sigPtr r.sigBytes ∧ NoWrap r.sigPtr 5646 ∧
    Apart r.sigPtr 5646 (stackBelow r.m0 sphincsStack) sphincsStack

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

/-- The FORS openings in rustc's layout, 16 of 198 bytes. -/
def forsMem : List UInt8 := (r.sig.fors.map openingMem).flatten

/-- Layer `l`'s signature in rustc's layout, 652 bytes. -/
def layerBytes (l : Nat) : List UInt8 := layerMem (r.layerSig l)

/-- The 28 path nodes, 504 bytes. -/
def pathsMem : List UInt8 := r.sig.paths.flatten

/-- **The key and the parsed signature in the frame**: `LeanSphincsSignature` as rustc lays it
out from `288` (`sigMem`): the FORS openings at `288`, the path nodes at `3456`, the layers at
`3960`, `4612` and `5264`, the randomizer at `5916`; the key at `248`. -/
def Inputs (m : MachineData) : Prop :=
  BytesAt m.dmem (r.off 248) r.pkBytes ∧ BytesAt m.dmem (r.off 288) r.forsMem ∧
    BytesAt m.dmem (r.off 3456) r.pathsMem ∧
    BytesAt m.dmem (r.off 3960) (r.layerBytes 0) ∧ BytesAt m.dmem (r.off 4612) (r.layerBytes 1) ∧
    BytesAt m.dmem (r.off 5264) (r.layerBytes 2) ∧ BytesAt m.dmem (r.off 5916) r.sig.randomizer

/-- The index's words at `192`, `200`, `208`: `tree << 5`, the first layer's leaf and tree, what
the layers' keys are computed from. -/
def IdxWords (m : MachineData) : Prop :=
  r.WordAt m 192 r.treeHi ∧ r.WordAt m 200 r.leaf0 ∧ r.WordAt m 208 r.tree0

/-- The words the FORS trees read: the leaves' address at `216`, the leaf shifted by 24 as a
4-byte big-endian number (the key pair of the nodes' addresses) at `232`, the tree's big-endian
bytes at `240`. -/
def ForsWords (m : MachineData) : Prop :=
  r.WordAt m 216 (r.addr 12232) ∧ BytesAt m.dmem (r.off 232) (be32 r.leaf0.toUInt32) ∧
    BytesAt m.dmem (r.off 240) (be64 r.tree0)

/-- **Done**: returned to the caller with `v` in X0, no byte changed outside the stack area, its
registers and memory kept. -/
def Done (v : Bool) (st : MachineState) : Prop :=
  st.pc = retOf r.m0 ∧ st.data.regs.X0 = (if v then 1 else 0) ∧
    SameOutside r.m0.dmem st.data.dmem r.StackArea ∧ Saved r.m0 st.data

/-! ## The states between regions -/

/-- **At `b27`** (after the parse): the key at `248`, the parsed signature (`Inputs`), the message
pointer at `192`; X21 `base + 12872`, X22 the randomizer's address `base + 5916`, X23
`base + 13520`, X25 `base + 6464`. -/
def AtDigest (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ r.WordAt m 192 (UInt64.ofBitVec r.msgPtr) ∧
    RegIs m .X21 (r.off 12872) ∧ RegIs m .X22 (r.off 5916) ∧ RegIs m .X23 (r.off 13520) ∧
    RegIs m .X25 (r.off 6464)

/-- The registers of the FORS loop at its head `b32` before tree `c`: X8 `198`, X9 `3`, X10 the
leaf shifted by 24, X11 `base + 288` (the openings), X13 the leaves' address `base + 12232`, X17
the tree's big-endian word, X19 the hasher's buffer `base + 6664`, X20 `c`, X23 `base + 13520`
(the node address), X25 `base + 6464` (hasher A), X28 `136` (the buffer's size). -/
def ForsRegs (c : Nat) (m : MachineData) : Prop :=
  RegIs m .X8 198 ∧ RegIs m .X9 3 ∧ RegIs m .X10 ((r.leaf0 <<< 24).toBitVec) ∧
    RegIs m .X11 (r.off 288) ∧ RegIs m .X13 (r.off 12232) ∧
    wordBytes (m.regs.getXReg .X17) = be64 r.tree0 ∧ RegIs m .X19 (r.off 6664) ∧
    RegIs m .X20 (BitVec.ofNat 64 c) ∧ RegIs m .X23 (r.off 13520) ∧
    RegIs m .X25 (r.off 6464) ∧ RegIs m .X28 136

/-- **At `b32`** (after the digest), the FORS loop's head with no tree done: the index's words,
`digest_fields`' result at `12224` (the index word, then the 16 leaves as words), the words the
trees read. -/
def AtFors (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ r.IdxWords m ∧ r.ForsWords m ∧ r.ForsRegs 0 m ∧
    r.WordAt m 12224 r.idx ∧ BytesAt m.dmem (r.off 12232) (wordsBytes (r.leaves.map Nat.toUInt64))

/-- **At `b64`** (after the 16 trees): the 16 roots at `14168`; X10 the leaf shifted by 24, X17
the tree's big-endian word, X22 `base + 9632`, X23 `base + 13520`, X25 `base + 6464`. -/
def AtForsEnd (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ r.IdxWords m ∧
    BytesAt m.dmem (r.off 14168) ((List.range 16).map r.forsRoot).flatten ∧
    RegIs m .X10 ((r.leaf0 <<< 24).toBitVec) ∧ wordBytes (m.regs.getXReg .X17) = be64 r.tree0 ∧
    RegIs m .X22 (r.off 9632) ∧ RegIs m .X23 (r.off 13520) ∧ RegIs m .X25 (r.off 6464)

/-- **At `b69`** (after the FORS key): `signed`, the first layer's message, at `14456`; X19 and X25
`base + 6464`, X22 `base + 9632`, X23 `base + 13520`. -/
def AtLayers (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ r.IdxWords m ∧ BytesAt m.dmem (r.off 14456) r.forsPk ∧
    RegIs m .X19 (r.off 6464) ∧ RegIs m .X22 (r.off 9632) ∧ RegIs m .X23 (r.off 13520) ∧
    RegIs m .X25 (r.off 6464)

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

/-- Region 1, the parse: from the entry to `b27`. -/
def ParseSpec : Prop :=
  RegionSpec (fun r m ↦ m = r.m0) NativeRustcArm.Sphincs.SphincsVerify.b0Offset
    fun r st ↦ st.pc = r.pc NativeRustcArm.Sphincs.SphincsVerify.b27Offset ∧ r.AtDigest st.data

/-- Region 2, the digest: from `b27` to `b32`. -/
def DigestSpec : Prop :=
  RegionSpec Run.AtDigest NativeRustcArm.Sphincs.SphincsVerify.b27Offset
    fun r st ↦ st.pc = r.pc NativeRustcArm.Sphincs.SphincsVerify.b32Offset ∧ r.AtFors st.data

/-- Region 3a, the FORS trees: from `b32` to `b64`. -/
def ForsTreesSpec : Prop :=
  RegionSpec Run.AtFors NativeRustcArm.Sphincs.SphincsVerify.b32Offset
    fun r st ↦ st.pc = r.pc NativeRustcArm.Sphincs.SphincsVerify.b64Offset ∧ r.AtForsEnd st.data

/-- Region 3b, the FORS key: from `b64` to `b69`. -/
def ForsKeySpec : Prop :=
  RegionSpec Run.AtForsEnd NativeRustcArm.Sphincs.SphincsVerify.b64Offset
    fun r st ↦ st.pc = r.pc NativeRustcArm.Sphincs.SphincsVerify.b69Offset ∧ r.AtLayers st.data

/-- Region 3, FORS: from `b32` to `b69`. -/
def ForsSpec : Prop :=
  RegionSpec Run.AtFors NativeRustcArm.Sphincs.SphincsVerify.b32Offset
    fun r st ↦ st.pc = r.pc NativeRustcArm.Sphincs.SphincsVerify.b69Offset ∧ r.AtLayers st.data

/-- Region 4, the layers: from `b69` the machine returns what verification gives from layer 0 on,
its message the FORS key. -/
def LayersSpec : Prop :=
  RegionSpec Run.AtLayers NativeRustcArm.Sphincs.SphincsVerify.b69Offset
    fun r st ↦ r.Done (r.resultFrom 0 r.forsPk) st

end

end

end NativeRustcArm.SphincsVerifyProof
