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

rustc compiles `rustc/sphincs.rs`'s `sphincs_verify(pk, msg, sig)` (directives `0` to `1505` of
`NativeRustcArm.Sphincs.SphincsVerify`, blocks `b0` to `b114`, assembly
`rustc/asm/signatures-aarch64.s`). It calls `memcpy`, `memset`, `Hasher::update`,
`Hasher::finalize`, `keccak_f` (the FORS trees inline `Hasher::update`'s buffer loop and
`Hasher::finalize`), `wots_leaf` and `tree_fold` (three calls each, the layers unrolled).

## The frame

The prologue saves X29, X30, X28 to X19 at `SP₀ - 96` (`savedBytes`), probes six pages and
allocates `1104` more bytes: the frame is the `frameSize = 25776` bytes from `base = SP₀ - 25776`,
SP stays `base`, X29 is `base + 25680`. The callees use at most `calleeStack` (`wots_leaf`'s) bytes
below `base`. Offsets from `base`:

- `0, 8, 16, 24`: the index words (`IdxWords`); `32` the leaves' address, `40` the current FORS
  opening, `48` the message pointer, then the tree's big-endian bytes.
- `56`: `pk` (36 bytes: `PK.seed`, then `PK.root` at `74`).
- `92`: the parsed signature (9930 bytes, `Inputs`): the 28 FORS openings (path, then secret: 198
  each), the three layers (72 chain values, then the counter as a little-endian word: 1300 each,
  from `5636`), the 26 path nodes (`9536`), the randomizer (`10004`).
- `10024`, `10048 ..`: scratch of the parse (the randomizer's, the paths' and the layers' copies up
  to `19952`); `10520`: hasher A (344 bytes; state, buffer `10720`, `buf_len` `10856`), also the
  digest input (132 bytes) and the leaves before their copy, and `wots_leaf`'s and `tree_fold`'s output.
- `16064`, `17360`: the layers' chain copies during the parse, then the first node of a FORS level;
  `18656`: a level's two children; `21248`: the second digest, then the layer leaf;
  `22544`: the digest (39 bytes), then the 22-byte address of a FORS node, then the `OtsKey`
  (24 bytes: layer, tree at `8`, leaf at `16`); `23840`: the digest input copy (132 bytes),
  the index word, `23848` the 28 leaves as words.
- `25136`: the 28 FORS roots (504 bytes); `25640`: `signed`, the current layer's message (a 32-byte
  digest, 18 bytes used); `25680`: the saved registers.

## The regions

1. **Parse** `b0` to `b36`: prologue, probe loop `b1`, `pk` copy, the 28 openings' loop `b3`
   (three `memcpy`s each), the layers' loops `b6`, `b9`, `b12` and `memcpy`s, the counters
   (`rev`), the assembly of the parsed signature (`memcpy`s at `92`). Exit: `AtDigest` at `b36`.
2. **Digest** `b36` to `b46`: the digest input at `10520`, its copy, `Hasher` memset, `update`,
   `finalize`, `update` of the byte `1`, `finalize`; the digest's 39 bytes at `22544`; the 28
   leaves (loop at directive `613`), the index words. Exit: `AtFors` at `b46`.
3. **FORS** `b46` to `b83`: 28 trees (loop `b46`, directives `720` to `1251`), each a leaf hash by
   calls and ten levels of an inlined hash (`b47` to `b77`); the roots at `25136`; the key's hash
   (`b78` to `b83`). Exit: `AtForsEnd` at `b78`, then `AtLayers` at `b83`.
4. **Layers** `b83` to `b112`: `wots_leaf` then `tree_fold`, three times; a layer without codeword
   goes to `b113`; then the comparison with `PK.root` (18 bytes), `b113` (`mov x0, xzr`) and the
   epilogue `b114`.
5. **Panics** `b111`, `b112`: `slice_index_fail`.
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustc.Keccak NativeRustc.Sphincs LeanVM.Protocol.KeccakHash Native.Keccak

@[expose] public section

/-! ## The frame -/

/-- The frame: the 96 bytes of saved registers, six pages of probes and `1104`. -/
def frameSize : Nat := 96 + 6 * 4096 + 1104

/-- The saved registers' offset in the frame. -/
def savedOff : Nat := frameSize - 96

/-- The stack the deepest callee uses, `wots_leaf`'s. -/
def calleeStack : Nat := wotsLeafStack

/-- The stack `sphincs_verify` uses: its frame and the deepest callee's. -/
def sphincsStack : Nat := frameSize + calleeStack

/-- The label of `FRAME`, `0 | len(CONTEXT) | CONTEXT`, in rustc's data. -/
def frameLabel : String := ".Lanon.cb197ab33080babb539ef87787977ec7.5"

/-- The label of the byte `1`, `H_msg`'s second domain separator. -/
def oneLabel : String := ".Lanon.cb197ab33080babb539ef87787977ec7.6"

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
  hsig : sigBytes.length = 9930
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
/-- `H_msg`'s 64 bytes. -/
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

/-- Digest bytes `35 .. 38` as a number, `ldrb`s combined. -/
def top24 : UInt64 :=
  ((r.dg.getD 35 0).toUInt64 <<< 16) ||| ((r.dg.getD 36 0).toUInt64 <<< 8) |||
    (r.dg.getD 37 0).toUInt64
/-- The word at `0`: the digest's three bytes, shifted. -/
def w0 : UInt64 := r.top24 <<< 8
/-- The word at `8`: the tree's 18 bits of it. -/
def w8 : UInt64 := r.w0 &&& 0x3ffff00
/-- The word at `16`: the first layer's tree. -/
def tree0 : UInt64 := (r.w0 >>> 8) &&& 0x3ffff
/-- The word at `24`: the first layer's leaf, digest byte `38`. -/
def leaf0 : UInt64 := (r.dg.getD 38 0).toUInt64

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

/-- **The precondition**: the stack, the round constants, `FRAME` and the byte `1` in rustc's data,
and the three raw-byte input buffers (`pk`, `msg`, `sig`) in place, apart from the stack. -/
def Pre [Labels] : Prop :=
  StackOk r.m0 sphincsStack ∧ RcAt r.m0 sphincsStack ∧
    BytesAt r.m0.dmem (label frameLabel).toBitVec NativeRustc.Sphincs.frame ∧
    NoWrap (label frameLabel).toBitVec 42 ∧
    Apart (label frameLabel).toBitVec 42 (stackBelow r.m0 sphincsStack) sphincsStack ∧
    BytesAt r.m0.dmem (label oneLabel).toBitVec [1] ∧ NoWrap (label oneLabel).toBitVec 1 ∧
    Apart (label oneLabel).toBitVec 1 (stackBelow r.m0 sphincsStack) sphincsStack ∧
    BytesAt r.m0.dmem r.pkPtr r.pkBytes ∧ NoWrap r.pkPtr 36 ∧
    Apart r.pkPtr 36 (stackBelow r.m0 sphincsStack) sphincsStack ∧
    BytesAt r.m0.dmem r.msgPtr r.msgBytes ∧ NoWrap r.msgPtr 36 ∧
    Apart r.msgPtr 36 (stackBelow r.m0 sphincsStack) sphincsStack ∧
    BytesAt r.m0.dmem r.sigPtr r.sigBytes ∧ NoWrap r.sigPtr 9930 ∧
    Apart r.sigPtr 9930 (stackBelow r.m0 sphincsStack) sphincsStack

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

/-- The FORS openings in rustc's layout, 28 of 198 bytes. -/
def forsMem : List UInt8 := (r.sig.fors.map openingMem).flatten

/-- Layer `l`'s signature in rustc's layout, 1300 bytes. -/
def layerBytes (l : Nat) : List UInt8 := layerMem (r.layerSig l)

/-- The 26 path nodes, 468 bytes. -/
def pathsMem : List UInt8 := r.sig.paths.flatten

/-- **The key and the parsed signature in the frame**: `LeanSphincsSignature` as rustc lays it
out: the FORS openings at `92`, the three layers at `5636`, `6936` and `8236`, the path nodes at
`9536`, the randomizer at `10004`; the key at `56`. -/
def Inputs (m : MachineData) : Prop :=
  BytesAt m.dmem (r.off 56) r.pkBytes ∧ BytesAt m.dmem (r.off 92) r.forsMem ∧
    BytesAt m.dmem (r.off 5636) (r.layerBytes 0) ∧ BytesAt m.dmem (r.off 6936) (r.layerBytes 1) ∧
    BytesAt m.dmem (r.off 8236) (r.layerBytes 2) ∧ BytesAt m.dmem (r.off 9536) r.pathsMem ∧
    BytesAt m.dmem (r.off 10004) r.sig.randomizer

/-- The index's words at `0`, `8`, `16`, `24`: what the layers' keys are computed from. -/
def IdxWords (m : MachineData) : Prop :=
  r.WordAt m 0 r.w0 ∧ r.WordAt m 8 r.w8 ∧ r.WordAt m 16 r.tree0 ∧ r.WordAt m 24 r.leaf0

/-- **Done**: returned to the caller with `v` in X0, no byte changed outside the stack area, its
registers and memory kept. -/
def Done (v : Bool) (st : MachineState) : Prop :=
  st.pc = retOf r.m0 ∧ st.data.regs.X0 = (if v then 1 else 0) ∧
    SameOutside r.m0.dmem st.data.dmem r.StackArea ∧ Saved r.m0 st.data

/-! ## The states between regions -/

/-- **At `b36`** (after the parse): the key at `56`, the parsed signature (`Inputs`), the message
pointer at `48`; X23 `base + 92`, X21 the randomizer's address `base + 10004`, X27 `base + 10048`, X20 `base + 22544`. -/
def AtDigest (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ r.WordAt m 48 (UInt64.ofBitVec r.msgPtr) ∧
    RegIs m .X23 (r.off 92) ∧ RegIs m .X21 (r.off 10004) ∧ RegIs m .X27 (r.off 10048) ∧
    RegIs m .X20 (r.off 22544)

/-- The registers of the FORS loop after tree `c - 1`, at its head `b46`: X8 the tree's
big-endian word, X9 `198`, X10 `base + 92`, X11 `3`, X20 the hasher's buffer `base + 10720`, X21
`base + 22544`, X24 the leaves, X25 `136`, X26 the first layer's leaf shifted by 24, X28 `c`. -/
def ForsRegs (c : Nat) (m : MachineData) : Prop :=
  wordBytes (m.regs.getXReg .X8) = be64 r.tree0 ∧ RegIs m .X9 198 ∧ RegIs m .X10 (r.off 92) ∧
    RegIs m .X11 3 ∧ RegIs m .X20 (r.off 10720) ∧ RegIs m .X21 (r.off 22544) ∧
    RegIs m .X24 (r.off 23848) ∧ RegIs m .X25 136 ∧
    RegIs m .X26 ((r.leaf0 <<< 24).toBitVec) ∧ RegIs m .X28 (BitVec.ofNat 64 c)

/-- **At `b46`** (after the digest), the FORS loop's head with no tree done: the index's words, the
28 leaves as words at `23848` and their address at `32`, the tree's big-endian bytes at `48`. -/
def AtFors (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ r.IdxWords m ∧ r.ForsRegs 0 m ∧
    BytesAt m.dmem (r.off 23848) (wordsBytes (r.leaves.map Nat.toUInt64)) ∧
    r.WordAt m 32 (r.addr 23848) ∧ BytesAt m.dmem (r.off 48) (be64 r.tree0)

/-- **At `b78`** (after the 28 trees): the 28 roots at `25136`; X8 the tree's big-endian word, X21
`base + 22544`, X26 the leaf shifted, X22 hasher A, X23 `base + 21248`. -/
def AtForsEnd (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ r.IdxWords m ∧
    BytesAt m.dmem (r.off 25136) ((List.range 28).map r.forsRoot).flatten ∧
    wordBytes (m.regs.getXReg .X8) = be64 r.tree0 ∧ RegIs m .X21 (r.off 22544) ∧
    RegIs m .X26 ((r.leaf0 <<< 24).toBitVec) ∧ RegIs m .X22 (r.off 10520) ∧
    RegIs m .X23 (r.off 21248)

/-- **At `b83`** (after the FORS key): `signed`, the first layer's message, at `25640`; X19 and X22
hasher A, X21 `base + 22544`, X23 `base + 21248`. -/
def AtLayers (m : MachineData) : Prop :=
  r.Frame m ∧ r.Inputs m ∧ r.IdxWords m ∧ BytesAt m.dmem (r.off 25640) r.forsPk ∧
    RegIs m .X19 (r.off 10520) ∧ RegIs m .X22 (r.off 10520) ∧ RegIs m .X21 (r.off 22544) ∧
    RegIs m .X23 (r.off 21248)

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

/-- Region 1, the parse: from the entry to `b36`. -/
def ParseSpec : Prop :=
  RegionSpec (fun r m ↦ m = r.m0) NativeRustcArm.Sphincs.SphincsVerify.b0Offset
    fun r st ↦ st.pc = r.pc NativeRustcArm.Sphincs.SphincsVerify.b36Offset ∧ r.AtDigest st.data

/-- Region 2, the digest: from `b36` to `b46`. -/
def DigestSpec : Prop :=
  RegionSpec Run.AtDigest NativeRustcArm.Sphincs.SphincsVerify.b36Offset
    fun r st ↦ st.pc = r.pc NativeRustcArm.Sphincs.SphincsVerify.b46Offset ∧ r.AtFors st.data

/-- Region 3a, the FORS trees: from `b46` to `b78`. -/
def ForsTreesSpec : Prop :=
  RegionSpec Run.AtFors NativeRustcArm.Sphincs.SphincsVerify.b46Offset
    fun r st ↦ st.pc = r.pc NativeRustcArm.Sphincs.SphincsVerify.b78Offset ∧ r.AtForsEnd st.data

/-- Region 3b, the FORS key: from `b78` to `b83`. -/
def ForsKeySpec : Prop :=
  RegionSpec Run.AtForsEnd NativeRustcArm.Sphincs.SphincsVerify.b78Offset
    fun r st ↦ st.pc = r.pc NativeRustcArm.Sphincs.SphincsVerify.b83Offset ∧ r.AtLayers st.data

/-- Region 3, FORS: from `b46` to `b83`. -/
def ForsSpec : Prop :=
  RegionSpec Run.AtFors NativeRustcArm.Sphincs.SphincsVerify.b46Offset
    fun r st ↦ st.pc = r.pc NativeRustcArm.Sphincs.SphincsVerify.b83Offset ∧ r.AtLayers st.data

/-- Region 4, the layers: from `b83` the machine returns what verification gives from layer 0 on,
its message the FORS key. -/
def LayersSpec : Prop :=
  RegionSpec Run.AtLayers NativeRustcArm.Sphincs.SphincsVerify.b83Offset
    fun r st ↦ r.Done (r.resultFrom 0 r.forsPk) st

end

end

end NativeRustcArm.SphincsVerifyProof
