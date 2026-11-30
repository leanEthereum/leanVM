module

public import X86.Pilot.ByteVecKit

/-!
# `AggregateProof::to_bytes`: the contract

`aggregation::proof::AggregateProof::to_bytes(&self) -> Vec<u8>` (returned through `out`): the deferred point's count
as a little-endian `u64` and its elements' sixteen bytes each (`encode`), then `verifier::Proof::write_bytes`: the
stream's length as a `u32` and each element's two words, the number of phases and each phase pruned (`write_phase`,
`crates/verifier/src/wire.rs`). `phaseBytes` and `proofBytes` transcribe `formal/lean_vm/LeanVM/Wire/Encoding.lean`'s
`phaseToBytes` and `Proof.toBytes` over the structure read from memory (`pathAt`, `phasesOf`): a `K` word is a
`BitVec 64` (`le8` its bytes), a digest its 32 bytes.

Layout (LTO's): `self` holds the point (ptr at 8, len at 16), the stream (ptr at 32, len at 40, 16-byte elements) and
the phases (ptr at 56, len at 64, 24-byte `Vec<MerklePath>` headers); a `MerklePath` is 56 bytes: the leaf (ptr at 8,
len at 16), the siblings (ptr at 32, len at 40, 32 bytes each), `leaf_index` at 48.

Frame (`ByteVecKit.Geo` `⟨264, 104⟩`): six pushes and 216 bytes, the output vector at `104(%rsp)`.
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit

@[expose] public section

/-! ## The encoding -/

/-- `write_u32`: a count's four little-endian bytes, modulo `2 ^ 32` (`u32Bytes`). -/
def u32le (v : Nat) : List UInt8 := (List.range 4).map fun k => UInt8.ofNat (v / 256 ^ k)

/-- A Merkle path: its position, its leaf's words, its siblings' bytes. -/
structure Path where
  idx : Nat
  leaf : List (BitVec 64)
  sibs : List (List UInt8)

/-- `dedup_by_key`: the first of each run of consecutive elements with the same key (`dedupByKey`). -/
def dedupByKey {α β : Type} [DecidableEq β] (key : α → β) : List α → List α
  | [] => []
  | a :: rest => match dedupByKey key rest with
    | [] => [a]
    | b :: kept => if key a = key b then a :: kept else a :: b :: kept

/-- `write_phase` (`phaseToBytes`): the queries' count and positions; the height, the leaf width and the row width;
the distinct paths' leaves past the common zeros; level by level, the siblings no other distinct path's node gives. -/
def phaseBytes (paths : List Path) : List UInt8 :=
  let height := (paths.head?.map fun p => p.sibs.length).getD 0
  let leafWords := (paths.head?.map fun p => p.leaf.length).getD 0
  let distinct := dedupByKey Path.idx (paths.mergeSort fun a b => a.idx ≤ b.idx)
  let zeros := ((distinct.map fun p => (p.leaf.takeWhile fun w => decide (w = 0)).length).min?).getD 0
  u32le paths.length ++ paths.flatMap (fun p => u32le p.idx) ++ u32le height ++ u32le leafWords ++
    u32le (leafWords - zeros) ++ distinct.flatMap (fun p => (p.leaf.drop zeros).flatMap le8) ++
    (List.range height).flatMap fun level =>
      let nodes := dedupByKey Prod.fst (distinct.map fun p => (p.idx >>> level, p.sibs.getD level []))
      (nodes.filter fun (node, _) => node ^^^ 1 ∉ nodes.map Prod.fst).flatMap Prod.snd

/-- `Proof::write_bytes` (`Proof.toBytes`): the stream's length and elements, the phases' count and phases. -/
def proofBytes (stream : List (BitVec 64 × BitVec 64)) (phases : List (List Path)) : List UInt8 :=
  u32le stream.length ++ stream.flatMap (fun e => le8 e.1 ++ le8 e.2) ++ u32le phases.length ++
    phases.flatMap phaseBytes

/-! ## The proof in memory -/

def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def selfOf (m : MachineData) : BitVec 64 := reg m .rsi
/-- `self`'s word at `o`. -/
def sw (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (selfOf m + BitVec.ofNat 64 o)
def pointP (m : MachineData) : BitVec 64 := sw m 8
def pointN (m : MachineData) : Nat := (sw m 16).toNat
def streamP (m : MachineData) : BitVec 64 := sw m 32
def streamN (m : MachineData) : Nat := (sw m 40).toNat
def phasesP (m : MachineData) : BitVec 64 := sw m 56
def phasesN (m : MachineData) : Nat := (sw m 64).toNat

/-- The path at `a`. -/
def pathAt (d : DataMem) (a : BitVec 64) : Path :=
  ⟨(word d (a + BitVec.ofNat 64 48)).toNat,
    (List.range (word d (a + BitVec.ofNat 64 16)).toNat).map fun j =>
      word d (word d (a + BitVec.ofNat 64 8) + BitVec.ofNat 64 (8 * j)),
    (List.range (word d (a + BitVec.ofNat 64 40)).toNat).map fun j =>
      bytesOf d (word d (a + BitVec.ofNat 64 32) + BitVec.ofNat 64 (32 * j)) 32⟩

/-- Phase `p`'s header and its paths' array. -/
def phA (m : MachineData) (p : Nat) : BitVec 64 := phasesP m + BitVec.ofNat 64 (24 * p)
def phP (m : MachineData) (p : Nat) : BitVec 64 := word m.dmem (phA m p + BitVec.ofNat 64 8)
def phN (m : MachineData) (p : Nat) : Nat := (word m.dmem (phA m p + BitVec.ofNat 64 16)).toNat
/-- Path `i` of phase `p`. -/
def pA (m : MachineData) (p i : Nat) : BitVec 64 := phP m p + BitVec.ofNat 64 (56 * i)

def phaseOf (m : MachineData) (p : Nat) : List Path := (List.range (phN m p)).map fun i => pathAt m.dmem (pA m p i)
def phasesOf (m : MachineData) : List (List Path) := (List.range (phasesN m)).map (phaseOf m)
def streamOf (m : MachineData) : List (BitVec 64 × BitVec 64) :=
  (List.range (streamN m)).map fun i =>
    (word m.dmem (streamP m + BitVec.ofNat 64 (16 * i)), word m.dmem (streamP m + BitVec.ofNat 64 (16 * i + 8)))

/-- **The encoding** `to_bytes` returns. -/
def enc (m : MachineData) : List UInt8 :=
  le8 (sw m 16) ++ bytesOf m.dmem (pointP m) (16 * pointN m) ++ proofBytes (streamOf m) (phasesOf m)

/-! ## The contract -/

/-- The frame: the caller's RSP at its calls 264 below the entry's, the output vector at `104(%rsp)`. -/
def G : Geo := ⟨264, 104⟩

/-- The returned vector's pointer and capacity. -/
def outP (m m' : MachineData) : BitVec 64 := word m'.dmem (outOf m + BitVec.ofNat 64 8)
def outC (m m' : MachineData) : Nat := (word m'.dmem (outOf m)).toNat

section
variable [AllocModel]

/-- Bytes the function only reads: data memory, not wrapping, apart (when not empty) from the window, the registry
and `out`. -/
structure Src (m : MachineData) (a : BitVec 64) (n : Nat) : Prop where
  map : Mapped m.dmem a n
  nw : NoWrap a n
  win : n ≠ 0 → Apart a n (Wc G m) (stack + 528)
  reg : n ≠ 0 → Apart a n base size
  out : n ≠ 0 → Apart a n (outOf m) 24

/-- Path `i` of phase `p`: its 56 bytes, its leaf's words and its siblings' bytes readable, the siblings apart from the
path; its position a `u32`, its siblings at least the phase's height (the first path's). -/
structure PathOk (m : MachineData) (p i : Nat) : Prop where
  src : Src m (pA m p i) 56
  leaf : Src m (word m.dmem (pA m p i + BitVec.ofNat 64 8)) (8 * (pathAt m.dmem (pA m p i)).leaf.length)
  sibs : Src m (word m.dmem (pA m p i + BitVec.ofNat 64 32)) (32 * (pathAt m.dmem (pA m p i)).sibs.length)
  idx : (pathAt m.dmem (pA m p i)).idx < 2 ^ 32
  height : (pathAt m.dmem (pA m p 0)).sibs.length ≤ (pathAt m.dmem (pA m p i)).sibs.length
  apS : (pathAt m.dmem (pA m p i)).sibs.length ≠ 0 →
    Apart (word m.dmem (pA m p i + BitVec.ofNat 64 32)) (32 * (pathAt m.dmem (pA m p i)).sibs.length) (pA m p i) 56

/-- Phase `p`: its header readable, apart from its paths; between 1 and 256 paths (the Rust asserts), each usable; the
height at most 32 and the leaf width at most 64 (the first path's). -/
structure PhaseOk (m : MachineData) (p : Nat) : Prop where
  src : Src m (phA m p) 24
  arr : Src m (phP m p) (56 * phN m p)
  pos : 0 < phN m p
  le : phN m p ≤ 256
  paths : ∀ i < phN m p, PathOk m p i
  height : (pathAt m.dmem (pA m p 0)).sibs.length ≤ 32
  width : (pathAt m.dmem (pA m p 0)).leaf.length ≤ 64
  apA : Apart (phA m p) 24 (phP m p) (56 * phN m p)

/-- The precondition: the window (`Win`), `out`'s 24 bytes data memory, not wrapping, apart from the window and the
registry; `self`, the point, the stream and the phases readable; the stream's length a `u32`, at most 8 phases, each
usable (the Rust panics otherwise); the encoding below `2 ^ 60` bytes. -/
structure Pre (m : MachineData) : Prop where
  win : Win G m
  oMap : Mapped m.dmem (outOf m) 24
  oNw : NoWrap (outOf m) 24
  oW : Apart (outOf m) 24 (Wc G m) (stack + 528)
  oG : Apart (outOf m) 24 base size
  self : Src m (selfOf m) 72
  point : Src m (pointP m) (16 * pointN m)
  stream : Src m (streamP m) (16 * streamN m)
  phases : Src m (phasesP m) (24 * phasesN m)
  sLt : streamN m < 2 ^ 32
  pLe : phasesN m ≤ 8
  phase : ∀ p < phasesN m, PhaseOk m p
  lenOk : (enc m).length ≤ 2 ^ 60

/-- The postcondition: `out` is a vector holding `enc m` (its length, its bytes), its buffer live with its capacity,
data memory, not wrapping, apart from the registry and not data memory at the entry; every byte outside `out`, the
stack below the return address, the registry and the bytes that were not data memory as it was; the callee-saved
registers, the data memory and DF kept. -/
def Post (m m' : MachineData) : Prop :=
  word m'.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (enc m).length ∧
    bytesOf m'.dmem (outP m m') (enc m).length = enc m ∧ (enc m).length ≤ outC m m' ∧ outC m m' < 2 ^ 63 ∧
    outP m m' ≠ 0 ∧ live m'.dmem (outP m m') = some (outC m m') ∧ Mapped m'.dmem (outP m m') (outC m m') ∧
    NoWrap (outP m m') (outC m m') ∧ Apart (outP m m') (outC m m') base size ∧
    (∀ i < outC m m', m.dmem.get? (outP m m' + BitVec.ofNat 64 i) = none) ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (outOf m) 24 q ∨ Xf G m q) ∧ Saved m m'

end

end

end X86.Pilot.ToBytes
