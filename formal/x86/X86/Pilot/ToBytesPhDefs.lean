module

public import X86.Pilot.ToBytesCuts

/-!
# `write_phase`: the buffers, the slots and the bytes at its cuts

A phase owns two heap buffers besides the output vector: `distinct` (`Vec<&MerklePath>`, its header at `128(%rsp)`:
`DV`, the pointers of the paths `dl` in order) and, per level, `nodes` (40-byte `(u64, [u8; 32])` elements at
`nb`: `NB`). `Buf`: a block the function owns, allocated after the entry and apart from the output vector's buffer.
The slots each part of the phase reads (`wsQ` and its extensions, offsets from `B G m`) and the bytes the vector
holds at each cut (`b266` to `b430`, `phaseBytes_eq`'s pieces).
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Pilot.ToBytesSort

@[expose] public section

/-! ## The phase's quantities -/

/-- The height's and the leaf width's words (the first path's). -/
def hW (m : MachineData) (p : Nat) : BitVec 64 := word m.dmem (pA m p 0 + BitVec.ofNat 64 40)
def lW (m : MachineData) (p : Nat) : BitVec 64 := word m.dmem (pA m p 0 + BitVec.ofNat 64 16)
/-- A path's position word, leaf pointer and sibling pointer. -/
def idxW (m : MachineData) (p i : Nat) : BitVec 64 := word m.dmem (pA m p i + BitVec.ofNat 64 48)
def leafP (m : MachineData) (p i : Nat) : BitVec 64 := word m.dmem (pA m p i + BitVec.ofNat 64 8)
def sibP (m : MachineData) (p i : Nat) : BitVec 64 := word m.dmem (pA m p i + BitVec.ofNat 64 32)

/-- The distinct paths' count. -/
def dN (m : MachineData) (p : Nat) : Nat := (dIdx m p).length
/-- Distinct path `t` (an index into the phase). -/
def dAt (m : MachineData) (p t : Nat) : Nat := (dIdx m p).getD t 0

/-- Level `l`'s node of path `j`: its position shifted, its sibling. -/
def nodeOf (m : MachineData) (p l j : Nat) : Nat × List UInt8 :=
  ((path m p j).idx >>> l, (path m p j).sibs.getD l [])

/-- Level `l`'s nodes before the dedup: one per distinct path. -/
def esOf (m : MachineData) (p l : Nat) : List (Nat × List UInt8) := (dIdx m p).map (nodeOf m p l)

theorem nodesOf_eq (m : MachineData) (p l : Nat) : nodesOf m p l = dedupByKey Prod.fst (esOf m p l) := rfl

/-- The insertion's search key at position `j` of `dl`, and the key searched. -/
def kAt (m : MachineData) (p : Nat) (dl : List Nat) (j : Nat) : Nat := pkey m p (dl.getD j 0)

/-- Level `l`'s search key at node `t`. -/
def nAt (m : MachineData) (p l t : Nat) : Nat := ((nodesOf m p l).getD t (0, [])).1

/-! ## The bytes at the cuts -/

/-- Before the phase. -/
def bs0 (m : MachineData) (p : Nat) : List UInt8 := preBytes m ++ donePh m p

/-- The queries' count and the first `i` positions. -/
def b266 (m : MachineData) (p i : Nat) : List UInt8 := bs0 m p ++ u32le (phN m p) ++ idxBytes m p i

/-- Then the header and the first `j` distinct leaves. -/
def b314 (m : MachineData) (p j : Nat) : List UInt8 :=
  b266 m p (phN m p) ++ hdrBytes m p ++ leafBytes m p ((dIdx m p).take j)

/-- Then distinct leaf `j`'s words from the zeros to `w`. -/
def b328 (m : MachineData) (p j w : Nat) : List UInt8 :=
  b314 m p j ++ (((path m p (dAt m p j)).leaf.drop (zerosOf m p)).take (w - zerosOf m p)).flatMap le8

/-- Then the first `l` levels. -/
def b351 (m : MachineData) (p l : Nat) : List UInt8 := b314 m p (dN m p) ++ levelBytes m p l

/-- Then level `l`'s first `t` nodes' siblings that no other node gives. -/
def b430 (m : MachineData) (p l t : Nat) : List UInt8 :=
  b351 m p l ++ (((nodesOf m p l).take t).filter fun x => x.1 ^^^ 1 ∉ (nodesOf m p l).map Prod.fst).flatMap Prod.snd

/-! ## The slots -/

/-- The phase's slots: the next phase, the height and width words, `distinct`'s header (capacity `c`, pointer `q`,
length `len`). -/
def wsQ (m : MachineData) (p : Nat) (c q : BitVec 64) (len : Nat) : List (Nat × BitVec 64) :=
  ws102 m ++ [(184, phA m (p + 1)), (96, hW m p), (200, lW m p), (144, c), (152, q), (160, BitVec.ofNat 64 len)]

/-- The insertion's: the queries' count, the paths' end. -/
def ws131 (m : MachineData) (p : Nat) (c q : BitVec 64) (len : Nat) : List (Nat × BitVec 64) :=
  wsQ m p c q len ++ [(104, BitVec.ofNat 64 (phN m p)), (24, pA m p (phN m p))]

/-- Past the insertion: the queries' count. -/
def wsZ (m : MachineData) (p : Nat) (c q : BitVec 64) : List (Nat × BitVec 64) :=
  wsQ m p c q (dN m p) ++ [(104, BitVec.ofNat 64 (phN m p))]

/-- The zeros' loops: the distinct paths' bytes. -/
def ws223 (m : MachineData) (p : Nat) (c q : BitVec 64) : List (Nat × BitVec 64) :=
  wsZ m p c q ++ [(192, BitVec.ofNat 64 (8 * dN m p))]

/-- The positions' loop: the zeros, the distinct count, pointer and end. -/
def ws266 (m : MachineData) (p : Nat) (c q : BitVec 64) : List (Nat × BitVec 64) :=
  ws223 m p c q ++ [(72, BitVec.ofNat 64 (zerosOf m p)), (88, BitVec.ofNat 64 (dN m p)), (80, q),
    (112, q + BitVec.ofNat 64 (8 * dN m p))]

/-- The leaves' loops: the zeros' bytes in place of the queries' count. -/
def ws314 (m : MachineData) (p : Nat) (c q : BitVec 64) : List (Nat × BitVec 64) :=
  wsQ m p c q (dN m p) ++ [(192, BitVec.ofNat 64 (8 * dN m p)), (72, BitVec.ofNat 64 (zerosOf m p)),
    (88, BitVec.ofNat 64 (dN m p)), (80, q), (112, q + BitVec.ofNat 64 (8 * dN m p)),
    (104, BitVec.ofNat 64 (8 * zerosOf m p))]

/-- The levels' loop: the distinct count and pointer. -/
def ws351 (m : MachineData) (p : Nat) (c q : BitVec 64) : List (Nat × BitVec 64) :=
  wsQ m p c q (dN m p) ++ [(192, BitVec.ofNat 64 (8 * dN m p)), (88, BitVec.ofNat 64 (dN m p)), (80, q)]

/-- A level's collection: `nodes`' header. -/
def ws382 (m : MachineData) (p : Nat) (c q nb : BitVec 64) : List (Nat × BitVec 64) :=
  ws351 m p c q ++ [(208, BitVec.ofNat 64 (dN m p)), (216, nb), (224, 0)]

/-- Past the collection: the buffer's bytes, its capacity, the next level. -/
def ws411 (m : MachineData) (p : Nat) (c q nb : BitVec 64) (l : Nat) : List (Nat × BitVec 64) :=
  ws382 m p c q nb ++ [(24, BitVec.ofNat 64 (40 * dN m p)), (72, BitVec.ofNat 64 (dN m p)),
    (112, BitVec.ofNat 64 (l + 1))]

/-- The phase's end: `distinct`'s pointer. -/
def ws501 (m : MachineData) (p : Nat) (c q : BitVec 64) : List (Nat × BitVec 64) :=
  wsQ m p c q (dN m p) ++ [(80, q)]

/-! ## The buffers -/

section
variable [AllocModel]

/-- **A block the function owns**: live, data memory, not wrapping, apart from the registry, not data memory at the
entry, apart from the output vector's buffer. -/
structure Buf (m : MachineData) (d : DataMem) (q : BitVec 64) (n : Nat) : Prop where
  nz : q ≠ 0
  lv : live d q = some n
  map : Mapped d q n
  nw : NoWrap q n
  reg : Apart q n base size
  fresh : ∀ i < n, m.dmem.get? (q + BitVec.ofNat 64 i) = none
  out : capW d (V G m) ≠ 0 → Apart q n (ptrW d (V G m)) (capW d (V G m))

/-- **`distinct`**: capacity `c`, pointer `q`, the pointers of the paths `dl`. -/
structure DV (m : MachineData) (p : Nat) (c q : BitVec 64) (dl : List Nat) (d : DataMem) : Prop where
  le : dl.length ≤ c.toNat
  cap : c.toNat * 8 < 2 ^ 63
  buf : c.toNat ≠ 0 → Buf m d q (c.toNat * 8)
  el : ∀ j < dl.length, word d (q + BitVec.ofNat 64 (8 * j)) = pA m p (dl.getD j 0)

/-- A node at `a`: its key word, its sibling's bytes. -/
structure NodeAt (d : DataMem) (a : BitVec 64) (v : Nat × List UInt8) : Prop where
  key : word d a = BitVec.ofNat 64 v.1
  sib : bytesOf d (a + BitVec.ofNat 64 8) 32 = v.2

/-- **`nodes`** at `nb`, `n` elements: the first `es`, and from `r` on the elements of `rest` at their places. -/
structure NB (m : MachineData) (nb : BitVec 64) (n : Nat) (es : List (Nat × List UInt8)) (r : Nat)
    (rest : List (Nat × List UInt8)) (d : DataMem) : Prop where
  buf : Buf m d nb (40 * n)
  le : es.length ≤ r
  rn : r ≤ n
  el : ∀ t < es.length, NodeAt d (nb + BitVec.ofNat 64 (40 * t)) (es.getD t (0, []))
  tl : ∀ t, r ≤ t → t < n → NodeAt d (nb + BitVec.ofNat 64 (40 * t)) (rest.getD t (0, []))

end

end

end X86.Pilot.ToBytes
