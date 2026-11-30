module

public import X86.Pilot.ToBytesSearch

/-!
# `AggregateProof::to_bytes`: the encoding as the binary's loops write it

`preBytes`: everything before the phases (the point's count and bytes, the stream's length and words, the phases'
count), so `enc m = preBytes m ++ (phasesOf m).flatMap phaseBytes` (`enc_eq`). A phase as its loops write it
(`phaseBytes_eq`): the queries' count (`u32le`), each query's position (`idxBytes`), the height, the leaf width and
the row width (`hdrBytes`), each distinct path's leaf past the zeros (`leafBytes`), each level's siblings
(`levelBytes`), over the distinct paths by insertion (`dIdx`, `ToBytesSort.distinctOf`) and their common zeros
(`zerosOf`).
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Pilot.ByteVecKit X86.Pilot.ToBytesSort

@[expose] public section

/-! ## Before the phases -/

/-- The stream's words' bytes. -/
def streamBytes (s : List (BitVec 64 × BitVec 64)) : List UInt8 := s.flatMap fun e => le8 e.1 ++ le8 e.2

/-- The point's count and bytes, the stream's length and words, the phases' count. -/
def preBytes (m : MachineData) : List UInt8 :=
  le8 (sw m 16) ++ bytesOf m.dmem (pointP m) (16 * pointN m) ++ u32le (streamN m) ++ streamBytes (streamOf m) ++
    u32le (phasesN m)

theorem streamOf_length (m : MachineData) : (streamOf m).length = streamN m := by simp [streamOf]
theorem phasesOf_length (m : MachineData) : (phasesOf m).length = phasesN m := by simp [phasesOf]

/-- **The encoding** before and after the phases. -/
theorem enc_eq (m : MachineData) : enc m = preBytes m ++ (phasesOf m).flatMap phaseBytes := by
  simp only [enc, preBytes, proofBytes, streamBytes, streamOf_length, phasesOf_length, List.append_assoc]

/-- The phases before `p`. -/
def donePh (m : MachineData) (p : Nat) : List UInt8 := ((phasesOf m).take p).flatMap phaseBytes

theorem donePh_succ {m : MachineData} {p : Nat} (hp : p < phasesN m) :
    donePh m (p + 1) = donePh m p ++ phaseBytes (phaseOf m p) := by
  unfold donePh
  rw [List.take_add_one, List.flatMap_append]
  congr 1
  rw [List.getElem?_eq_getElem (by rw [phasesOf_length]; exact hp)]
  simp [phasesOf]

theorem donePh_all (m : MachineData) : donePh m (phasesN m) = (phasesOf m).flatMap phaseBytes := by
  unfold donePh
  rw [List.take_of_length_le (by rw [phasesOf_length]; exact Nat.le_refl _)]

/-! ## A phase -/

/-- Path `i` of phase `p`. -/
def path (m : MachineData) (p i : Nat) : Path := pathAt m.dmem (pA m p i)

/-- Its position, the insertion's key. -/
def pkey (m : MachineData) (p : Nat) (i : Nat) : Nat := (path m p i).idx

/-- The distinct paths' indices, by insertion. -/
def dIdx (m : MachineData) (p : Nat) : List Nat := distinctOf (pkey m p) (phN m p)

/-- A leaf's zero words before its first nonzero one. -/
def lz (pa : Path) : Nat := (pa.leaf.takeWhile fun w => decide (w = 0)).length

/-- The height and the leaf width: the first path's. -/
def heightOf (m : MachineData) (p : Nat) : Nat := (path m p 0).sibs.length
def widthOf (m : MachineData) (p : Nat) : Nat := (path m p 0).leaf.length

/-- The distinct paths' common zeros: the least of their leaves' leading zeros. -/
def zerosOf (m : MachineData) (p : Nat) : Nat := (((dIdx m p).map fun j => lz (path m p j)).min?).getD 0

/-- The queries' positions. -/
def idxBytes (m : MachineData) (p : Nat) (n : Nat) : List UInt8 :=
  (List.range n).flatMap fun i => u32le (pkey m p i)

/-- The height, the leaf width, the row width. -/
def hdrBytes (m : MachineData) (p : Nat) : List UInt8 :=
  u32le (heightOf m p) ++ u32le (widthOf m p) ++ u32le (widthOf m p - zerosOf m p)

/-- Distinct path `j`'s leaf past the zeros. -/
def leafB (m : MachineData) (p z j : Nat) : List UInt8 := ((path m p j).leaf.drop z).flatMap le8

/-- The leaves of the distinct paths `js`. -/
def leafBytes (m : MachineData) (p : Nat) (js : List Nat) : List UInt8 := js.flatMap (leafB m p (zerosOf m p))

/-- Level `l`'s nodes: each distinct path's node and sibling, the first of each node. -/
def nodesOf (m : MachineData) (p l : Nat) : List (Nat × List UInt8) :=
  dedupByKey Prod.fst ((dIdx m p).map fun j => ((path m p j).idx >>> l, (path m p j).sibs.getD l []))

/-- Level `l`'s siblings no other node gives. -/
def levelB (m : MachineData) (p l : Nat) : List UInt8 :=
  ((nodesOf m p l).filter fun x => x.1 ^^^ 1 ∉ (nodesOf m p l).map Prod.fst).flatMap Prod.snd

/-- The levels below `h`. -/
def levelBytes (m : MachineData) (p h : Nat) : List UInt8 := (List.range h).flatMap (levelB m p)

/-- **A phase as its loops write it.** -/
theorem phaseBytes_eq (m : MachineData) (p : Nat) (hn : 0 < phN m p) :
    phaseBytes (phaseOf m p) = u32le (phN m p) ++ idxBytes m p (phN m p) ++ hdrBytes m p ++
      leafBytes m p (dIdx m p) ++ levelBytes m p (heightOf m p) := by
  have hd := distinct_paths (fun i => pathAt m.dmem (pA m p i)) (phN m p)
  have hhead : (phaseOf m p).head? = some (path m p 0) := by
    unfold phaseOf
    rw [List.head?_map, List.head?_range]
    simp only [show phN m p ≠ 0 by omega, ↓reduceIte, Option.map_some]
    rfl
  unfold phaseBytes
  simp only [hhead, Option.map_some, Option.getD_some]
  rw [show (phaseOf m p).mergeSort (fun a b => decide (a.idx ≤ b.idx)) =
    ((List.range (phN m p)).map fun i => pathAt m.dmem (pA m p i)).mergeSort (fun a b => decide (a.idx ≤ b.idx))
    from rfl, hd]
  simp only [phaseOf, List.length_map, List.length_range, List.flatMap_map, List.map_map, List.append_assoc]
  rfl

end

end X86.Pilot.ToBytes
