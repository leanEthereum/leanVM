module

public import ProverAsm.Model.End.Layout
public import ProverAsm.Model.Layout.LayoutOf
public import Bridge.ProverAsm.Statement.Commit.Layout

/-!
# The heap blocks of a `Layout`

`layoutBlocks L d a`: the heap blocks of the `Layout` at `a` that holds the model's `L` in the memory `d`, in the order
in which `drop_glue::<cpu::layout::Layout>` frees them. For each `Vec<Block>`: each block's `Vec<Coord>` (each `sum`
coordinate's own `Vec<Coord>` first), then the buffer. The placements' buffer is last. A `Vec`'s buffer has its
capacity times the element's size in bytes, and there is none at capacity `0`.

The layouts, from the pinned assembly: a `Vec` is `(cap, ptr, len)`. `Layout` has `push`, `pull` and `count` at `0`,
`24`
and `48`, and the placements at `72` (24 bytes each). A `Block` is 40 bytes, its `Vec<Coord>` at `0`. A `Coord` is 32
bytes, its tag at `0` and a `sum`'s `Vec<Coord>` at `8`.

`layoutHeight L` is the depth of `sum`s inside `sum`s: the drop calls itself once for each level.
-/

namespace ProverAsm.Contract.Bus.LayoutDrop

open NativeRustcX64 ProverAsm.Model.End ProverAsm.Model.Layout
open ProverAsm.Statement.Commit (off)

@[expose] public section

/-- The buffer's address of the `Vec` at `a`. -/
def bufOf (d : DataMem) (a : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (fieldOf d a 1)

/-- The heap block of the `Vec` at `a`, its elements of `size` bytes: none at capacity `0`. -/
def vecBuf (d : DataMem) (size : Nat) (a : BitVec 64) : List HeapBlock :=
  if fieldOf d a 0 = 0 then [] else [(bufOf d a, size * fieldOf d a 0)]

mutual

/-- The heap blocks of the `Coord` `c` at `a`. -/
def coordBlocks (d : DataMem) : BitVec 64 → Coord → List HeapBlock
  | a, .sum cs => coordsBlocks d (bufOf d (off a 8)) cs ++ vecBuf d 32 (off a 8)
  | _, _ => []

/-- The heap blocks of the `Coord`s `cs` from `p`, 32 bytes each. -/
def coordsBlocks (d : DataMem) : BitVec 64 → List Coord → List HeapBlock
  | _, [] => []
  | p, c :: cs => coordBlocks d p c ++ coordsBlocks d (off p 32) cs

end

/-- The heap blocks of the `Vec<Coord>` at `v` that holds `cs`. -/
def coordsVecBlocks (d : DataMem) (v : BitVec 64) (cs : List Coord) : List HeapBlock :=
  coordsBlocks d (bufOf d v) cs ++ vecBuf d 32 v

/-- The heap blocks of the `Block`s `bs` from `p`, 40 bytes each. -/
def blocksBlocks (d : DataMem) : BitVec 64 → List Block → List HeapBlock
  | _, [] => []
  | p, b :: bs => coordsVecBlocks d p b.coords ++ blocksBlocks d (off p 40) bs

/-- The heap blocks of the `Vec<Block>` at `v` that holds `bs`. -/
def blocksVecBlocks (d : DataMem) (v : BitVec 64) (bs : List Block) : List HeapBlock :=
  blocksBlocks d (bufOf d v) bs ++ vecBuf d 40 v

/-- **The heap blocks of the `Layout` at `a` that holds `L`**, in the order of its drop. -/
def layoutBlocks (L : LayoutRs) (d : DataMem) (a : BitVec 64) : List HeapBlock :=
  blocksVecBlocks d a L.push ++ blocksVecBlocks d (off a 24) L.pull ++ blocksVecBlocks d (off a 48) L.count ++
    vecBuf d 24 (off a 72)

mutual

/-- The depth of `sum`s in a coordinate: `0` for one that is no `sum`. -/
def coordHeight : Coord → Nat
  | .sum cs => coordsHeight cs + 1
  | _ => 0

/-- The greatest height of the coordinates `cs`. -/
def coordsHeight : List Coord → Nat
  | [] => 0
  | c :: cs => max (coordHeight c) (coordsHeight cs)

end

/-- The greatest height of the coordinates of the blocks `bs`. -/
def blocksHeight : List Block → Nat
  | [] => 0
  | b :: bs => max (coordsHeight b.coords) (blocksHeight bs)

/-- The greatest height of a layout's coordinates. -/
def layoutHeight (L : LayoutRs) : Nat :=
  max (blocksHeight L.push) (max (blocksHeight L.pull) (blocksHeight L.count))

end

end ProverAsm.Contract.Bus.LayoutDrop
