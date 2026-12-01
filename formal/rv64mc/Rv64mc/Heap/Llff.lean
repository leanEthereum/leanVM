/-
  Rv64mc.Heap.Llff

  An exact model of `linked_list_allocator` 0.10.6's `HoleList` and `Heap` (`src/hole.rs`, `src/lib.rs`), with one
  exception (below), and of the guest's global allocator over it (`campaign/faithful/guest-prototype/src/heap.rs`,
  feature `llff`). Pure: addresses and sizes are `Nat`, the hole list is a `List Hole` in list order, and where the
  source writes a `Hole` header (`size`, `next`) into the heap the model keeps the header as a list element
  (`HolesAt` relates the two). A failed `assert!` of the source is `none`.

  Each definition names the source function it transcribes. The model leaves out what the guest never reaches:
  `HoleList::new`'s alignment of an unaligned bottom (the guest's heap is `0x20000000..0x78000000`), `extend` and
  `pending_extend` (never called), and the overflow of `align_up_size` and `Layout::from_size_align` (sizes stay far
  below `2^63`).

  **The exception**: `HoleList.deallocate` of a block at `bottom + 8` in front of the first hole. There 0.10.6's
  `try_insert_back` merges the node down to `bottom` but returns the cursor at the unmerged block, and the code merges
  on from a node the model does not have (`Rv64mcFaithful/ProofF/Alloc/DeallocateCex.lean`). No block in use starts
  there (`Canon.addr_ne`), so the model is exact on every state a canonical heap reaches; the corrected contract of
  `deallocate` (`DeallocateDefs.DeallocSpecTC`) excludes that pointer.

  ## Main definitions

  * `Hole`, `HoleList`, `LHeap` (`Heap`); `alignUp`, `minSize`, `alignSize` (`HoleList::align_layout`)
  * `splitHole` (`Cursor::split_current`), `firstFit` and `HoleList.allocate` (`HoleList::allocate_first_fit`)
  * `checkMergeBottom`, `checkMergeTop`, `mergeNext`, `insertWalk`, `HoleList.deallocate` (`deallocate`,
    `Cursor::try_insert_back`, `Cursor::try_insert_after`, `Cursor::try_merge_next_n`)
  * `LHeap.init`, `LHeap.alloc`, `LHeap.dealloc` (`Heap::init`, `Heap::allocate_first_fit`, `Heap::deallocate`); the
    guest's `galloc`, `gdealloc`, `grealloc` (`GlobalAlloc`'s `alloc`, `dealloc` and default `realloc`)
  * `topOf`: the end of the highest block in use, read off the holes
  * `HolesAt`: the hole list's headers in memory (used by `Rv64mc.Heap.Frame.AllocAt`; F2 proves the image's
    `allocate_first_fit` and `deallocate` take it to the model's result)
-/

import Mathlib.Data.List.Basic

namespace Rv64mc.Heap.Llff

/-- A free block: its address and size in bytes (`Hole`'s `size`; its `next` is the list order). -/
structure Hole where
  addr : Nat
  size : Nat
deriving DecidableEq, Repr

/-- One past the hole's last byte. -/
def Hole.stop (h : Hole) : Nat := h.addr + h.size

/-- `HoleList`: the holes in list order (`first.next`, then each `next`), the heap's `bottom` and `top`. -/
structure HoleList where
  holes : List Hole
  bottom : Nat
  top : Nat
deriving Repr

/-- `align_up` and `align_up_size` for a power of two `a`: the least multiple of `a` at least `x`. -/
def alignUp (x a : Nat) : Nat := (x + a - 1) / a * a

/-- `HoleList::min_size`: `2 * size_of::<usize>()`, the size of a `Hole` header. -/
def minSize : Nat := 16

/-- `HoleList::align_layout`'s size: at least `min_size`, rounded up to `align_of::<Hole>() = 8`. -/
def alignSize (size : Nat) : Nat := alignUp (max size minSize) 8

/-- `Cursor::split_current` on hole `h` for an aligned size `size` and alignment `align`: the allocation's address
and the holes that replace `h` (front padding, then back padding), or `none` where the source returns `Err`. -/
def splitHole (h : Hole) (size align : Nat) : Option (Nat × List Hole) :=
  if h.size < size then none
  else
    let front : List Hole :=
      if h.addr % align = 0 then [] else [⟨h.addr, alignUp (h.addr + minSize) align - h.addr⟩]
    let aligned := if h.addr % align = 0 then h.addr else alignUp (h.addr + minSize) align
    if h.stop < aligned + size then none
    else if h.stop - (aligned + size) = 0 then some (aligned, front)
    else if alignUp (aligned + size) 8 + minSize ≤ h.stop then
      some (aligned, front ++ [⟨alignUp (aligned + size) 8, h.stop - (aligned + size)⟩])
    else none

/-- `HoleList::allocate_first_fit`'s loop: the first hole in list order that `splitHole` accepts. -/
def firstFit : List Hole → Nat → Nat → Option (Nat × List Hole)
  | [], _, _ => none
  | h :: hs, size, align =>
    match splitHole h size align with
    | some (p, pieces) => some (p, pieces ++ hs)
    | none => (firstFit hs size align).map fun r => (r.1, h :: r.2)

/-- `HoleList::allocate_first_fit`: the address and the aligned size, or `none` (`Err(())`). -/
def HoleList.allocate (l : HoleList) (size align : Nat) : Option (Nat × Nat × HoleList) :=
  (firstFit l.holes (alignSize size) align).map fun r => (r.1, alignSize size, { l with holes := r.2 })

/-- `check_merge_bottom`: a hole less than a header above `bottom` is extended down to it. -/
def checkMergeBottom (h : Hole) (bottom : Nat) : Hole :=
  if h.addr < bottom + minSize then ⟨bottom, h.size + (h.addr - bottom)⟩ else h

/-- `check_merge_top`: a hole that ends less than a header below `top` is extended up to it. -/
def checkMergeTop (h : Hole) (top : Nat) : Hole :=
  if h.stop < top ∧ top < alignUp h.stop 8 + minSize then ⟨h.addr, h.size + (top - h.stop)⟩ else h

/-- `Cursor::try_merge_next_n(n)` from hole `h` followed by `rest`: up to `n` times, merge the current hole with the
next if they touch, else move to the next; where no next remains, `check_merge_top` and stop. -/
def mergeNext (top : Nat) : Nat → Hole → List Hole → List Hole
  | 0, h, rest => h :: rest
  | _ + 1, h, [] => [checkMergeTop h top]
  | n + 1, h, nx :: rest =>
    if h.stop = nx.addr then mergeNext top n ⟨h.addr, h.size + nx.size⟩ rest
    else h :: mergeNext top n nx rest

/-- `deallocate`'s walk from hole `c` followed by `rest` (`Cursor::try_insert_after`, then `cursor.next()`): the
place where `node` goes, the two `assert!`s, and `try_merge_next_n(2)` from the hole before it. -/
def insertWalk (top : Nat) (node : Hole) : Hole → List Hole → Option (List Hole)
  | c, [] => if c.stop ≤ node.addr then some (mergeNext top 2 c [node]) else none
  | c, nx :: rest =>
    if node.addr < nx.addr then
      if node.stop ≤ nx.addr ∧ c.stop ≤ node.addr then some (mergeNext top 2 c (node :: nx :: rest)) else none
    else (insertWalk top node nx rest).map (c :: ·)

/-- `deallocate` (`HoleList::deallocate` after `align_layout`): the block `(addr, size)` becomes a hole, inserted in
address order and merged with its neighbours; `none` where an `assert!` fails. Not exact for a block at
`bottom + 8` in front of the first hole: there 0.10.6's `try_insert_back` merges the node down to `bottom` but returns
the unmerged cursor, and merges on from it. No block in use starts there (`Canon.addr_ne`). -/
def HoleList.deallocate (l : HoleList) (addr size : Nat) : Option HoleList :=
  let node : Hole := ⟨addr, size⟩
  match l.holes with
  | [] => some { l with holes := [checkMergeTop (checkMergeBottom node l.bottom) l.top] }
  | f :: rest =>
    if node.addr < f.addr then
      if node.stop ≤ f.addr then
        some { l with holes := mergeNext l.top 1 (checkMergeBottom node l.bottom) (f :: rest) }
      else none
    else (insertWalk l.top node f rest).map fun hs => { l with holes := hs }

/-- `Heap`: the hole list and `used`, the bytes handed out. -/
structure LHeap where
  list : HoleList
  used : Nat
deriving Repr

/-- `Heap::init` (`HoleList::new`) for an 8-aligned bottom: one hole, the whole heap rounded down to 8. -/
def LHeap.init (bottom size : Nat) : LHeap :=
  ⟨⟨[⟨bottom, size / 8 * 8⟩], bottom, bottom + size / 8 * 8⟩, 0⟩

/-- `Heap::allocate_first_fit`. -/
def LHeap.alloc (h : LHeap) (size align : Nat) : Option (Nat × LHeap) :=
  (h.list.allocate size align).map fun r => (r.1, ⟨r.2.2, h.used + r.2.1⟩)

/-- `Heap::deallocate`. -/
def LHeap.dealloc (h : LHeap) (addr size : Nat) : Option LHeap :=
  (h.list.deallocate addr (alignSize size)).map fun l => ⟨l, h.used - alignSize size⟩

/-- The guest's `alloc`: `none` is the halt with `ABORT` on `Err(())`. -/
def galloc (h : LHeap) (size align : Nat) : Option (Nat × LHeap) := h.alloc size align

/-- The guest's `dealloc`: `none` is a panic in `deallocate`, a halt with `ABORT`. -/
def gdealloc (h : LHeap) (addr size : Nat) : Option LHeap := h.dealloc addr size

/-- The guest's `realloc`, `GlobalAlloc`'s default: allocate the new layout, copy, free the old block. -/
def grealloc (h : LHeap) (addr oldSize align newSize : Nat) : Option (Nat × LHeap) := do
  let (p, h₁) ← galloc h newSize align
  let h₂ ← gdealloc h₁ addr oldSize
  pure (p, h₂)

/-- The end of the highest block in use: the last hole's address where it reaches the heap's end, else the end. -/
def topOf (hs : List Hole) (stop : Nat) : Nat :=
  match hs.getLast? with
  | some h => if h.stop = stop then h.addr else stop
  | none => stop

/-- The headers in memory, `Hole`'s field offsets `sizeOff` and `nextOff` being the image's (Rust may reorder the
two words): the `next` word at `firstNext` (the static `first` node's) holds the first hole's address, each hole's
`size` word its size and its `next` word the next hole's address, `0` (`None`) after the last. -/
def HolesAt (mem : Nat → Nat) (sizeOff nextOff firstNext : Nat) : List Hole → Prop
  | [] => mem firstNext = 0
  | h :: hs =>
    mem firstNext = h.addr ∧ mem (h.addr + sizeOff) = h.size ∧ HolesAt mem sizeOff nextOff (h.addr + nextOff) hs

end Rv64mc.Heap.Llff
