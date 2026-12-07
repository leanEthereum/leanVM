/-
  Rv64mc.Heap.Budget

  The heap budget of the guest at `2^24` input words under `linked_list_allocator`, as checked arithmetic: the
  parametric bound of one `block_members` call (`blockBound`), `Bytecode::new`'s bound over every valid bytecode of
  `2^k` instructions (`newBound`), decoding and `verify_execution`'s allowances, and the total against the heap.
  `notes/heap-framework.md` derives each term; this module only evaluates them (`decide`).

  **`blockBound m d L`** bounds the top above `block_members`' entry top, during the call and on return, for a block of
  `L` words with `m` nonzero words and `d` distinct ones. It is the vtop sum of every allocation, with the eight
  `counting_sort` passes charged by `sortLoop_hi` and `sortLoop_vtop` (`max (3S + 2072) 32832`, `S = 16m`):

  * the `Filter` collect of the pairs, doubling from capacity 4: `32 cap(m) - 64`;
  * the sort loop: `max (3S + 2072) 32832`;
  * `members`' doubling from capacity 4, 32-byte elements: `64 cap(d) - 128`;
  * the position vectors, `16` bytes for the first and amortized growth (`min 16c (8c + 24)` for `c` positions):
    `min 16m (8m + 24d)`;
  * `order` and the second `sorted`, `8d` bytes each rounded; the second `starts`, `8 (L + 2)`; the result, `32d`.

  A block with no nonzero word allocates only `starts` buffers and frees them: drift `0` (`blockBound 0 _ _ = 0`), peak
  `max 2056 (8 (L + 2))` (`zeroPeak`), which `newBound` adds once.

  **What is and is not linked.** The classes below are read off `is_valid_encoding_of_a_leanisa_program` by hand
  (`heap-framework.md` 3.2); this module links neither `slotDMax` to the Model's validity predicate nor `blockBound` to
  `block_members`' trace on the allocator model (`Heap/Classes.lean` and `Heap/BlockMembers.lean` do). Its theorems
  are arithmetic: the bound's maximum, and that it fits.

  **The classes** (`is_valid_encoding_of_a_leanisa_program`): slots 0 to 2 are zero; slot 3 holds `1 << op` with
  `op ≤ OP_KECCAK = 5`, so at most 6 distinct values; slots 12 to 15 hold at most `1`; slots 4 to 11 are free (only
  `KECCAK` instructions leave them all free, which the bound over-approximates). A block is `16384` consecutive words
  of the stacked bytecode, or the whole of a shorter one.

  ## Main definitions

  * `np2`, `blockBound`, `slotDMax`, `zeroPeak`, `newBound`, `outerBound`, `preimage`, `decodeBound`, `verifyBound`,
    `totalBound`, `roomBound`, `heapSize`

  ## Main results

  * `blockBound_free`, `blockBound_few`: the bound of a free block and of slot 3's and the bit slots' blocks
  * `total_max`: the maximum over `k ≤ 19` is at `k = 19`, `1,427,069,568` bytes
  * `total_le_heap`: the bound's maximum fits, with `49,325,440` bytes to spare
  * `room_le_heap`: so does the room the allocations need (`roomBound`), with `49,061,136` to spare
  * `preimage_le`: the IV preimage, allocated on the fresh heap and freed before the blocks, is below the blocks'
    bound, so it is not `Bytecode::new`'s peak
-/

import Rv64mc.Heap.Llff

namespace Rv64mc.Heap.Budget

open Rv64mc.Heap.Llff (alignSize)

/-- The least power of two at least `x` (for `x ≤ 2^30`). -/
def np2 (x : Nat) : Nat := go 31 1
where
  go : Nat → Nat → Nat
  | 0, c => c
  | f + 1, c => if c < x then go f (2 * c) else c

/-- A `Vec`'s capacity after pushing `x` elements one by one from empty (`RawVec`'s minimum 4, then doubling). -/
def cap (x : Nat) : Nat := max 4 (np2 x)

/-- **`block_members`' bound**: `m` nonzero words, `d` distinct, `L` words in the block. -/
def blockBound (m d L : Nat) : Nat :=
  if m = 0 then 0
  else
    (32 * cap m - 64) + max (3 * (16 * m) + 2072) 32832 + (64 * cap d - 128) + min (16 * m) (8 * m + 24 * d) +
      2 * alignSize (8 * d) + 8 * (L + 2) + 32 * d

/-- The most distinct values slot `s` can hold in `w` of its words (`w` where free). -/
def slotDMax (s w : Nat) : Nat :=
  if s < 3 then 0 else if s = 3 then min 6 w else if s < 12 then w else min 1 w

/-- The words slot `s` (`n` words a slot) has in block `[lo, lo + L)`. -/
def overlap (n s lo L : Nat) : Nat := min (lo + L) ((s + 1) * n) - max lo (s * n)

/-- The bound of the block starting at word `lo`, from the most nonzero and distinct words its slots allow. -/
def blockAt (n lo L : Nat) : Nat :=
  let ss := (List.range 16).filter fun s => s * n < lo + L ∧ lo < (s + 1) * n
  let m := (ss.filter (3 ≤ ·)).foldl (fun a s => a + overlap n s lo L) 0
  let d := ss.foldl (fun a s => a + slotDMax s (overlap n s lo L)) 0
  blockBound m (min m d) L

/-- The block length: `16384` words, or the whole stacked bytecode of `16 * 2^k` words. -/
def blockLen (k : Nat) : Nat := min 16384 (16 * 2 ^ k)

/-- The number of blocks. -/
def nBlocks (k : Nat) : Nat := 16 * 2 ^ k / blockLen k

/-- A block with no nonzero word: its eight `starts` (2056 bytes each) and the second `starts` (`8 (L + 2)`), each
freed before the next. -/
def zeroPeak (L : Nat) : Nat := max 2056 (8 * (L + 2))

/-- **`Bytecode::new`'s bound** for `2^k` instructions: every block's bound, plus one zero block's peak. -/
def newBound (k : Nat) : Nat :=
  (List.range (nBlocks k)).foldl (fun a b => a + blockAt (2 ^ k) (b * blockLen k) (blockLen k)) 0 +
    zeroPeak (blockLen k)

/-- The outer `blocks` vector, `24` bytes a block, live from before the first block to the end. -/
def outerBound (k : Nat) : Nat := alignSize (24 * nBlocks k)

/-- The IV preimage: `TAG` (9 bytes) and the bytecode's bytes, one exact allocation on the fresh heap. -/
def preimage (k : Nat) : Nat := alignSize (9 + 8 * (16 * 2 ^ k))

/-- Decoding: at most 24 bytes an input word after the bytecode and the public input. -/
def decodeBound (k : Nat) : Nat := 24 * (2 ^ 24 - 6 - 16 * 2 ^ k)

/-- `verify_execution`'s allowance (64 MiB). -/
def verifyBound : Nat := 64 * 2 ^ 20

/-- **The total** for a bytecode of `2^k` instructions: the outer vector, the blocks, decoding and verification. -/
def totalBound (k : Nat) : Nat := outerBound k + newBound k + decodeBound k + verifyBound

/-- **The room the allocations need** beyond the bound, needed once (at the last block): the sort loop's progress
(`sortLoop_some`) asks `τ + 4S + 4200` against the bound's `τ + 3S + 2072` after the pairs' growth, so a block's
room is `blockBound + 16m + 2144` with `16m ≤ 16L`; and `Canon.alloc_ok` asks a header (`minSize`) above every
allocation. -/
def roomBound (k : Nat) : Nat := totalBound k + 16 * blockLen k + 2144 + 16

/-- The guest's heap, `0x20000000..0x78000000`. -/
def heapSize : Nat := 0x78000000 - 0x20000000

/-- A free block of `16384` distinct words. -/
theorem blockBound_free : blockBound 16384 16384 16384 = 3540840 := by decide

/-- Slot 3's blocks (at most 6 values) and the bit slots' (one value). -/
theorem blockBound_few : blockBound 16384 6 16384 = 1575704 ∧ blockBound 16384 1 16384 = 1575104 := by decide

/-- **The maximum** over every bytecode size the guest accepts (`2^k` instructions, `16 * 2^k < 2^24`). -/
theorem total_max : totalBound 19 = 1427069568 ∧ ∀ k < 20, totalBound k ≤ totalBound 19 := by decide +kernel

/-- **The bound's maximum fits**, with `49,325,440` bytes to spare. -/
theorem total_le_heap : ∀ k < 20, totalBound k + 49325440 ≤ heapSize := by decide +kernel

/-- **The room fits**, with `49,061,136` bytes to spare. -/
theorem room_le_heap : roomBound 19 = 1427333872 ∧ ∀ k < 20, roomBound k + 49061136 ≤ heapSize := by
  decide +kernel

/-- The transient IV preimage is below the blocks' bound: `Bytecode::new`'s peak is the blocks'. -/
theorem preimage_le : ∀ k < 20, preimage k ≤ outerBound k + newBound k := by
  decide +kernel

/-! ## Axioms -/

/-- info: 'Rv64mc.Heap.Budget.blockBound_free' does not depend on any axioms -/
#guard_msgs in #print axioms blockBound_free

/-- info: 'Rv64mc.Heap.Budget.blockBound_few' does not depend on any axioms -/
#guard_msgs in #print axioms blockBound_few

/-- info: 'Rv64mc.Heap.Budget.total_max' does not depend on any axioms -/
#guard_msgs in #print axioms total_max

/-- info: 'Rv64mc.Heap.Budget.total_le_heap' does not depend on any axioms -/
#guard_msgs in #print axioms total_le_heap

/-- info: 'Rv64mc.Heap.Budget.room_le_heap' does not depend on any axioms -/
#guard_msgs in #print axioms room_le_heap

/-- info: 'Rv64mc.Heap.Budget.preimage_le' does not depend on any axioms -/
#guard_msgs in #print axioms preimage_le

end Rv64mc.Heap.Budget
