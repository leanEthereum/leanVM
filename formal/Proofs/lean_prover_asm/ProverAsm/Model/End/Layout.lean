module

public import Bridge.ProverAsm.Statement.Runtime.Basic

/-!
# `isa::program::Program` in memory, and the heap blocks it owns

The layout rustc gives `isa::program::Program` (`crates/isa/src/program.rs`) in the prover pin, 216
bytes, read off the pinned assembly: the drop glues of `Program` and of `HashMap<u32, Vec<RHint>>`
(the offsets they free from), `Program::new` (`prog`'s length at `16`) and `vec_with::<Op>`
(`Op`'s 48 bytes). Words `k` (byte `8 k`):

| words | field | type, element bytes |
|---|---|---|
| 0–2 | `compiled.prog` | `Vec<Op>`: capacity, buffer, length; 48 |
| 3–5 | `compiled.fn_ranges` | `Vec<(String, u32, u32)>`; 32, the `String` at `0` |
| 6–8 | `compiled.src_lines` | `Vec<u32>`; 4 |
| 9–14 | `compiled.hints` | `HashMap<u32, Vec<RHint>>`: control bytes, bucket mask, growth left, items, hasher |
| 15 | `compiled.main_frame` | `u32` |
| 16–18 | `stacked_bytecode` | `Vec<u64>`; 8 |
| 19–21 | `bytecode.blocks` | `Vec<Vec<(K, Vec<u16>)>>`; 24, the inner `Vec`'s elements 32, the `Vec<u16>` at `8` |
| 22–26 | `bytecode.len`, `bytecode.fiat_shamir_iv` | no heap |

A `Vec` is `(cap, ptr, len)` and owns a block only if its capacity is not zero (`vecBlock`). The
hash table (hashbrown) keeps `mask + 1` buckets of 32 bytes below its control bytes (bucket `i`
ending at `ctrl - 32 i`: the key, then the `Vec<RHint>` at `8`), one control byte for each, below
`0x80` for a full bucket, and owns the block of its buckets and control bytes,
`33 (mask + 1) + 16` bytes from `ctrl - 32 (mask + 1)`, unless `mask` is `0` (the empty
singleton). An `RHint` is 40 bytes, its variant's tag the `u32` at `0` (the variants in
declaration order); `AllocArm` (4) owns its `sizes: Vec<u32>`, `WitnessStack` and `WitnessHeap`
(6, 7) their `name: String`, at `16`; `Print` (15) its `label: String` at `8`.

`programBlocks` lists the blocks in the order the drop glue frees them.
-/

namespace ProverAsm.Model.End

open NativeRustcX64

@[expose] public section

/-- A heap block the allocator handed out: its address and its byte count. -/
abbrev HeapBlock := BitVec 64 × Nat

/-- The 8-byte word `k` of the value at `a`, little-endian. -/
def fieldOf (d : DataMem) (a : BitVec 64) (k : Nat) : Nat :=
  ProverAsm.Runtime.wordOf d (a + BitVec.ofNat 64 (8 * k)) 8

/-- A `Vec`'s buffer of elements of `size` bytes: a block of `size · cap` bytes at `ptr`, unless
its capacity `cap` is `0` (then it owns no block). -/
def vecBlock (size cap ptr : Nat) : List HeapBlock :=
  if cap = 0 then [] else [(BitVec.ofNat 64 ptr, size * cap)]

/-- The `n` elements of `size` bytes of the array at `ptr`, each's blocks `f`, in order. -/
def arrayBlocks (size ptr n : Nat) (f : BitVec 64 → List HeapBlock) : List HeapBlock :=
  (List.range n).flatMap fun j ↦ f (BitVec.ofNat 64 ptr + BitVec.ofNat 64 (size * j))

/-- The blocks of the `RHint` at `e`. -/
def rhintBlocks (d : DataMem) (e : BitVec 64) : List HeapBlock :=
  match ProverAsm.Runtime.wordOf d e 4 with
  | 4 => vecBlock 4 (fieldOf d e 2) (fieldOf d e 3)
  | 6 | 7 => vecBlock 1 (fieldOf d e 2) (fieldOf d e 3)
  | 15 => vecBlock 1 (fieldOf d e 1) (fieldOf d e 2)
  | _ => []

/-- The blocks of the hash table's bucket at `b`: its `Vec<RHint>`'s elements', then its buffer. -/
def bucketBlocks (d : DataMem) (b : BitVec 64) : List HeapBlock :=
  arrayBlocks 40 (fieldOf d b 2) (fieldOf d b 3) (rhintBlocks d) ++
    vecBlock 40 (fieldOf d b 1) (fieldOf d b 2)

/-- Whether bucket `i` of the table whose control bytes start at `ctrl` is full. -/
def bucketFull (d : DataMem) (ctrl : BitVec 64) (i : Nat) : Bool :=
  ((d.get? (ctrl + BitVec.ofNat 64 i)).getD 0).toNat < 0x80

/-- The full buckets of a table of `mask + 1` buckets, in the drop's order (by index), the first
`items`. -/
def fullBuckets (d : DataMem) (ctrl : BitVec 64) (mask items : Nat) : List Nat :=
  ((List.range (mask + 1)).filter (bucketFull d ctrl)).take items

/-- The blocks of the `HashMap<u32, Vec<RHint>>` at `h`: each full bucket's, then the table's. -/
def hintsBlocks (d : DataMem) (h : BitVec 64) : List HeapBlock :=
  let ctrl := BitVec.ofNat 64 (fieldOf d h 0)
  let mask := fieldOf d h 1
  if mask = 0 then [] else
    (fullBuckets d ctrl mask (fieldOf d h 3)).flatMap
        (fun i ↦ bucketBlocks d (ctrl - BitVec.ofNat 64 (32 * (i + 1)))) ++
      [(ctrl - BitVec.ofNat 64 (32 * (mask + 1)), 33 * (mask + 1) + 16)]

/-- The blocks of `bytecode.blocks` (a `Vec<Vec<(K, Vec<u16>)>>` at `v`): for each inner `Vec`,
its elements' `Vec<u16>`, then its buffer; then the outer buffer. -/
def bytecodeBlocks (d : DataMem) (v : BitVec 64) : List HeapBlock :=
  arrayBlocks 24 (fieldOf d v 1) (fieldOf d v 2) (fun o ↦
      arrayBlocks 32 (fieldOf d o 1) (fieldOf d o 2)
          (fun e ↦ vecBlock 2 (fieldOf d e 1) (fieldOf d e 2)) ++
        vecBlock 32 (fieldOf d o 0) (fieldOf d o 1)) ++
    vecBlock 24 (fieldOf d v 0) (fieldOf d v 1)

/-- **The blocks the `Program` at `a` owns**, in its drop's order: `prog`'s buffer, the hint map's,
`fn_ranges`' names and buffer, `src_lines`' and `stacked_bytecode`'s buffers, `bytecode.blocks`'. -/
def programBlocks (d : DataMem) (a : BitVec 64) : List HeapBlock :=
  vecBlock 48 (fieldOf d a 0) (fieldOf d a 1) ++
    hintsBlocks d (a + BitVec.ofNat 64 72) ++
    arrayBlocks 32 (fieldOf d a 4) (fieldOf d a 5)
      (fun e ↦ vecBlock 1 (fieldOf d e 0) (fieldOf d e 1)) ++
    vecBlock 32 (fieldOf d a 3) (fieldOf d a 4) ++
    vecBlock 4 (fieldOf d a 6) (fieldOf d a 7) ++
    vecBlock 8 (fieldOf d a 16) (fieldOf d a 17) ++
    bytecodeBlocks d (a + BitVec.ofNat 64 152)

/-- **The hint map's table is well formed**: unless it is the empty singleton (`mask` `0`),
`mask + 1` a power of two, the control bytes 16-aligned (the drop scans them 16 at a time with
`vmovdqa`), exactly `items` of its buckets full (the drop's scan of the control bytes stops there),
each full bucket's `Vec<RHint>` no longer than its capacity and each of its `RHint`s' tags a
variant's (below 16: the drop jumps on it through a table of 16). -/
def HintsTableOk (d : DataMem) (h : BitVec 64) : Prop :=
  fieldOf d h 1 ≠ 0 →
    (fieldOf d h 1 + 1).isPowerOfTwo ∧ fieldOf d h 0 % 16 = 0 ∧
    ((List.range (fieldOf d h 1 + 1)).filter
      (bucketFull d (BitVec.ofNat 64 (fieldOf d h 0)))).length = fieldOf d h 3 ∧
    ∀ i ∈ fullBuckets d (BitVec.ofNat 64 (fieldOf d h 0)) (fieldOf d h 1) (fieldOf d h 3),
      let b := BitVec.ofNat 64 (fieldOf d h 0) - BitVec.ofNat 64 (32 * (i + 1))
      fieldOf d b 3 ≤ fieldOf d b 1 ∧
        ∀ j < fieldOf d b 3,
          ProverAsm.Runtime.wordOf d (BitVec.ofNat 64 (fieldOf d b 2) + BitVec.ofNat 64 (40 * j)) 4 < 16

/-- **The `Program` at `a` is well formed** as its drop reads it: its hint map's table
(`HintsTableOk`), and each `Vec` whose elements own blocks no longer than its capacity:
`fn_ranges`, `bytecode.blocks` and each of its `Vec`s. -/
def ProgramOk (d : DataMem) (a : BitVec 64) : Prop :=
  HintsTableOk d (a + BitVec.ofNat 64 72) ∧ fieldOf d a 5 ≤ fieldOf d a 3 ∧
    fieldOf d (a + BitVec.ofNat 64 152) 2 ≤ fieldOf d (a + BitVec.ofNat 64 152) 0 ∧
    ∀ j < fieldOf d (a + BitVec.ofNat 64 152) 2,
      fieldOf d (BitVec.ofNat 64 (fieldOf d (a + BitVec.ofNat 64 152) 1) +
        BitVec.ofNat 64 (24 * j)) 2 ≤
      fieldOf d (BitVec.ofNat 64 (fieldOf d (a + BitVec.ofNat 64 152) 1) +
        BitVec.ofNat 64 (24 * j)) 0

end

end ProverAsm.Model.End
