# The heap framework (batch F1)

Branch `formal/rv64mc-heap-h0`. This document is design: statements and the written argument the proofs will follow. What is machine-checked is named by its Lean declaration; everything else is argued here and becomes a proof obligation of the pilot (`campaign/briefs/taskP0.md`) or of the phase after it. `H = 0x78000000 - 0x20000000 = 1,476,395,008` bytes. Inputs are fewer than `2^24` words, and the claim is no heap exhaustion on **decodable** inputs (section 4.4).

## 1. What is proved (all under `Rv64mc/Heap/`, axioms at most `propext`, `Classical.choice`, `Quot.sound`)

| module | content |
| --- | --- |
| `Llff.lean` | linked_list_allocator 0.10.6 transcribed: `splitHole` (`split_current`), `firstFit`, `HoleList.allocate`, `deallocate` with `insertWalk`, `mergeNext`, `checkMergeTop/Bottom`, `LHeap` (`Heap` with `used`), the guest's `galloc`, `gdealloc`, `grealloc`, and `HolesAt` (the headers in memory) |
| `Canon.lean` | the canonical form `Canon l live` (holes are exactly the heap minus the blocks in use, sorted with strict gaps, 8-aligned, at least 16 bytes): `canon_init` (and `canon_init_guest` at the guest's heap), `allocate_canon` (any power-of-two alignment), `deallocate_canon` (a block in use is freed without panic), `deallocate_free`, `firstFit_spec` |
| `Bound.lean` | the top `HoleList.hi` is the least bound of the blocks in use (`Canon.hi_le`, `Canon.stop_le_hi`); the vtop rules `Canon.alloc_hi` (an allocation of `s` raises it by at most `s`) and `Canon.dealloc_hi` (a free never raises it); `Canon.alloc_le_suits`, `Canon.region_in_hole`, `Canon.freed_suits`; `Canon.alloc_ok` (no failure while `hi + s + 16 ≤ end`); `copyLoop_hi` |
| `SortLoop.lean` | `Canon.alloc_free`, `Canon.alloc_le_region`; `sortLoop_hi` (`τ + 3S + 2072`, any number of passes, `S ≥ 2056`, any input copy); `sortLoop_vtop` (`τ + k (2056 + S)`, any `S`) |
| `Budget.lean` | the parametric block bound and the checked maximum over every valid bytecode (section 3) |
| `Frame.lean` | the contract shape (section 5) |

## 2. The loops (review M1)

- **The copy loop.** `copyLoop_hi` covers "allocate a copy of `S`, free the old one", repeated `k` times, with an input block whose size suits `S` (`suits x.size S`: equal, or at least `S + 16`). It is the shape of the first pass's input, the `Filter` collect's `16 * cap` buffer: `cap` is a power of two at least `m`, so `16 * cap` is `S` or at least `S + 16`. The top stays at most `τ + S`.
- **The sort loop.** `group_by_word`'s eight passes are `sortLoop S 2056 align 8 l x`. Each pass allocates `starts` (2056 bytes), then the copy (`S = 16m`), frees `starts`, then frees the old copy, in the order `crates/verifier/src/bytecode.rs` makes them.
  - For `S ≥ 2056` (at least 129 pairs) and any input block: `sortLoop_hi` gives a top of at most `τ + 3S + 2072` after every allocation, and the final copy ends there.
  - For every `S`: `sortLoop_vtop` gives `τ + k (2056 + S)`, at most `8 * 4104 = 32,832` for the eight passes when `S < 2056`.
  - The bound the budget charges is `max (3S + 2072) 32832` for `m ≥ 1`.
- **Open: the `2S` form.** `τ + 2056 + 2S` is the measured worst case: hill climbing by H0 and by the review, and an exhaustive scaled search with 3.9M states. It would save 262,144 bytes on each of 416 blocks (109 MB). It is not proved: the proof needs to know which hole `starts` spoils, and holes of `S + 8` bytes defeat a simple invariant. The `3S` form fits (section 3), so `2S` is not on the critical path.

## 3. `Bytecode::new`'s bound over every valid bytecode (review M2)

### 3.1 One block, parametric

`block_members(block)` of a block of `L` words, `m` of them nonzero, `d` distinct, allocates in this order:

1. `group_by_word`'s `Filter` collect of `(u64, u16)` pairs: capacities 4, 8, ..., `cap(m) = max 4 (np2 m)`, 16 bytes each, each growth a new buffer (the default `realloc`).
2. The eight sort passes.
3. The grouping loop: per new value, `vec![position]` (2 bytes, 16 rounded), then possibly `members`' growth (32-byte elements, capacities 4, ..., `cap(d)`).
4. Per repeated position, the position vector's growth: capacities 1, 4, 8, 16, ...; with `c` positions it allocates `f(c)` bytes in all: 16, 32, 48 for `c = 1, 2, 3..4`, and `2^(k+2) + 16` for `c` in `(2^(k-1), 2^k]`. Since `f(c) ≤ min(16c, 8c + 24)`, the total over the values is at most `min(16m, 8m + 24d)`.
5. Then `pairs` is dropped.
6. `block_members`: `order` (`8d`), the second `counting_sort`'s `starts` (`8 (L + 2)`), its `sorted` (`8d`), the drop of that `starts`, and the result (`32d`).
7. Then the drops of `sorted` (into the result's iterator), `order` and `members`.

Charged by the vtop rules (`Canon.alloc_hi`, `Canon.dealloc_hi`), with the sort loop charged by section 2:

```
blockBound m d L = 0                                                       if m = 0
                 = (32 cap(m) - 64) + max (48m + 2072) 32832 + (64 cap(d) - 128)
                   + min (16m) (8m + 24d) + 2 alignSize (8d) + 8 (L + 2) + 32d   otherwise
```

This bounds the top above the call's entry top during the call, and the end of every block the call leaves live. A block with no nonzero word allocates and frees only `starts` buffers: drift `0` (`Canon.hi_le`), peak `8 (L + 2)`.

- **Checked against the native traces** (`runH0/sim`, mode `param`, `m` and `d` read off each block's trace): every block of all 34 inputs, the 11 adversarial R0 inputs, the 9 production fixtures, 13 generated profiles and `junk:complete-k8-19`, has peak and drift within `blockBound`. The closest any block comes is 16,848 bytes.
- **The free block:** `blockBound 16384 16384 16384 = 3,540,840` (`blockBound_free`). The sum the review recomputed, 3,278,872, was H0's closed form at `2S`. H0's 3,278,862 was an addition error. Both are superseded.

### 3.2 The classes

`is_valid_encoding_of_a_leanisa_program` constrains every instruction `pc`:

- slots 0 to 2 are zero;
- slot 3 is `1 << op` for some `op ≤ OP_KECCAK = 5`, so it is nonzero and holds at most 6 distinct values in any block;
- for `KECCAK`, slots 12 and 13 are at most 1 and `(slot 14, slot 15)` is in `{(0,0), (1,0), (1,1)}`; for every other op, slots 9 (or 7) and up are zero. So slots 12 to 15 hold at most one nonzero value;
- slots 4 to 11 are unconstrained for `KECCAK`, and constrained or zero otherwise; the bound treats them as free.

A block is 16,384 consecutive words of the stacked bytecode (`16 * 2^k` words, slot `s` at `[s * 2^k, (s+1) * 2^k)`), or the whole of a shorter one.

- For each block, `blockAt` sums the words of its slots that may be nonzero (slot 3 and up) into `m`, and the slots' distinct-value caps (0, 6, free, 1) into `d`. It charges `blockBound m (min m d) L`.
- `blockBound` is monotone in `m` and in `d` (every term is, `cap` and `np2` included; the loop term is monotone because of the `max ... 32832`). So the most nonzero and distinct words the classes allow give the class's maximum.
- `newBound k` adds one zero block's `starts` peak, and `Bytecode::new` adds the `blocks` vector (`outerBound`, 12,288 bytes at `k = 19`, live throughout).
- The IV preimage (`preimage`, `9 + 8 * 16 * 2^k` bytes, 67,108,880 at `k = 19`) is allocated on the fresh heap and freed before the blocks: it is a transient peak only (`preimage_le`).

### 3.3 The maximum

`totalBound k = outerBound k + newBound k + decodeBound k + verifyBound`:

- `decodeBound k = 24 * (2^24 - 6 - 16 * 2^k)` (24 bytes an input word, the review's case check);
- `verifyBound = 64 MiB` (section 4).

Evaluated by `decide +kernel`:

| `k` (bytecode `16 * 2^k` words) | `newBound` | `decodeBound` | `totalBound` |
| --- | --- | --- | --- |
| 16 | 144,942,448 | 377,487,216 | 589,540,064 |
| 17 | 289,753,808 | 352,321,392 | 709,187,136 |
| 18 | 579,376,528 | 301,989,744 | 948,481,280 |
| **19** | **1,158,621,968** | **201,326,448** | **1,427,069,568** |

- `total_max`: the maximum over `k ≤ 19` is at `k = 19`: **1,427,069,568 bytes, 96.66% of `H`**.
- `total_le_heap`: every valid input fits with **49,325,440 bytes** (47 MiB) to spare.

The two levers, if more room is ever needed: proving the `2S` loop form gives back 109 MB, and the verify allowance can come down from 64 MiB towards the audited 3 MB (section 4).
