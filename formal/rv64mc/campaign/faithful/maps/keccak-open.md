# Map: `verifier::keccak::open` on the faithful image (wave K1, for K2)

The template is `Rv64mc/GenF/Tmpl/Verifier/Keccak/Open.lean` (1,900 instructions, `GenF.Idx.Verifier.Keccak.Open`, `out/genF.elf` sha256 `8174ecc2...`), the Rust `guest/verifier/src/keccak.rs` (`fn open`), the Model `Model.openRust` and `Model.openRow` (`Rv64mc/Model/KeccakGkr.lean`). Label `N` is the template's `Llabel N` and the executor's pc `2N`. An annotated listing (labels, calls, branch targets, back-edges) is `scratchpad/run-wk1/maps/open.t`, written by `scratchpad/run-wk1/maps/ann.py` and `tidy.py` from the template; the live-register counts used to place the straight-line cuts are from `scratchpad/run-wk1/maps/live.py`. Everything below was read off that listing; no cut predicate was run through `capture.py --cut` (its `CUTS` table is the lead's).

## 0. What differs from the plan and from the legacy proof

- **`instance_weights` is not inlined here.** `waves.md` 3.5 says `keccak::open` inlines `instance_weights` ("field kernel"). On the faithful image it is inlined into `verify_layer` (`maps/verify-layer.md`, labels 575 to 1184). What `open` inlines instead is **two `E` products with the carry-less multiplications themselves inlined** (no call to `clmul`: the integer-multiply-with-masks form of `field::clmul`, 96 `mul`/`mulhu` per product): `scale = segments[segment] * slots[...]` (labels 398 to 1187, once per lane) and `scale * w` (labels 1188 to 1801, once per position). They are about 1,400 of the 1,900 instructions, with no branch and no call: F1's `Shared/Lemmas/FieldBlocks.lean` (`reduce64`, `eMul_eq_halves`, the tactic `field_norm`, on `formal/rv64mc-faithful-wf1`) is the tool for their value goals.
- **`depth ≤ 24` is needed in the contract.** The prologue computes `slot_bits` by comparisons of `depth` (labels 21 to 43) that give `5` for every `depth > 12`, including `depth > 24`, where `Model.KeccakShape.slotBits` is `log2_ceil(0) = 0`. rustc used that `open`'s only caller, `verify_keccak`, reaches it only with `segments() ≥ 1` (it indexes `eq_kernel(&segment)[segments() - 1]` first). So the contract's `Pre` must say `depth ≤ 24` (the legacy `Spec/Keccak/Open.lean` has it too); `verify_keccak` discharges it from that earlier index.
- **Frame**: `0x770` bytes (legacy 1,296). The legacy proof (`Rv64mc/Proof/Keccak/OpenW/`, parts `Head`, `Head2`, `Loop`, `Inner`, `Outer`, `Fin`) is for another template: its invariants' Model shapes carry over, its parts do not.
- **Heap shape `alloc`** (confirmed): it returns the slot's `Vec<E>` that `sumcheck` allocated (the census: drift 96 at all 24 calls), and frees the three vectors it allocates or receives (`equalities`, `segments`, `slots`).

## 1. Arguments, result, frame

- `a0` the result (`Result<(Vec<E>, [E; 64], E), VerifierError>`, 1,064 bytes, `ResultLayerOut`): `Ok` is the slot's `Vec` (cap, ptr, len) at 0, the row at `0x18` (64 `E`), the value at `0x418`; `Err` is the niche `-1` in word 0, the error in words 1 and 2 (copied from `sumcheck`'s `Err`).
- `a1` the transcript, `a2` `log_steps`, `a3` `depth` (the shape by value), `a4` the claim (`keccak::Claim`: `mu` at 0, `point` at `0x18`, `weights` at `0x30`, `value` at `0x48`), `a5` `first`, `a6` `count`, `a7`, `t3` the value's limbs.
- Callee-saved: `s0..s11`, `ra` at `sp + 0x708 .. 0x768`.

| slot | written at | holds |
| --- | --- | --- |
| `0x30` | 22 | `a0`, the result |
| `0x38`, `0x40` | 61, 49 | `ALLOCATOR` (its `used` word), its `HoleList` (`ALLOCATOR + 8`) |
| `0x78`, `0x80` | 17, 16 | `first`, `count` |
| `0x6f0 .. 0x700` | aff at 52, then `eq_kernel` at 117 | the inlined allocation's slot (ptr, align word, size), then `slots`' header (cap, ptr, len) |
| `0x2f0 .. 0x320` | `sumcheck` at 77 | its result: (cap, ptr, len, value) of the slot; then the row (`0x2f0 .. 0x6f0`, 64 `E`, `memset` at 122) |
| `0x18`, `0x20`, `0x28`; `0x10`, `0x8` | 101 to 103, 112, 114 | the slot's `Vec` (cap, ptr, len); the value after the sumcheck |
| `0x2d8 .. 0x2e8` | `eq_kernel` at 110 | `segments`' header; `0x58` its ptr, `0x68` its len (147, 149) |
| `0x98`, `0xa0` | 151, 153 | `slots`' ptr and len |
| `0x70`, `0x48`, `0x50`, `0x60` | 130, 165, 160, 161 | `weights`' ptr; the first chunk's end; the weights left after it; its length `min(len, 64)` |
| `0x298 .. 0x2d0` | 183 to 190 | the inlined `clmul`'s mask constants (`0x1111..`, `0x2222..`, `0x4444..`, `0x8888..` and the bit-reverse masks) |
| `0x88`, `0x90` | 240, 384 | the segment index; `25 (first + segment)` |
| `0xa8 .. 0x160` | 211 to 385 | the segment weight's precomputed pieces (masked limbs and their bit reversals), per segment |
| `0x168 .. 0x178`, `0x280` | 398 to 401 | the lane loop's cursor: the next chunk's ptr, the lane index, the weights left; this chunk's length |
| `0x188 .. 0x290` | 398 to 1187 | the scale's precomputed pieces (30 words), the chunk's end (`0x188`), the inner cursors (`0x288` the row, `0x290` the weight) |

## 2. Regions

| # | labels | instr. | Rust | loops (head, back-edge) | calls (site) | exits |
| --- | --- | --- | --- | --- | --- | --- |
| O0 | 0 to 13 | 14 | prologue | | | |
| O1 | 14 to 43 | 30 | arguments to `s` registers; `slot_bits` from `depth` (`s10`), `24 slot_bits` (`s9`) | | | |
| O2 | 44 to 68 | 25 | `vec![None; slot_bits]`: inlined `allocate_first_fit` (`24 slot_bits`, align 8), `used +=`, the tags zeroed | fill 65, back-edge 67 | aff 52 | 55 to 1898 (`halt`, the allocation failed) |
| O3 | 69 to 100 | 32 | `sumcheck(transcript, value, 3, &equalities)`; `Err` to O12; `equalities` freed; `claim.point[pack_bits..]` checked | | `sumcheck` 77, `deallocate` 91 | 83 to 1851 (`Err`); 100 to 1880 (`slice_index_fail`: `point.len < log_steps - 4`, wrapping) |
| O4 | 101 to 122 | 22 | `segments = eq_kernel(&point[pack_bits..])`, `slots = eq_kernel(&slot)`, `row = [ZERO; 64]` | | `eq_kernel` 110, 117; `memset` 122 | |
| O5 | 123 to 192 | 70 | the loops' set-up: `count = 0` or `weights` empty to O11; the masks; `chunks(64)`'s first chunk | | | 125, 128 to 1811 |
| O6 | 193 to 385 | 193 | **segment loop** head (193): `segment == count` to O11; `segments[segment]` (bounds 1885); `25 (first + segment) < slots.len` (1891); the segment weight's pieces | segment head 193, back-edge 1804 | | 200 to 1811; 203 to 1885; 210 to 1891 |
| O7 | 386 to 397 | 12 | **lane loop** head for lanes after the first: the slot index, bounds (1892) | lane head 386, back-edges 1808, 1810 | | 397 to 1892 |
| O8 | 398 to 1187 | 790 | `scale = segments[segment] * slots[25 (first + segment) + lane]` (inlined `E` product), its pieces for the inner loop | | | |
| O9 | 1188 to 1801 | 614 | **inner loop** body: `row[z] += scale * weights[z]` (inlined `E` product) | inner head 1188, back-edge 1801 | | |
| O10 | 1802 to 1810 | 9 | next chunk: none left to the next segment (1804), else its length `min(left, 64)` | | | |
| O11 | 1811 to 1850 | 40 | `Ok`: the row copied into the result, the slot's `Vec` and value written; `slots`, `segments` freed | | `memcpy` 1816; `deallocate` 1835, 1846 | to O13 |
| O12 | 1851 to 1864 | 14 | `Err`: `sumcheck`'s error into the result; `equalities` freed | | `deallocate` 1860 | to O13 |
| O13 | 1865 to 1879 | 15 | epilogue | | | `ret` |
| O14 | 1880 to 1899 | 20 | `slice_index_fail`, `panic_bounds_check` (two), `halt` | | 1884, 1890, 1897, 1899 | stop |

Sum: 1,900. Back-edges: 67, 1801, 1804, 1808, 1810 (five). Allocator sites: aff 52; `deallocate` 91, 1835, 1846, 1860 (five).

## 3. Call sites

| label (site) | callee | contract | arguments | notes |
| --- | --- | --- | --- | --- |
| 52 (`s0`) | `allocate_first_fit` (inlined `__rust_alloc`) | `AffSpecT` (proved) through `alloc_site` / `alloc_site_err` (`ProofF/Heap/Step.lean`) | `a0 = sp + 0x6f0` (slot), `a1 = ALLOCATOR + 8`, `a2 = 8`, `a3 = 24 slot_bits` | `used +=` at 56 to 62; `halt` at 1898 where the slot's align word (`0x6f8`) is 0 |
| 77 (`s1`) | `sumcheck` | `SumcheckC` (frozen, T4) | `a0 = sp + 0x2f0`, `a1` transcript, `a2`, `a3` value, `a4 = 3`, `a5` the `Option<E>` buffer, `a6 = slot_bits` | `Err` is cap `= -1` at `0x2f0` |
| 91 (`s2`) | `deallocate` | `DeallocSpecTC` (proved) through `dealloc_site` | `a0 = ALLOCATOR + 8`, `a1` the buffer, `a2 = 8`, `a3 = 24 slot_bits` | `used -=` at 92 to 98 |
| 110 (`s3`) | `eq_kernel` | `EqKernelC` (frozen, F4) | `a0 = sp + 0x2d8`, `a1 = point.ptr + 16 pack_bits`, `a2 = point.len - pack_bits` | |
| 117 (`s4`) | `eq_kernel` | `EqKernelC` | `a0 = sp + 0x6f0`, `a1` the slot's ptr, `a2` its len | |
| 122 (`s5`) | `memset` | `MemsetGH` (frozen, T1) | `a0 = sp + 0x2f0`, `a1 = 0`, `a2 = 0x400` | the callee's caller stack: `DstOk` second case |
| 1816 (`s6`) | `memcpy` | `MemcpyGH` (frozen) | `a0 = result + 0x18`, `a1 = sp + 0x2f0`, `a2 = 0x400` | the result is in the caller's frame |
| 1835, 1846, 1860 (`s7`, `s8`, `s9`) | `deallocate` | `DeallocSpecTC` | `slots` (`16 cap`), `segments` (`16 cap`), `equalities` (`24 slot_bits`) | each skipped where the cap is 0 (1829, 1840) |
| 1884 (`s10`) | `slice_index_fail` | `AbortsH` (T1, proved) | | `point.len < pack_bits` |
| 1890, 1897 (`s11`, `s12`) | `panic_bounds_check` | `AbortsH` | | `segment ≥ segments.len`; slot index `≥ slots.len` |
| 1899 (`s13`) | `halt` | `HaltH` | | the allocation at 52 failed |

No K1 contract is called from `open`: `segments()` is inlined (O1, as `slot_bits`), and so are the products.

## 4. Loops and their invariants' Model shape

Write `S = eqKernelRust (claim.point.drop packBits)` (`segments`), `T = eqKernelRust slot` (`slots`), `W = claim.weights`, `ch = chunksRust 64 W`, and `inner sc c row := (List.range (min 64 c.length)).foldl (fun row z ↦ row.set z (row.getD z 0 + sc * c.getD z 0)) row` (the body of `openRow`).

- **Fill** (65 to 67): `k` tags written, `a0` at `ptr + 24 k`; the buffer holds `List.replicate k none` as `Option<E>` tags (`OptEAtH`'s `none`), the rest untouched. After the loop: `List.replicate slot_bits none`, `SumcheckC`'s equalities argument.
- **Segment loop** (head 193, the segment index in `0x88`): after `seg` segments, the row at `sp + 0x2f0` is `openRow S T W first seg` (`openRow` is the `foldl` over `List.range count`, so its prefix of `seg` steps is `openRow … first seg`); `seg ≤ count`; every frame slot of section 1 above `0x88` unchanged; the heap: `slot`, `segments`, `slots` live, `equalities` freed.
- **Lane loop** (head 398, first entered from 385, then from 386): after `lane` chunks of segment `seg`, the row is `(ch.zipIdx.take lane).foldl (fun row cl ↦ inner (S.getD seg 0 * T.getD (25 (first + seg) + cl.2) 0) cl.1 row) (openRow S T W first seg)`; `0x168` the next chunk's ptr (`W.ptr + 16 · 64 lane`), `0x170` the slot index of the next lane, `0x178` the weights left.
- **Inner loop** (head 1188): after `z` positions, the row is `(List.range z).foldl (…) row₀` for this lane's `scale` and chunk; `0x288` / `x13` the row cursor `sp + 0x2f8 + 16 z`, `0x290` the weight cursor; the scale's 30 precomputed words at `0x190 .. 0x268` are the scale's (a fact the O8 parts establish, as `pieces (S.getD seg 0 * T.getD idx 0)`), and `0x298 .. 0x2d0` the masks.

## 5. Cut points and parts

Cuts inside straight-line code are placed where few registers are live (`live.py`'s minimum in the window); a cut predicate there names those registers' values (as functions of the Model's operands) and the frame slots the rest of the block reads.

| part | labels | instr. | calls | entry, exit | notes |
| --- | --- | --- | --- | --- | --- |
| O-A | 0 to 64 | 65 | aff (and `halt`) | entry; the fill loop's entry (65) | `slot_bits` by `depth`'s comparisons (the legacy `sb_lt`, `sb_le2` in form; `depth ≤ 24` from `Pre`) |
| O-fill | 65 to 68 | 4 | | the fill loop by induction | small |
| O-B | 69 to 122 | 54 | `sumcheck`, `deallocate`, `eq_kernel` × 2, `memset` (5) | to 123, or `Err` to 1851, or `slice_index_fail` | the exact stop: `slice_index_fail` only where `packBits > point.length` (excluded by `Pre`) |
| O-C | 123 to 192, then 193 to 210 | 88 | | to the segment head 193, its checks, to 211; or to O11 | both bounds panics excluded by `Pre` (section 6) |
| O-D1 | 211 to 300 | 90 | | 211 to 301 | the segment weight's pieces; 10 to 15 live registers |
| O-D2 | 301 to 385 | 85 | | to the lane head 398 | |
| O-E0 | 386 to 397 | 12 | | lane head, bounds | |
| O-E1 .. O-E6 | 398 to 539, 540 to 682, 683 to 807, 808 to 931, 932 to 1060, 1061 to 1187 | 142, 143, 125, 124, 129, 127 | | cuts at 540 (10 live), 683 (7), 808 (17), 932 (13), 1061 (16) | the scale's product and its pieces |
| O-F1 .. O-F5 | 1188 to 1319, 1320 to 1457, 1458 to 1580, 1581 to 1702, 1703 to 1801 | 132, 138, 123, 122, 99 | | cuts at 1320 (10 live), 1458 (10), 1581 (16), 1703 (9) | one position of the inner loop; F5 ends at the back-edge |
| O-G | 1802 to 1879 (with O12, 1851 to 1864) | 92 | `memcpy`, `deallocate` × 3 | the latches (1804, 1808, 1810), `Ok` and `Err` to the return | |
| O-H | 1880 to 1899 | 20 | stubs | stops | `AbortsH`, `HaltH` |

**19 parts** (plus the fill loop), largest O-E2 (143 instructions, no call). The plan's 16 is short by the straight-line products: each is cut where its live registers are fewest, and none has a call, so the parts are cheap per instruction (P1: the cost is in calls and continuations).

## 6. The contract (proposed for K2) and what `Pre` must exclude

`ContractXTH` (an `alloc`: it returns the slot's buffer, allocated by `sumcheck`), with:

- the transcript (`TranscriptAtH`) and the claim (`KeccakClaimAtH`, `Shared/Repr/Keccak.lean`) at `a1`, `a4`; the result slot (1,064 bytes) in the caller's stack;
- `depth ≤ 24` (section 0), `4 ≤ log_steps ≤ point.length + 4` (no `slice_index_fail`), `first + count ≤ segments` and `point.length - packBits = log2_ceil segments` (so that `segment < 2^{…} = segments.len` and `25 (first + segment) + lane < 2^{slot_bits}`: no bounds panic), `weights.length ≤ 1600` (at most 25 lanes); `KeccakSized logSteps claim` and `first + count ≤ 2` give all of these at `depth = 12`;
- the post two-sided on `(Model.openRust ⟨log_steps, depth⟩ claim first count value).run t` (`Ok` with the slot's `EVecAtH`, the row, the value and `TranscriptAtH` of `t'`; `Err` exactly where `none`), the slot's block in `bufs`, fresh;
- the exact stop: `a0 = 2 ∧ ¬ Room` (only the allocation at 52, `alloc_site_err`, and `sumcheck`'s own stop).

Peak `P`: `alignSize (24 slot_bits)` + `SumcheckC`'s peak + the two `eq_kernel` results (`alignSize (16 · 2^{point.len - packBits})`, `alignSize (16 · 2^{slot_bits})`); drift `D`: the slot's buffer (`alignSize (16 slot_bits)`).
