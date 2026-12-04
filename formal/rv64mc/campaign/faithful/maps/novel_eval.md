# Map: `verifier::whir::novel_eval` on the faithful image (wave W2, track W)

The template is `Rv64mc/GenF/Tmpl/Verifier/Whir/NovelEval.lean` (520 instructions, entry `0x8001dae0` in `out/genF.elf`, `GenF.Needs` 672, frame `0x1c0`). `novel_basis` (its `vec![K(1)]`, the `doubled` vector, `extend`, the `assert!`, `truncate`), `E::sum` and the `K` products inside the basis loop (`clmul_low` as integer `mul` on masked nibble planes, `reverse_bits` by `bswap` then 4, 2, 1-bit swaps, `reduce`) are inlined; the dot product's `base_mul` calls `clmul` (two per term) and reduces inline. Label `N` is the instruction at `0x8001dae0 + 4N` and the executor's state `⟨i, 2N, ret, top⟩`. Read off the listing (`scratchpad/w2parts/nv/nv.lst`, its annotated copy `nvs.lst`), the Rust (`crates/verifier/src/whir.rs` 144 to 165, `field.rs`), and the Model (`Model.novelEvalRust`, `novelBasisRust`, `novelBasisLoop`, `mulKE`, `sumRust`).

Contract: `NovelEvalC` (`ProofF/Whir/Callees.lean`, frozen): `ScopedXTH`, the coefficients at `(a0, a1)` (`count = a1`), `what` at `(a2, a3)`; returns the Model's value in `(a0, a1)`; stops exactly with `a0 = 2` where `Room τ (novelP count what)` fails or the Model is `none` (the `assert!`); peak `novelP count what = allocP 8 + novelGrowP count what 1 1`; no `Out`.

Throughout: `sp` is the function's stack pointer (entry `sp - 0x1c0`), `ALLOC` the allocator static (`0xa0002008`), `cs` the coefficients (`count = |cs|`), `wk` the `what` words as `K`, `k` the pass (the basis has `2^k` words, `basK wk k`), `t` the product index inside a pass, `i` the term index of the dot product.

## 1. Arguments, result, layouts

- Entry: `a0`, `a1` = the coefficients' pointer and length (`E`, 16 bytes each), `a2`, `a3` = `what`'s pointer and length (`K`, 8 bytes each).
- Result: `E` in `a0`, `a1` (labels 494, 495, from the sum's `x21`, `x20`).
- The basis vector's header in the frame: capacity at `0x128`, pointer at `0x130`, length at `0x138` (the header `do_reserve_and_handle` receives at `a0 = sp + 0x128`).
- The `doubled` vector: pointer at `0x38`, byte size `8 len` at `0x40`, never a header in memory (its capacity is its length, from the inline allocation).

## 2. The frame (`0x1c0` bytes)

| slot | written at | holds |
| --- | --- | --- |
| `0x158` to `0x1b8` | 1 to 13 | `s11` .. `s0`, `ra` (restored 496 to 508) |
| `0x8`, `0x18` | 29, 43 to 86 | `a0` (the coefficients' pointer), `count` |
| `0x140`, `0x148`, `0x150` | `allocate_first_fit` (26, 102) | its result (pointer, alignment or 0 on failure, size), read at 27 to 32 and 103 to 107, dead after |
| `0x20`, `0x28` | 40, 41 | `ALLOC + 8` (the hole list), `ALLOC` |
| `0x128`, `0x130`, `0x138` | 37 to 39 | the basis' header: capacity 1, the `vec![K(1)]` block (its word set to 1 at 36), length 1 |
| `0x30` | 43 | `what`'s end |
| `0x10`, `0x88`, `0x90`, `0x98`, `0xa0`, `0xa8`, `0xe8`, `0xf0`, `0x118`, `0x120` | 43 to 86 | the masks: `0x55555555`, `0x5555…`, `0xff00`, `0x3333…`, `0x0f0f…`, `0x1111…`, `0x4444…`, `0xff000000`, `0x8888…`, `0x2222…` (`0x120` reused for the basis' capacity from 433) |
| `0x38`, `0x40`, `0x48`, `0x50`, `0x58` | 93 to 110 | per pass: `doubled`'s pointer, `8 len`, `len = 2^k`, `what`'s cursor, `doubled`'s end |
| `0x60`, `0x68`, `0x70`, `0x78`, `0x80`, `0x100`, `0x108`, `0x110` | 111 to 175 | per pass: the classes of `reverse_bits(what[k])` (3 to 0) and of `what[k]` (3, 2, 1, 0) |
| `0xb0` .. `0xc8`, `0xd0`, `0xd8`, `0xe0`, `0xf8` | 176 to 252 | per product: the classes of `basis[t]` (3 to 0), the destination and source cursors, two partial products |
| `0xf8`, `0x120` | 433 to 443 | the basis' pointer and capacity for the dot product and the free |

Callee-saved registers at pass heads (91): `x8 = 0xff0000`, `x9 = ALLOC`'s heap word, `x18` the hole list, `x19 = 2^k`, `x20 = count`, `x21` `what`'s cursor, `x25`, `x27` masks, `x26` the basis' pointer.

## 3. Regions

| # | labels | instr. | Rust construct | loops | call sites |
| --- | --- | --- | --- | --- | --- |
| R0 | 0 to 13 | 14 | prologue | | |
| R1 | 14 to 41, 518, 519 | 30 | arguments to registers, `vec![K(1)]` (`allocate_first_fit(ALLOC + 8, 8, 8)`, `used += size` inline), the header; a failed allocation (28) to `halt` | | s0 aff 26, s9 `halt` 519 |
| R2 | 42 to 86 | 45 | `what` empty to 431; the masks; to 91 | | |
| R3 | 87 to 90 | 4 | `len == 0` (dead: `len = 2^k >= 1`) | | |
| R4 | 91 to 175 | 85 | the pass' test (`len >= count` to 431), `doubled`'s buffer (`8 len` bytes; null to `halt`), `what[k]`'s classes and its reversal's | outer head 91 | s1 aff 102 |
| R5 | 176 to 387 | 212 | `doubled[t] = basis[t] * what[k]`: four class products per half, the reversal, `z0` to `z3`, the reduction, the store | head 176, back-edge 387 | none |
| R6 | 388 to 430 | 43 | `basis.extend(doubled)`: reserve where `cap - len < len` (the test at 393, the call at 423 to 430, then back to 394), `memcpy`, the length `2 len` stored, `doubled` freed (`used -= 8 len` inline, 412 to 415); back to 91 or at `what`'s end to 431 | outer back-edge | s4 reserve 428, s2 `memcpy` 402, s3 `deallocate` 411 |
| R7 | 431 to 443, 511 to 517 | 20 | `assert!(len >= count)` (to `panic_fmt`), `truncate` folded into the zip's length, the dot product's setup; no coefficient to 482 | | s8 `panic_fmt` 517 |
| R8 | 444 to 481 | 38 | `sum += p * b`: `base_mul` as two `clmul` and their reductions | head 444, back-edge 481 | s5, s6 `clmul` 449, 461 |
| R9 | 482 to 493 | 12 | the basis freed, `used -= 8 cap` (`cap == 0` at 483 dead: `cap >= 1`) | | s7 `deallocate` 489 |
| R10 | 494 to 510 | 17 | the sum to `a0`, `a1`; epilogue | | |

## 4. Liveness at the cuts

`contract-fuzz/liveness.py --cuts` over the template and `Cuts.lean` (arguments `contract-fuzz/liveness/novel_eval.args`, dead map `liveness/novel_eval.dead`) reports no gap (`run_nv_liveness.log`) and no unpinned constant-size free (`run_nv_frees.log`; both frees have variable sizes, `8 len` at `0x40` and `8 cap` at `0x120`, each stated). The one dead-map line is N0's: every register stated by `r = X.regs`.

## 5. Parts and cut points

| cut | label | state |
| --- | --- | --- |
| `N0` | 0 | the entry (`Pre`) |
| `N1` | 91 | pass `k`'s head: `Passed count what k`, `k < |what|`, the basis (`basK wk k`, capacity `capK k`, length `2^k`) at `0x128`, the frame `LF` |
| `N2` | 176 | product `t` of pass `k`: `2^k < count`, `doubled` (its first `t` words) at `0x38`, the per-pass slots `PS`, the masks in registers |
| `N3` | 253 | mid-product: every live register and spill named as a term of `basis[t]` and `what[k]` (`cls`, `tm`, `zp`) |
| `N4` | 388 | pass `k`'s products done (`PS` at `t = 2^k`) |
| `N5` | 431 | the basis done: `Done count what k`, `BasAt` |
| `N6` | 444 | term `i < count`: the partial sum `dotK k i` in `x21`, `x20`, the cursors |
| `N7` | 482 | the sum done, the basis to free |

| goal | from | to | labels | calls |
| --- | --- | --- | --- | --- |
| `P1Goal` | N0 | N1 at 0, N5 at 0 | 0 to 86, 518, 519 | aff, `halt` |
| `P2Goal` | N1 | N2 at 0, N5 | 87 to 175 | aff, `halt` |
| `P3Goal` | N2 | N3 | 176 to 252 | none |
| `P4Goal` | N3 | N2 at `t + 1`, N4 | 253 to 387 | none |
| `P5Goal` | N4 | N1 at `k + 1`, N5 at `k + 1` | 388 to 430 | reserve, `memcpy`, `deallocate` |
| `P6Goal` | N5 | N6 at 0, N7 | 431 to 443, 511 to 517 | `panic_fmt` |
| `P7Goal` | N6 | N6 at `i + 1`, N7 | 444 to 481 | `clmul` twice |
| `P8Goal` | N7 | return | 482 to 510 | `deallocate` |

## 6. Allocator sites and the budget

- s0 (26): `vec![K(1)]`, `allocP 8`.
- s1 (102), per pass: `doubled`, `allocP (8 2^k)`, freed at s3 (411) in the same pass.
- s4 (428), per pass where `capK k - 2^k < 2^k`: `DoReserveSpecT`, new capacity `max (max (2 cap) (2 len)) 4` (exact), the old buffer freed inside; charged `allocP (8 newCap)`.
- The cuts' budget: `spentP k = allocP 8 + growP k` at N1, N4 (after the pass' free), N5 to N7; `+ allocP (8 2^k)` while `doubled` is live (N2 to N4). `novelP_split` and `novelP_done` (proved in `Cuts.lean`) give `novelP count what = spentP k + novelGrowP count (what.drop k) (2^k) (capK k)` and `= spentP k` when done, so each stop site's room fact follows from `Room τ (novelP count what)`.

## 7. Call sites and contracts

| site | label | callee | contract | arguments |
| --- | --- | --- | --- | --- |
| s0 | 26 | `allocate_first_fit` | `AffSpecT` | `sret = sp + 0x140`, `ALLOC + 8`, align 8, 8 |
| s1 | 102 | `allocate_first_fit` | `AffSpecT` | `sret = sp + 0x140`, `ALLOC + 8`, align 8, `8 len` |
| s2 | 402 | `memcpy` | `MemcpyGH` | `basis + 8 len`, `doubled`, `8 len` |
| s3 | 411 | `deallocate` | `DeallocSpecTC` | `ALLOC + 8`, `doubled`, 8, `8 len` |
| s4 | 428 | `do_reserve_and_handle` | `DoReserveSpecT` | `a0 = sp + 0x128` (the header), `len`, `len`, 8 |
| s5, s6 | 449, 461 | `clmul` | `ClmulC` | a coefficient's limb, `basis[i]` |
| s7 | 489 | `deallocate` | `DeallocSpecTC` | `ALLOC + 8`, the basis, 8, `8 cap` |
| s8 | 517 | `panic_fmt` | `AbortsH` | the `assert!` |
| s9 | 519 | `halt` | `HaltH` | an allocation failure |

## 8. Findings

- `truncate(count)` is not executed: the zip stops at `count` and the free uses the capacity, so the Model's `truncate` only shortens the list the dot product reads.
- The dot product's reduction omits `hi >> 63` (zero for `clmul`'s high word); a parts lemma, as GluedEval's `hi128_clmul_shr63`.
- `len == 0` (92 to 87) and `cap == 0` (483) are dead: `2^k >= 1` and `capK k >= 1`; the parts refute them from `N1At` and `N7At`.
- `count = 0` reaches N5 at the first test and N7 with no term; `what` empty reaches N5 from 42 with `k = 0`.
- The reserve keeps the basis' header in the frame, so its post's header is the next pass' `BasAt` directly.
