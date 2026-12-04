# Map of `eq_kernel` (`Rv64mc.GenF.Verifier.Multilinear.EqKernel`, 1012 instructions)

Contract `EqKernelC` (`ProofF/Shared/Contracts/Multilinear.lean:202-240`, `ContractTH`, frozen): the slot in `a0` (24 bytes, `SlotOut Vec.byteSize`), the point's pointer and length `n` in `a1`, `a2` (`ESliceH`); the return is a new `Vec<E>` of `Model.eqKernelRust pt` (capacity and length `2^n`, one block of `eqKernelD n = alignSize (16 * 2^n)`), the point unchanged; peak `eqKernelP n` (the buffer plus, at `n >= 9`, one `Scaled` table of `alignSize (16 * 1408)`), drift `eqKernelD n`; the stop is `HeapStop` at `eqKernelP n`. Model: `Model.eqKernelRust` (a fold of `eqKernelPass` over the coordinates, each a fold of `eqKernelStep` over `j < 2^k` with `Scaler.new r (2^k)`, a table iff `2^k >= 256`). The template's entry is `0x80013960` in `out/genF.elf`; label `N` is the instruction at `0x80013960 + 4 N` (the executor's state at program counter `2 N`). Read off `llvm-objdump` of `out/genF.elf`, checked against the template, and run, by the cut predicates' fuzz. Frame `0x220` bytes: thirteen saves (`ra`, `s0`, `s1`, `s2` to `s11`) at `sp + 0x1b8 .. 0x218`.

## Regions

| labels | what |
| --- | --- |
| 0 to 13 | prologue, the saves |
| 14 to 25 | capacity check: `n & 63 >= 60` or `16 << n > 0x7ffffffffffffff8` goes to 26 |
| 26, 27 | `capacity_overflow` (an abort; at the image only reached for `n` of 59 to 63, without `Room`) |
| 28 to 39 | `allocate_first_fit(sp + 0x1a0, A + 8, 8, 16 << n)`; on failure 39 goes to `halt` (1010) |
| 40 to 49 | `used += size`; `0x38 = 2^n`, `0x20 = A`, `0x28 = A + 8` |
| 50 to 59 | `memset` of `16 * 2^n - 16` bytes when `n != 0`; the last element zeroed |
| 60 to 66 | the header `(2^n, P, 2^n)` at the slot; `out[0] = 1` |
| 67 | `n = 0` goes to 982 |
| 68 to 109 | the masks into registers and spill slots, then to 116 |
| 110 to 115 | the latch: `0x48 += 16`, `0x40 += 1`, the end at `0x30` goes to 982 |
| 116 to 121 | `2^(k+1) <= 2^n` (`slice_index_fail`, 997) and `k = 63` (`panic_fmt`, 1003): both dead (`k < n`, `n <= 26` at the image) |
| 122 to 128 | `Scaler::new(sp + 0x1a0, r, 2^k)` |
| 129 to 134 | `0x168` the tag, `0x48`, `0x40` respilled; `k > 59` goes to 167 (dead) |
| 135 to 145 | `t1 = 16 << k`, `a6 = 16 max(2^k, 1)`, `s3`, `s4` the table's or the value's limbs; tag `-1` goes to the plain spread (180) |
| 146 to 166 | the table loop: per `j`, `Scaled::mul`, store `h` at the upper half, `v ^ h` at the lower |
| 167 to 179 | free the table if its capacity is not zero (`deallocate(A + 8, ptr, 8, cap * 16)`, `used -= size`), to 110 |
| 180 to 356 | the plain spread: 24 pieces of `r` into `0x50 .. 0x118`, the widened masks at `0x108`, `0x158`, `0x160`, the end at `0x68` |
| 357 to 981 | the plain inner loop (624 instructions, three inline `clmul` by Karatsuba, a reduction by shifts); 980 back to 357, 981 to 110 |
| 982 to 996 | epilogue |
| 997 to 1011 | `slice_index_fail`, `panic_fmt`, `halt` calls |

## Frame slots

| slot | content | from |
| --- | --- | --- |
| `0x0`, `0x8`, `0x10` | the masks `0x55555555`, `0x33333333`, `0x0f0f0f0f` | prologue |
| `0x18` | the buffer `P + 8` | 40s |
| `0x20`, `0x28` | `A = 0xa0002008`, `A + 8` | 40s |
| `0x30` | the point's end `pt + 16 n` | 68 to 109 |
| `0x38` | `2^n` | 40s |
| `0x40`, `0x48` | `k`, `pt + 16 k` (spilled per pass) | 129 to 133 |
| `0x50` to `0x118` | the 24 pieces of `r` (plain passes) | 180 to 356 |
| `0x158`, `0x108`, `0x160` | the masks `0x0f0f..`, `0x3333..`, `0x5555..` widened | 180 to 356 |
| `0x68` | the inner loop's end `P + 8 + 32 * 2^k` | 180 to 356 |
| `0x168` | the `Scaler`'s tag | 129 |
| `0x170` to `0x198` | constants `0xff000000`, `0x2222..`, `0x4444..`, `0xff00`, `0x1111..`, `0x8888..` | 68 to 109 |
| `0x1a0` to `0x1b0` | `sret` of `allocate_first_fit`, then the `Scaler` (`ScalerAtH`, 3 words) | 28, 122 |

## Calls

| callee | contract | need |
| --- | --- | --- |
| `allocate_first_fit` | `AffSpecT` | 0 |
| `memset` | `MemsetH` | 0 |
| `Scaler::new` | `ScalerNewC` | 208 (image theorem `ScalerNew.total_image`) |
| `Scaled::mul` | `ScaledMulC` | 112 (image theorem `Field.ScaledMul.total_image`) |
| `deallocate` | `DeallocSpecTC` | 80 |
| `capacity_overflow`, `slice_index_fail`, `panic_fmt` | `AbortsH` | 0 |
| `halt` | `HaltH` | 0 |

`GenF.Needs EqKernel = 0x220 + 208 = 752`.

## Cuts (`ProofF/Multilinear/EqKernel/Cut.lean`, goals in `Parts.lean`)

| label | predicate | live |
| --- | --- | --- |
| 116 | `HdAt bO k` | `x2`, the masks, `s8 = pt + 16 k`, `s9 = k`, the fixed slots |
| 150 | `TlAt bO bT k j` | the cursors `s0`, `s5`, `s6`, the table's limbs `s3`, `s4`, `0x168`, `0x1a0 ..` |
| 180 | `PlAt bO k` | `t1`, `a6`, the limbs of `pt[k]` |
| 357 | `InAt bO k j` | the pieces, the cursors `a1`, `t1`, `s1`, `s9` |
| 110 | `LtAt bO k` | the fixed slots, `0x40`, `0x48` |
| 982 | `RetAt` | `x2`, the saves |

Goals: `EntryGoal` (0 to 116 or 982, or a stop), `HeadGoal` (116 to 150 or 180, or a stop), `TabGoal` (150 to 150 or 110, or a stop), `SpreadGoal` (180 to 357), `InnerGoal` (357 to 357 or 110), `LatchGoal` (110 to 116 or 982), `RetGoal` (982 to the return). `total_of_parts` is proved.

## Charges

`D = eqKernelD n` is charged at the entry and kept throughout (`Hp (bO :: live) D`); a table pass places `bT` by `Scaler::new` at `tau + D` (its stop is at `tau + D + tabT`, which is `tau + eqKernelP n` when `n >= 9`); `TlAt` keeps only the allocator with `bT` in use (no top bound), and the free returns the top under `tau + D` by `Canon.hi_le` (or `Canon.hi_le_top` when `tau + D` passes the heap's top).

## Internal stretches of `InnerGoal`

Points of low liveness inside 357 to 981, for splitting the proof: 357 to 535, 536 to 683, 684 to 811, 812 to 981 (the masks `s2`, `s7`, `s10`, `s11` restored at 852 to 861).

## Lemmas needed

- `outAt pt (k+1) = eqKernelPass ...` and `stepAt pt k (2^k) = outAt pt (k+1)` (fold unfolding), and `outAt pt n = eqKernelRust pt`.
- The inline product: the three `clmul` and the reduction equal `Scaled.mul_new` (as in `Scaled::mul`'s proof); the 24 pieces of `r` and their reversals as the Karatsuba operands.
- `memset` then the last element's store give `init n`; the header writes give `EVecAtH` at the return.
- The table free: `Canon.hi_le` after `deallocate`.

## Risks

- The inner loop is 624 straight-line instructions with 96 multiplications: the symbolic run must be split at the stretches above.
- The table pass relies on `ScalerAtH`'s table form and `ScaledMulC`'s pointer argument at `sp + 0x1a0`.

## Dead branches

- 119, 121 (`slice_index_fail`, `panic_fmt`): `k < n`, and `n <= 26` at the image after a successful allocation (`Ob`'s `addr + 16 * 2^n <= alloc.top`, `alloc.top <= 0x78000000` by `Fx.win`'s `heapEnd_le` or `Fx.hae`); the proof needs only `n <= 58`.
- 134 (`k > 59` to the free without a loop): dead by the same bound.
- 26 (`capacity_overflow`): reached only for `n` of 59 to 63, where `Room` fails (a stop).
