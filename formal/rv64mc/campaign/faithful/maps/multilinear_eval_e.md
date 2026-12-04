# Map of `multilinear_eval::<E>` (`Rv64mc.GenF.Verifier.Multilinear.MultilinearEvalE`, 1009 instructions)

Contract `MultilinearEvalEC` (`ProofF/Shared/Contracts/Multilinear.lean:236-275`, `ScopedTH`, frozen): the slot in `a0` (24 bytes, `SlotOut ResultE.byteSize`), the table's pointer and length `t` in `a1`, `a2`, the point's pointer and length `n` in `a3`, `a4` (`ESliceH`, `KeptH`, each apart from the slot when nonempty); the return writes `Model.multilinearEvalRust mle pt` at the slot (`ResultEAtH`: `Ok` tag `0` and the limbs, or `Err` tag `1` with its word at `slot + 8` naming a `VerifierError` variant, `ErrWordOk`, added by the cut review's J1; the code stores `MultilinearSize`, `0`), both slices unchanged, the blocks in use the entry's; peak `multilinearEvalEP t n` (where the sizes pass: the copy's `alignSize (16 t)` plus, when `t / 2 >= 256`, one `Scaled` table of `alignSize (16 * 1408)`; else `0`); the stop is `HeapStop` at that peak. Model: `Model.multilinearEvalRust` (the size check `n < 64 ∧ t = 2^n`, then a fold of `mlePass` over the point, each pass a fold of `mleStep` over `i < len / 2` with `Scaler.new r (len / 2)`, a table iff `len / 2 >= 256`, then `truncate`; the result `cur[0]`). The template's entry is `0x80002404` in `out/genF.elf`; label `N` is the instruction at `0x80002404 + 4 N` (the executor's state at program counter `2 N`). Read off the template (`Rv64mc/GenF/Tmpl/Verifier/Multilinear/MultilinearEvalE.lean`), and run, by the cut predicates' fuzz. Frame `0x260` bytes: thirteen saves (`ra`, `s0`, `s1`, `s2` to `s11`) at `sp + 0x1f8 .. 0x258`.

## Regions

| labels | what |
| --- | --- |
| 0 to 13 | prologue, the saves |
| 14 to 24 | the size check: `(1 << (n & 63)) == t` and `n < 64`, else to 959 |
| 25 to 37 | `allocate_first_fit(sp + 0x1e0, A + 8, 8, 16 t)` (`0x30 = A + 8`); a null pointer goes to `halt` (1001) |
| 38 to 43 | `used += size` |
| 44 to 52 | the copy, a loop tested at the bottom (`t = 2^n >= 1` elements, so the first iteration reads `mle[0]`) |
| 53 | `n = 0` goes to 967 (`s0 = A`, `s1` the slot, `s2 = 16 t`, `a1` the copy) |
| 54 to 104 | the prologue's words into the frame (`0x8`, `0x10`, `0x28`, `0x38`, `0x0`, `0x18`, `0x20` and nine masks), then to 111 with `s4 = pt`, `s8 = t` |
| 105 to 110 | the latch: `s4 = 0x48 + 16`, `s8 = 0x58`; the point's end `0x38` goes to 962 |
| 111 to 123 | `r = point[k]`, `0x48`, `0x40` spilled, `Scaler::new(sp + 0x1e0, r, len / 2)`, `0x50` the tag, `0x58` the half; `half = 0` goes to 946 (dead: `len >= 2`) |
| 124 to 134 | `s2`, `s9` the `Scaler`'s words at `0x1e8`, `0x1f0`; `s3 = 2 half`, `s4 = len` (rounded up to even); the `Plain` tag (`-1`) goes to 161 |
| 135 to 137 | `0x1d8 = 0`, the cursors `s10 = cur + 16`, `s8 = cur + 8` |
| 138 to 160 | the table loop: per `i`, the bound's check (`s4 = 2 i` goes to 995, dead), `Scaled::mul(table, cur[2i] + cur[2i+1])`, `cur[i] = cur[2i] + h`; `0x1d8 += 2`; while `2 i != 2 half`, then to 946 |
| 161 to 332 | the plain spread: `0x1d8 = 0`, the 24 masked pieces of `r` and of its bit reversals at `0x60 .. 0x118`, `0x128 = 2 half`, `0x120 = len` |
| 333 to 945 | the plain inner loop (613 instructions: the bound's check at 335 (995, dead), three carry-less products by masked integer multiplication, Karatsuba, the reduction, the store); 945 back to 333, else on to 946 |
| 946 to 958 | the pass's end: a positive tag (a `Table`'s capacity) frees the table (`deallocate(A + 8, ptr, 8, cap * 16)`, `used -= size`); then to 105 |
| 959 to 961 | the `Err` result: tag `1` and `0` at the slot, to 980 |
| 962 to 966 | after the last pass: `s0`, `s1`, `s2`, `a1` from the frame; a last length `0` goes to 1003 (dead: it is `1`) |
| 967 to 979 | `Ok(cur[0])` at the slot, `deallocate(A + 8, cur, 8, 16 t)`, `used -= size` |
| 980 to 994 | epilogue |
| 995 to 1008 | `panic_bounds_check` (995, 1003) and `halt` (1001) calls |

## Frame slots

| slot | content | from |
| --- | --- | --- |
| `0x0` | the copy `P` | 80 |
| `0x8` | its size `16 t` | 54 |
| `0x10` | the slot | 55 |
| `0x18`, `0x20` | `P + 16`, `P + 8` | 82, 79 |
| `0x28`, `0x30` | `A = 0xa0002008`, `A + 8` | 56, 32 |
| `0x38` | the point's end `pt + 16 n` | 62 |
| `0x40`, `0x48`, `0x50`, `0x58` | the pass's length, point cursor, `Scaler` tag, half length | 114, 112, 121, 122 |
| `0x60` to `0x118` | the 24 pieces of `r` (plain passes) | 161 to 328 |
| `0x120`, `0x128` | the length, `2 half` (plain passes) | 331, 332 |
| `0x130` to `0x188` | the inner loop's temporaries, each written before it is read in one step | 333 to 945 |
| `0x190` to `0x1d0` | the masks `0x3333..`, `0xff00`, `0x1111..`, `0x2222..`, `0x4444..`, `0x5555..`, `0x0f0f..`, `0xff000000`, `0x8888..` (the last loaded from `d_c8_d07a1b83`) | 64 to 103 |
| `0x1d8` | the loop's doubled index `2 i` | 135, 161, 158, 944 |
| `0x1e0` to `0x1f0` | `sret` of `allocate_first_fit`, then the `Scaler` (`ScalerAtH`, 3 words) | 30, 116 |

## Calls

| callee | contract | need |
| --- | --- | --- |
| `allocate_first_fit` | `AffSpecT` | 0 |
| `Scaler::new` | `ScalerNewC` | 208 (image theorem `ScalerNew.total_image`) |
| `Scaled::mul` | `ScaledMulC` | 112 (image theorem `Field.ScaledMul.total_image`) |
| `deallocate` (twice) | `DeallocSpecTC` | 80 (image theorem `Alloc.Deallocate.total_image`) |
| `panic_bounds_check` (twice) | `AbortsH` | 0 (dead) |
| `halt` | `HaltH` | 0 |

`GenF.Needs MultilinearEvalE = 0x260 + 208 = 816`. Every callee has an image theorem, so `total_image` takes only environment facts (`hae`, the class mask's word in `env.data`).

## Cuts (`ProofF/Multilinear/MultilinearEvalE/Cut.lean`, goals in `Parts.lean`)

| label | predicate | live |
| --- | --- | --- |
| 111 | `HdAt bO k` | `x2`, `s4 = pt + 16 k`, `s8 = 2^(n-k)`, the fixed slots |
| 138 | `TlAt bO bT k i` | the cursors `s8`, `s10`, the table's words `s2`, `s9`, `s3`, `s4`, `0x40 .. 0x58`, `0x1d8`, `0x1e8` |
| 161 | `PlAt bO k` | `s2`, `s9` the limbs of `pt[k]`, `s3`, `s4`, `0x40 .. 0x58` |
| 333 | `InAt bO k i` | the pieces, `0x120`, `0x128`, `0x1d8`, the cursors `a1`, `a2`, `s4` |
| 105 | `LtAt bO k` | the fixed slots, `0x48`, `0x58` |
| 967 | `FnAt` | `s0`, `s1`, `s2`, `a1`, `0x30` |
| 980 | `RetAt` | `x2`, the saves |

Goals: `EntryGoal` (0 to 111, 967 or 980, or a stop), `HeadGoal` (111 to 138 or 161, or a stop), `TabGoal` (138 to 138 or 105), `SpreadGoal` (161 to 333), `InnerGoal` (333 to 333 or 105), `LatchGoal` (105 to 111 or 967), `FinGoal` (967 to 980), `RetGoal` (980 to the return). `total_of_parts` is proved.

Dead on purpose (`contract-fuzz/liveness/multilinear_eval_e.dead`): `0x1e8` at 161 and 333 (read at 948 only for a positive tag; `PlAt`, `InAt` pin `0x50` to the `Plain` tag). Liveness: `contract-fuzz/liveness_multilinear_eval_e.log`, `gaps: 0`, `free pins missing: 0`.

## Charges

`D = alignSize (16 t)` is charged at the entry and kept throughout (`Hp (bO :: live) D`). A table pass places `bT` by `Scaler::new` at `tau + D` (its stop at `tau + D + tabT`, which is `tau + multilinearEvalEP t n` since the pass's half length is at most `t / 2`; in a plain pass `Scaler::new`'s stop is at `tau + D`, below the peak); `TlAt` keeps only the allocator with `bT` in use (no top bound), and the free returns the top under `tau + D` by `Canon.hi_le` (or `Canon.hi_le_top`). The copy's free at 976 leaves the entry's blocks in use, the scoped post (drift `0`; `HeapPost` asks no top bound).

## Internal stretches of `InnerGoal` and `SpreadGoal`

Points for splitting the proofs (private to the parts' files): the spread at about 222 (after the pieces of `a` and its reversal) and 272; the inner loop, as proved, in four stages cut at 485, 666 and 839: 333 to 485 (152 instructions), 485 to 666 (181), 666 to 839 (173) and 839 to 947 (108), each cut where few registers are live, and each stage named at whole `clmul_low`s, class sums and bit reversals within it (the cut review's J2 plan, 380, 530, 610, 700 and 823 with no stretch over 150, was not needed: the stages close at the heartbeats in `wf5-defence.md`); the stores at 937, 938.

## Lemmas needed

- `curAt mle pt (k + 1) = (stepAt mle pt k half).take half`, `(curAt mle pt k).length = 2^(n - k)`, and `multilinearEvalRust mle pt = some ((curAt mle pt n).getD 0 0)` under `Sz`.
- `stepAt` reads only entries at or past `i` (`2 i >= i`), so the memory's prefix agrees with the Model step by step.
- The inline product (masked integer multiplication, Karatsuba, the reduction) equals `x * r`; `Scaled::mul`'s `scaledMul` equals `Scaler.mul (.table _)` (`Scaler.mul_new`).
- The copy loop gives `EListAtH (pw bO) mle`.
- The table free: `Canon.hi_le` after `deallocate`; the copy's free: `AllocAt` with `live`.

## Risks

- The inner loop is 613 straight-line instructions with 96 multiplications: the symbolic run must be split at the stretches above, and the product's correctness is a separate lemma (F4's `InnerModel` for `eq_kernel` has the same shape and may be shared after its merge).
- The memory past `curAt`'s length is stale; no cut states it.

## Dead branches

Each is refuted by `k < n` and the length words the cuts state (`s8`, `0x40`, `0x58`, `s3`, `s4`, `0x120`, `0x128`, `0x1d8`); none needs `Ob` or any heap bound (cut review J5).

- 123 (`half = 0`): `HdAt`'s `s8 = 2^(n-k)` with `k < n`, so `len >= 2` and the half `0x58` is at least `1`.
- 139, 335 (`panic_bounds_check` at 995): `0x1d8 = 2 i` with `i < half`, against `s4 = len = 2 half`.
- 966 (`panic_bounds_check` at 1003): `LtAt`'s `0x58 = 2^(n-k-1)` at `k = n - 1` is `1`.
- 37 (`halt`): reached only where `allocate_first_fit` finds no hole, without `Room` for `D` (a stop).
