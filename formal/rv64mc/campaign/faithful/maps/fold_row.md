# Map of `fold_row` (`Rv64mc.GenF.Verifier.Whir.FoldRow`, 970 instructions)

Contract `FoldRowC` (`ProofF/Whir/Contracts.lean`, `ContractXTH`): `values: Vec<E>` header at `a0` (consumed), `x` in `a1`, the rounds at `a2` (`a3` of them, 32 bytes each: `alpha` at 0, `beta` at 16); returns `Model.foldRowRust values x rounds` in `a0`, `a1`; stops (`assert_eq!`) exactly where the Model is `none`. Model: `Model.foldRowRust`, `foldRowRound`, `foldRowStep`, `mulKE`. Labels below are the listing's (`asm.py`); a state at label `k` is at program counter `2 k`. Frame `0x200` bytes: thirteen saves at `sp + 0x198 .. 0x1f8`.

## Regions

| labels | what | calls | notes |
| --- | --- | --- | --- |
| 0 to 16 | prologue: saves, `x` at `sp + 0x20`, the header's address at `sp + 8`; `rounds.len() == 0` goes to label 920 | none | |
| 17 to 67 | the masks of the inlined carry-less product (`0x1111…`, `0x2222…`, `0x4444…`, `0x8888…` from static data `d_c8_d07a1b83`; `0x5555…`, `0x3333…`, `0x0f0f…`, `0x00ff…`, `0xff00`), the rounds' end `a2 + 32 a3` at `sp + 0x28`, `len` at `sp + 0x38`, the buffer's `ptr + 8` and `ptr + 16` at `sp + 0x18`, `sp + 0x10`; spills to `sp + 0x150 .. 0x188` | none | reads one static word: the image theorem takes it as an `∈ env.data` fact |
| 68 to 76 | **outer loop head** (rounds): next round (`sp + 0x30 += 32`), exit to label 922 at the end; `half = len >> 1` stored at `sp + 0x38`; `half == 0` skips the inner loop (back to 68) | none | back-edge 1 (from 919 and 76) |
| 77 to 281 | `affine = alpha + beta * x`: `clmul(beta.c0, x)` (label 82) and `clmul(beta.c1, x)` (label 100), each reduced modulo `x^64 + x^4 + x^3 + x + 1` (shifts and xors, labels 83 to 96 and 101 to 113), added to `alpha`; then `affine`'s two limbs bit-reversed and split by the masks (labels 114 to 281) into 16 spilled operands at `sp + 0x40 .. 0x148` for the inner loop's products; the inner loop's end `ptr + 32 half` at `sp + 0x40` | 2 `clmul` (`Whir.Pending.ClmulC`) | the only calls of the hot path |
| 282 to 918 | **inner loop** (`i` in `0 .. half`): load `values[2 i]` (4 words at `cursor - 16 .. + 8`), compute `values[2 i + 1] + affine * values[2 i]` by three carry-less 64-bit products emulated with integer `mul` on masked nibble-planes (32 `mul` each: labels 298 to 394, 481 to 590, 664 to 787; Karatsuba over `E = K[y]/(y^2 + x y + 1)`), each high half by the bit-reversal trick, then the reductions; store `values[i]` (labels 912, 915); cursor `+= 32`, destination `+= 16` | none | back-edge 2 (918 to 282); about 630 straight-line instructions per iteration |
| 920 to 921 | no rounds: `len` read from the header | none | |
| 922 to 925 | `assert_eq!(len, 1)`: to label 959 where `len != 1` | none | the exact stop (`FoldFail`) |
| 926 to 943 | read `values[0]` (two words), free the buffer where `cap != 0` (inlined `GlobalAlloc::dealloc`: `deallocate(ALLOCATOR + 8, ptr, 8, 16 cap)`, `used -= a1`) | 1 `deallocate` | the owned block leaves the live set |
| 944 to 958 | epilogue, return `values[0]` in `a0`, `a1` | none | |
| 959 to 969 | `assert_failed(Eq, &len, &1, None, location)` | 1 `assert_failed` (never returns, `a0 = 2`) | static data refs `d_c8_7c9fa136`, `d_c27_67d48bd8`, `d_c24_0ff591ec` (addresses only) |

## Cut plan (eight parts)

1. `pro` (0 to 67): prologue and masks, to `O` (outer head) with `rounds` read, or to label 920.
2. `outer` (68 to 76): head, to `A` (affine region) or to the assert (922).
3. `affine` (77 to 113): the two `clmul` calls and their reductions: `affine` as limbs (`Model.mulKE`, `alpha + _`), stop at 114.
4. `spread` (114 to 281): the bit-reversed mask planes of `affine`, spilled (pure bit manipulation; state: the 16 spills as functions of `affine`'s limbs).
5. `inner1` (282 to about 400): loads, first product.
6. `inner2` (about 400 to 600): second product.
7. `inner3` (about 600 to 918): third product, reductions, the store, the back-edge test.
8. `exit` (920 to 969): the assert, the read, the free (`dealloc_site`), the epilogue; the `assert_failed` stop.

## What the proof needs beyond the executor

* **The inlined carry-less product is `Model.clmul`**: the integer-`mul` nibble-plane emulation (`(a & m_i) * (b & m_j)` summed and masked back) and the bit-reversal high half, as a lemma over `BitVec 64` (no reasoning on the machine). Track F's `clmul` proof (`Field.Clmul.total_image`, branch `formal/rv64mc-faithful-wf1`) proves the same emulation inside the callee's machine proof; the lemma to share is its pure part, in `Shared/Lemmas/` (`FieldBlocks.lean` on track F's branch, not on this branch).
* **The Karatsuba combination and the reduction are `E`'s product** (`Model` multiplication on limbs): a pure lemma, then `foldRowStep`.
* **Straight-line parts of 120 to 200 instructions** with intermediate states that name every live register and spill as a function of the iteration's inputs (`affine`'s planes, `values[2 i]`, `values[2 i + 1]`); the inner loop's state at label 282 is `values` after `i` steps of `foldRowStep` on the round's input (`List.foldl`), the destination and cursor `ptr + 16 i`, `ptr + 32 i + 16`.
* The outer loop's invariant: `values` (in the buffer, `len` at `sp + 0x38` the current length) `= rounds.take r |>.foldl (foldRowRound x) values₀`, the buffer the owned block, kept by every store (they are inside it).
