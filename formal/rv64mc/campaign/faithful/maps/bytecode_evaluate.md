# Map: `<verifier::bytecode::Bytecode>::evaluate` (faithful image)

Template `Rv64mc/GenF/Tmpl/Verifier/Bytecode/Bytecode/Evaluate.lean`, function `GenF.Idx.Verifier.Bytecode.Bytecode.Evaluate`: 724 instructions, 7 back-edges, 8 calls (`eq_kernel` twice, `clmul` three times, `deallocate` twice, `panic_bounds_check`). Contract `EvaluateC` (`Rv64mcFaithful/ProofF/Bytecode/Evaluate/Defs.lean`, `ScopedXTH`, stop `EvaluateFail`). Model `Model.evaluateRust`, `Model.blockValueRust`. Arguments: `a0` the `Result<E, VerifierError>` slot (24 bytes), `a1` the `Bytecode` (blocks `Vec` header at 0: cap, ptr at 8, length at 16; `len` at 24), `a2`, `a3` the point's slice. Labels below are the listing's (a state at label `k` is at body index `2 k`); the listing was printed from the template with a small script over `contract-fuzz/liveness.py`'s parser, and the product's intermediate values were located by running the template concretely on random inputs and matching registers and slots against `clmulLow`, `reverse` and `baseMul` of the operands.

## Frame (`sp = top - 0x1d0`)

| slot | holds |
| --- | --- |
| `0x168` to `0x1c8` | the thirteen saves (`ra`, `s0` to `s11`; `FromElemForms.mem0`'s shape, `top - 104 .. top`) |
| `0x138`, `0x140`, `0x148` | the low table's `Vec<E>` (cap, ptr, len), `eq_kernel`'s first result |
| `0x150`, `0x158`, `0x160` | the high table's `Vec<E>`, the second result |
| `0x010` | the result slot's address (`a0`) |
| `0x008`, `0x060` | the low table's capacity and pointer (copied for the frees and the sum) |
| `0x000`, `0x028` | the high table's capacity and pointer |
| `0x058` | the low table's length (the bounds check's limit) |
| `0x020` | the blocks' pointer |
| `0x018` | `n = min(blocks.len, high.len)`, the zip's length |
| `0x118`, `0x120`, `0x0e8`, `0x0f0` | the class masks `0x1111…`, `0x2222…`, `0x4444…`, `0x8888…` (the last loaded from `L.d_c8_d07a1b83`) |
| `0x130`, `0x128`, `0x078`, `0x070`, `0x068` | the reversal masks `0xff000000`, `0xff00`, `0x0f0f0f0f`, `0x33333333`, `0x55555555` |
| `0x048`, `0x050` | the accumulator's limbs (stored at the outer head) |
| `0x040` | the block index `k` |
| `0x038`, `0x030` | the block's high weight's limbs |
| `0x088`, `0x080` | the block's member count and its members' pointer |
| `0x100`, `0x0f8` | the block value so far, limbs 0 and 1 |
| `0x0e0` | the member index `j`, spilled across the product |
| `0x090` to `0x0d8`, `0x108`, `0x110` | the product's spills |

## Regions (labels)

| labels | instr. | what | calls |
| --- | --- | --- | --- |
| 0 to 19 | 20 | saves; `len < 64` and `self.len == 1 << len`, else to 671 | none |
| 20 to 38 | 19 | `m = min(len, 14)`; `eq_kernel(point[..m])` into `sp + 0x138`, `eq_kernel(point[m..])` into `sp + 0x150` | 2 `eq_kernel` |
| 39 to 51 | 13 | `n = min(blocks.len, high.len)`; the tables' cap and ptr spilled; `n = 0` to 689 | none |
| 52 to 93 | 42 | accumulator `(a4, a3) = 0`, `k = 0` in `a5`; low len, blocks ptr, the masks, `n` spilled; to 160 | none |
| 160 to 182 | 23 | **outer head (cut O k)**: accumulator stored, `k` stored, block `k`'s header at `bp + 24 k` (len in `a3`), weight `high[k]` spilled; empty block to 94; else `j = 0` in `t1`, value `0`, members' pointer spilled; to 649 | none |
| 94, 95 | 2 | empty block: value `0` | none |
| 649 to 658 | 10 | **member head (cut Mb k j)**: member `j` at `q + 32 j`, its positions' length in `a3`; none to 183, else `(a5, t0) = 0`, positions' pointer in `a4`, low ptr and len in `a2`, `a1` | none |
| 659 to 670 | 12 | **positions loop (cut P k j i)**: `pos = [a4]` (`lhu`), `pos ≥ low.len` to 720; `(a5, t0) ^= low[pos]`; `a4 += 2`, `a3 -= 1`; back to 659, else to 185 | none |
| 183, 184 | 2 | no position: `(a5, t0) = 0` | none |
| 185 to 648 | 464 | **the product**: `[0x100], [0xf8] ^= mulKE((a5, t0), word)`, both `baseMul`s inlined (each `clmul_low` twice, the second on reversed operands, and the reduction); `j` spilled at `0x0e0`, restored, `j + 1`; `j + 1 = count` to 96, else to 649 | none |
| 96 to 159 | 64 | **the weight**: `k + 1`; `high[k] * value` by three `clmul`s (Karatsuba) and the reduction, `^=` into the accumulator; `k + 1 = n` to 691 with the accumulator in `(a4, a3)`, else to 160 | 3 `clmul` |
| 689, 690 | 2 | `n = 0`: accumulator `0` | none |
| 691 to 719 | 29 | `Ok(acc)` at the slot (tag `0`, limbs at 8, 16); the high table freed where its cap is nonzero (`deallocate(ALLOCATOR + 8, ptr, 8, 16 cap)`, `used -= size`), then the low table likewise; to 674 | 2 `deallocate` |
| 671 to 673 | 3 | `Err(MultilinearSize)`: tag `1`, `0` at 8 | none |
| 674 to 688 | 15 | epilogue | none |
| 720 to 723 | 4 | `panic_bounds_check(pos, low.len)` | 1 `panic_bounds_check` |

## Cut predicates and invariants (Model terms)

Notation: `pt` the point, `n0 = pt.length`, `lw = eqKernelRust (pt.take (lowLog n0))`, `hw = eqKernelRust (pt.drop (lowLog n0))`, `B = bc.blocks`, `Z = B.zip hw`, `n = Z.length = min(B.length, hw.length)`. `psum lw ps i` the sum of `lw.getD p 0` over the first `i` positions; `bv lw blk j` the sum of `mulKE (psum lw ps |ps|) w` over the first `j` members; `acc k` the sum of `w * blockValueRust lw blk` over the first `k` pairs of `Z`.

- **After the entry** (memory `M1`): the allocator with the tables' blocks `bH ++ bL` (fresh) in front of `live`, its top at most `τ + eqKernelD lo + eqKernelD hi`; both tables' headers in their slots (`EVecAtH`); every frame constant above in its slot; the entry's memory kept outside the entry's write set (`Mm`). From here to the exit the code writes only its frame and `clmul`'s stack, so the loops carry `FrameW (stack below top - 104) M1 M`, the static data and the code, and read every heap word (blocks, members, positions, both tables) through it.
- **O k** (label 160), `k < n`: `a5 = k`, `(a4, a3) = limbs (acc k)`; no position read so far is out of bounds (`Good k`: every position in the first `k` blocks is below `2^lowLog n0`).
- **Mb k j** (label 649), `j < |B[k]|`: `t1 = j`; slots `0x048`, `0x050` `= limbs (acc k)`, `0x040 = k`, `0x038`, `0x030` the weight `hw[k]`, `0x088 = |B[k]|`, `0x080` the members' pointer, `0x100`, `0x0f8 = limbs (bv lw B[k] j)`; `Good k` and the first `j` members' positions in bounds.
- **P k j i** (label 659), `i < |ps|` for member `j`'s positions `ps`: `a4 = pptr + 2 i`, `a3 = |ps| - i`, `(a5, t0) = limbs (psum lw ps i)`, `a2` the low pointer, `a1 = 2^lowLog n0` (the low length), `a7` the member's address, `t1 = j`; the first `i` positions in bounds. One iteration: `ps[i] ≥ 2^lowLog n0` panics (`EvaluateFail`: `k < n` and `B[k] ∈ B.take hw.length`), else `i + 1`.
- **Prod k j** (label 185): `a7` member `j`'s address, `(a5, t0) = limbs (psum lw ps |ps|)`, `t1 = j`; every frame constant. Exit: `0x100`, `0x0f8 = limbs (bv lw B[k] (j + 1))`, `t1 = j + 1`, to 96 when `j + 1 = |B[k]|`, else to 649.
- **W k** (label 96): `0x100`, `0x0f8 = limbs (blockValueRust lw B[k])`, every position of block `k` in bounds. Exit: `(a4, a3) = limbs (acc (k + 1))`, `a5 = s0 = k + 1`, to 691 when `k + 1 = n`, else to 160.
- **X** (label 691): `(a4, a3) = limbs (acc n)` `= limbs (evaluateRust bc pt)` (`acc n` is the Model's fold over `Z`), `¬ EvaluateFail` (`Good n`).

## Cut plan (parts and their modules under `ProofF/Bytecode/Evaluate/`)

1. `Entry` (0 to 93, 671 to 688): the size check (`Err`, the epilogue, nothing allocated), both `eq_kernel` calls (`EqKernelC` through `ContractTH.call`), the constants; to O 0 or, for `n = 0`, to X.
2. `Outer` (160 to 182, 94, 95): to Mb k 0, or W k for an empty block.
3. `Member` (649 to 670, 183, 184, 720 to 723): the member head and the positions loop (induction on `i`), the panic; to Prod k j.
4. `Prod` (185 to 648): one theorem, nine executor stretches stopping at 323, 378, 443, 448, 512, 565, 619 and 649/96, naming `reverse x0`, `reverse w`, the four `clmulLow`s and the two reversed products, closing with `baseMul`'s definition by `ac_rfl`.
5. `Weight` (96 to 159): three `clmul` calls (`ClmulC`, `keepAbove`), the Karatsuba combination (`eMul_eq_halves`, `field_norm`, `ac_rfl`), the loop test.
6. `Exit` (689 to 719, 674 to 688): `Ok` stored, both frees (`DeallocSpecTC.site`), the live set back to `live`, the epilogue.
7. `Evaluate.lean`: the loops composed (structural recursion on the blocks and members left), `run` over a fixed ghost allocator, `total`, `total_image`.
