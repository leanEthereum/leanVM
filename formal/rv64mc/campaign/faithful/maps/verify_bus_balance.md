# Map: `verifier::bus::verify_bus_balance` on the faithful image (wave B1)

The template is `Rv64mc/GenF/Tmpl/Verifier/Bus/VerifyBusBalance.lean` (3,601 instructions, `0x80019220` to `0x8001ca60` in `out/genF.elf`, image `8174ecc2...`, 154 call sites of which 53 reach the allocator, 38 back-edges). `verify_gkr_grand_products` is inlined, and so are `Transcript::sample`, `samples`, two `next_scalar`s, the `E` products of the GKR layer check and of the padding rows, `padding_weight`, and every drop of a `Vec<E>`. Label `N` is instruction `N` (the body interleaves one `Llabel` and one instruction), at pc `0x80019220 + 4N` and executor state `⟨i, 2N, ret, top⟩`, as in `p1-bytecode-map.md`. An annotated listing (label, pc, instruction) and the scripts that wrote this file's tables are in the run directory `scratchpad/run-wb1/map/` (`ann.py`, `vbb.ann`, `calls2.py`, `table.py`, `parts.py`). Everything below was read off that listing, `crates/verifier/src/bus.rs` and the Model (`Rv64mc/Model/Bus.lean`); it has not been checked by the fuzzer yet (section 9).

Throughout: `sp` is the function's own stack pointer (entry `sp` minus `0x5d0`); `res = a0` (the `Result<BusResult, VerifierError>` slot, 120 bytes), `layout = a1`, `t = a2` (the `Transcript`) at entry; `ALLOC = 0xa0002008`, `ALLOC + 8` its `HoleList`. The Model is `verifyBusBalanceRust layout bc` (`Model/Bus.lean`), with `verifyGkrRust`, `gkrLoopRust`, `gkrStepRust`, `frameworkRust`, `sideRust`, `sideStepRust`, `blockFormRust`.

## 1. Layouts (read from the code)

- `Layout` (at `a1`): `push` (`Vec<BusBlock>`: ptr at `0x20`, len at `0x28`), `pull` (`0x38`, `0x40`), `count` (`0x50`, `0x58`), `tables` (ptr `0x08`, len `0x10`), `bytecode` (`&Bytecode` at `0x90`), `log_memory` at `0x98`, `log_bytecode` at `0xa0`.
- `BusLayout` (56 bytes): `framework: Vec<Placement>` at 0, `tables: Vec<Placement>` at 24, `depth` at 48; `Placement` 16 bytes.
- `BusBlock` (48 bytes): `coordinates: Vec<Form>` (cap 0, ptr 8, len 16), `log_rows` at 24, `rows` at 32, `owner` at 40. `Table` 80 bytes, `padding: Vec<E>` at 0 (ptr `+8`, len `+16`). `Form` 24 bytes (its `Vec<(Vec<usize>, E)>`), a term 40 bytes.
- `Transcript` (at `t`): the squeeze cache at `0x0` (flag), `0x8`, `0x10` (a cached `E`), the sponge's output words at `0x18`, `0x20` after `duplex`; the absorb buffer at `0xe0` (four entries of 24 bytes: `E`, tag) with its count at `0x140`; the proof stream (`&[u64]` header pointer) at `0x148`, the cursor at `0x150`; `checked` (a byte) at `0x160`. These are what the inlined `sample` and `next_scalar` read and write; `NextScalarC` and `SampleC` (T2) do not cover them here, so B4 needs T's `TranscriptAtH` to expose these fields and a lemma per inlined step (section 8, finding 2).
- `Result<BusResult, VerifierError>`: `Err` is the niche `usize::MAX` in word 0 (`2^64 - 1`) and the error code in word 1 (and for errors forwarded from a callee, its two payload words at 8 and 16); `Ok` is the 120-byte `BusResult` copied by `memcpy` at label 3435: `claims` (0), `bytecode_point` (24), `point` (48), `forms` (72), `totals` (96).
- Error codes written here: 15 `AnnouncedTableSizes` (label 62), 11 `BusCountZero` (2115), 10 `GkrLayer` (2469, 2512), 12 `BytecodeShare` (2517), 13 `BytecodeValue` (3504); 2 for a stream read past its end (537, 2202) and `-1`-tagged forwards of `grind_check`, `sumcheck`, `next_scalars`, `next_scalar`, `multilinear_eval` and `Bytecode::evaluate` errors.

## 2. The frame (`0x5d0` bytes)

| slot | holds | written at (label) |
| --- | --- | --- |
| `0x568` to `0x5c8` | `s11` .. `s0`, `ra` | 1 to 13, restored 254 to 266 |
| `0x200`, `0x208`, `0x210` | `framework_log_rows = [0, log_memory, log_bytecode]` | 21 to 23 |
| `0x218`, `0x250`, `0x288` | push, pull, count `BusLayout` (depths at `0x248`, `0x280`, `0x2b8`) | `bus_layout` 30, 39, 48 |
| `0x130`, `0x128` | `log_memory`, `log_bytecode` | 71, 72 |
| `0x150` | `ALLOC + 8` | 77 |
| `0x2c0`, `0x2c8`, `0x2d0` | `weights: Vec<E>` (cap 16, ptr, len 16) | 508 to 510, 524 to 526 |
| `0xf8`, `0x100` | `beta` (from 553, 540); `known` from 2861 | |
| `0xf0`, `0xe8` | the count root `count` | 594, 595 |
| `0x158` | the GKR `layer` (from 54, 687); from 2875 the `forms` buffer pointer | |
| `0x160` | `t` | 554 |
| `0xb0`, `0xb8` | `values` (ptr, cap) during the GKR; `slot_point` (cap, ptr) from 2334 | 703, 686 |
| `0xc0`, `0x120` | `point` (cap, ptr) during the GKR; `0xc0` the tree values' capacity from 2210 | 646 to 649, 1987 to 1990 |
| `0x140` | the values' pointer (stored 1947, reloaded 2066); the tree values' pointer from 2125 (3467 frees them) | 1947, 2125 |
| `0x2d8`, `0x2e0`, `0x2e8` | the copy of `point` (cap, ptr, len) that the result takes (2397 frees the GKR's) | 2106 to 2109 |
| `0x80`, `0x40` | `equalities` (cap, ptr) | 724, 726, 766 |
| `0xa8`, `0xe0`, `0x88` | `x`, the sumcheck's challenges (cap, ptr, len); `0x28` and `x20` the sumcheck's claim | 762 to 769 |
| `0x78`, `0xa0` | `layer & 1`; `2^step` | 748, 729 |
| `0x70`, `0x148`, `0xc8` | `children: Vec<Vec<E>>` (cap, ptr, len) | 934, 918, 899 |
| `0x520` to `0x538` | scratch: `children` while collected, `values`, the iterators passed to `from_iter`, `block_form` | |
| `0x2f0`, `0x2f8`, `0x300` | `memory: Vec<E>` (`next_scalars(2)`) | 2140 to 2144 |
| `0x1e8`, `0x1f0`, `0x1f8` | `memory_final` high limb; `bytecode_final` | 2238, 2208, 2209 |
| `0x308`, `0x310`, `0x318` | `claims: Vec<ColumnClaim>` | `from` 2232 |
| `0x320`, `0x330`, `0x340` | `memory_index`, `bytecode_index`, `bytecode_share` (two words each) | 2297 to 2320 |
| `0x350`, `0x358`, `0x360` | `bytecode_point` | 2414 |
| `0x368` to `0x388` | closure 2's captures (`&weights`, `&memory_index`, `&memory`, `&bytecode_index`, `&bytecode_share`) | 2672 to 2680 |
| `0x390`, `0x398`, `0x3a0` | `totals: Vec<E>` | 2732 to 2734 |
| `0x3a8`, `0x3b0`, `0x3b8` | `forms: Vec<Vec<Form>>` | `from_elem` 2747 |
| `0x3c0` and up | callees' result slot; from 2748 the `Enumerate<IntoIter<Side, 3>>` (index at `0x3c0`, sides from `0x3d0`, 80 bytes each); from 3407 the `BusResult` assembled | |
| `0x4c8`, `0x4d0` | the side's `beta` | 2819 |
| `0x4d8`, `0x4f0`, `0x508` | `framework_selectors`, `table_selectors`, `shifted` (`Vec<E>` each) | 2829, 2840, 2851 |
| `0x10`, `0x08`, `0x68` | `res`, `layout`, `ALLOC` (saved callee registers `s9`, `s11`, `s10`), on the checked path only; `res` again for every path at 2338 (`la` then in `x21`) | 951 to 954, 2338 |

Callee-saved registers: `s1 = t` and `s10 = ALLOC` before the GKR loop; `s9 = res`, `s11 = layout` before 951 and from 1778 on; in the side loop `s8` is the side index (`x24`), `s7` the block index (`x23`) and `s11 = ALLOC + 8`.

## 3. Regions

| # | labels | instr. | Rust (`bus.rs`) / Model step | loops (head, back-edge) | call sites |
| --- | --- | --- | --- | --- | --- |
| R0 | 0 to 29 | 30 | prologue; `framework_log_rows` | | |
| R1 | 30 to 53 | 24 | the three `bus_layout`s (`busLayoutRust`); `require(push_layout.depth < 64)` | | 30, 39, 48 |
| R2 | 54 to 70, 98 to 185 | 105 | `grind_check(bus_grinding_bits(depth))`: depth 0 (65 to 68) or `grinding_bits(1 << depth)` inlined (leading zeros, 98 to 181) | | 68, 183 |
| R3 | 71 to 97, 269 to 511 | 270 | `weights = transcript.samples(16)` (`TM.samples 16`): the buffer (inlined `allocate_first_fit`, 256 bytes), sixteen inlined `sample`s, unrolled, each taking the cached `E` or calling `duplex` | unrolled | 79, 271 to 494 |
| R4 | 512 to 533 | 22 | `beta = transcript.sample()` | | 514, 531 |
| R5 | 534 to 642 | 109 | `verifyGkrRust`'s `(shared, count) = (next_scalar()?, next_scalar()?)`, both inlined (stream read, absorb into the buffer, `duplex` when it holds four); `values = vec![shared, shared, count]` (inlined allocation, 48 bytes) | | 561, 600, 628 |
| R6 | 643 to 685 | 43 | `point = Vec::new()`, `layer = depth`; `while layer > 0` entry test (to 2097 at depth 0); constants for the inlined product | | |
| R7 | 686 to 765 | 80 | GKR loop head; `combiner = sample()` (the grind of `grinding_bits(2)`, zero bits, is compiled out); `claim = poly_eval(values, combiner)`; `equalities` collected; `step`; `sumcheck` | head 686, back-edge 2070; fill 737/744 | 698, 708, 722, 758 |
| R8 | 766 to 936 | 171 | `children = (0..3).map(next_scalars(1 << step)).collect::<Result<Vec<_>, _>>()` (`GenericShunt`: three first pulls unrolled, then `with_capacity(4)` and the pull loop) | pulls 870/905, 872/885; growth 912 to 890 | 775, 790, 802, 854, 876, 912 |
| R9 | 937 to 1808 | 872 | `if checked`: `products` (each child's fold of `*` from `ONE`, the `E` product inlined: Karatsuba over three carry-less products in 64-bit halves and the reduction), `require(claim == poly_eval(products, combiner))`, `products` freed | children 997/1777 (to 988); values 1013/1776 | 974, 1795, 1805 |
| R10 | 1809 to 1842 | 34 | `y = samples(step)` (the grind of `grinding_bits(step << last)`, at most 4, zero bits, compiled out) | 1823/1842 | 1817, 1838 |
| R11 | 1843 to 1945 | 103 | `values = children.map(multilinear_eval(child, &y)).collect::<Result<_, _>>()` | 1895/1921; growth 1928 to 1913 | 1857, 1879, 1903, 1928 |
| R12 | 1946 to 2070 | 125 | old `values` freed; `point = [y, x].concat()`; old `point`, `y`, `x`, each child, `children`, `equalities` freed; `layer -= step` | child drop 2020/2033 | 1955, 1972, 1982, 1996, 2008, 2029, 2043, 2058 |
| R13 | 2071 to 2096 | 26 | GKR exit; the shared `Err` exit (2078 to 2094: `Err` into `res`, `weights` freed, then R1's drops from 188) | | 2090, 2096 |
| R14 | 2097 to 2120 | 24 | the depth-0 entry's registers; `if checked { require(count_root != 0) }` (11 at 2115) | | |
| R15 | 2121 to 2207 | 87 | `memory_low = &point[..log_memory]`, `bytecode_low` (bounds 3538, 3544); `memory = next_scalars(2)`; `memory_final` (inlined `next_scalar`); `bytecode_final` | | 2133, 2165, 2187 |
| R16 | 2208 to 2292 | 85 | `claims`: `[MEMORY_0, MEMORY_1].map(claim)` (`try_map`), `.into()` (`From`), two `push(claim(..))` | | 2228, 2232, 2241, 2273 (grow 2474, 2479) |
| R17 | 2293 to 2354, 2403 to 2414 | 74 | `index_mle` twice; `bytecode_share`; `sumcheck(bytecode_share, 3, &[None; 4])` (the equalities a static table, `d_c96_2ea9ab91`); `bytecode_value`; `bytecode_point = [bytecode_low, &slot_point].concat()` | | 2296, 2302, 2309, 2328, 2344, 2414 |
| R18 | 2415 to 2460, 2663 to 2667 | 51 | `if checked`: `require(claim == dot(eq_kernel(slot_point), weights) * bytecode_value)` (12), `require(bytecode.evaluate(bytecode_point)? == bytecode_value)` (13) | | 2422, 2429, 2433, 2443, 2452 |
| R19 | 2668 to 2747 | 80 | `framework` closure twice (closure 2: push at `gpow 0`, pull at `final_pc = gpow(2^log_bytecode - 1)`); `forms = vec![vec![Form::default(); 3]; tables.len()]` | | 2685, 2698, 2716, 2741, 2747 |
| R20 | 2748 to 2885 | 138 | the `sides` array and its `Enumerate<IntoIter>`; side loop head: `framework_selectors`, `table_selectors` (closure 3), `shifted` (closure 5), `known = dot(..)`; the block count `min(table_selectors.len, blocks.len)` | side head 2797, back-edges 3376/3386 (to 2794) | 2829, 2840, 2851, 2860 |
| R21 | 2886 to 3312 | 427 | block loop (`sideStepRust`): `padding_rows += ...` (2886 to 2928, the reduction inlined), bounds (`owner`, `side`), `block_form = constant(side_beta)` (inlined allocation, one 40-byte term), the coordinates' `add_scaled`, `forms[owner][side].add_scaled(&block_form, selector)`, `padding_weight(&point[..log_rows], rows)` inlined over `clmul`, `selector * weight * (block_form.evaluate(padding) + ONE)`, `block_form` dropped | block head 2930 (entry 2885), back-edges 3300/3312 (to 2886); coordinates 2995/3006; `padding_weight` 3034/3147; monomial drop 3285/3298 | 2960, 3003, 3015, 3042 to 3272 (13 `clmul`), 3254, 3294, 3308 |
| R22 | 3313 to 3394 | 82 | `ones_padding = E::sum(framework_selectors.chain(table_selectors)) + ONE`; `totals.push(tree_values[side] + known + ones_padding + padding_rows)`; `shifted` and the side's fingerprints freed; next side | | 3339, 3371, 3382, 3391 |
| R23 | 3395 to 3491 | 97 | the sides' iterator dropped; `Ok(BusResult { .. })` into `res` (`memcpy`, 120 bytes); `slot_point`, `memory`, `point`, `weights` freed; the three `BusLayout`s dropped; to the epilogue | | 3400, 3435, 3444, 3455, 3467, 3478, 3484, 3487, 3490 |
| R24 | 186 to 268 | 83 | `Err` into `res` (186, 187); the three `BusLayout`s' drops inlined (Err exits only); epilogue (254 to 268, shared with R23) | | 195 to 250 |
| R25 | 2355 to 2402, 2461 to 2662 | 251 | `Err` exits after the GKR: the live vectors freed in reverse order of creation, then 2078 or 2083 | 2492/2506, 2573/2587 | 2364, 2373, 2385, 2397, 2468, 2501 to 2656 |
| R26 | 3492 to 3600 | 109 | `Err` assembly for `Bytecode::evaluate` (3504 to 3537); abort stubs: `slice_index_fail` (3496, 3543, 3548), `panic_fmt` (3503, 3555), `panic_bounds_check` (3561 to 3600), `halt` (3563, reached from the three inlined allocations 82, 631, 2962) | | 14 |

Sum: 3,601. Dead on every input meeting `walk`'s preconditions (B4 refutes the branch, or takes the stop as `Fail`): `capacity_overflow` (2096), the squeeze-state assertions (2539, 3503, 3555), the absorb buffer's index checks (3568, 3589, 3594: the count is below 4 by the buffer's invariant). Reachable only on an ill-formed `Layout` (section 8, finding 3): 3556/3561 (`side_weights[slot]`), 3569/3574 (`forms[owner][side]`), 3579/3584 (`tables[owner]`), 3492 (`point[..log_rows]`), 3595/3600 (`tree_values[side]`); on a short `point`: 3538, 3544.

## 4. Loops and their invariants' Model shape

- **The GKR layer loop** (head 686, back-edge 2070, exit 2071; entry from 643 with `layer = depth`, `values = [shared, shared, count]`, `point = []`): at the head with `layer = L`, the Model state is the unfolding `verifyGkrRust depth = do shared; count; gkrLoopRust depth [shared, shared, count] []` reached `gkrLoopRust L values point` with transcript `t_L`: `values` (3 `E`, at `0xb0`/`0xb8`, a live block), `point` (at `0xc0`/`0x120`/`0x140`, a live block, or empty with pointer 8), `weights`, `beta`, `count` and the three `BusLayout`s in their slots, the transcript `TranscriptAtH t_L`, the live set `layouts ++ weights ++ values ++ point ++ live₀`. One iteration is `gkrStepRust L values point` (`Model/Bus.lean`): the legacy `Spec/Bus/VerifyGkr.lean` states the same contract for the non-inlined function and C1's `BusCompGoal` (`Model/Complete/Goals.lean`, proved in `A3.lean`) its `Comp` to the statement's `verifyBusBalance`.
  - `equalities` fill (737/744): the first `j` entries `Some point[j]`.
  - The children's pulls (870/905): `children` holds `next_scalars(2^step)` for the first `j` trees, the transcript advanced by `j` reads, a stored error ends the loop (`GenericShunt`'s residual: `Err` iff `TM.nextScalars` fails, `WFcommon.md` section 3).
  - The products (997/1777 over the children, 1013/1776 over a child's values): `products[i] = children[i].foldl (· * ·) 1` for `i < c`, and the accumulator after `k` values `(children[c].take k).foldl (· * ·) 1`, its limbs as `Model.eMul` (F1's `Shared/Lemmas/FieldBlocks.lean`, `eMul_eq_halves`, `field_norm`, apply to the inlined straight-line product).
  - `y` (1823/1842): `TM.samples step`, the first `j` samples.
  - `values` (1895/1921): `children.take j |>.mapM (multilinearEvalRust · y)`.
  - The child drop (2020/2033): the first `j` children's buffers freed.
- **The side loop** (head 2797, back-edges 3376/3386 to 2794, exit 3395 at side 3): after sides `0..s`, `forms` is `forms_s` and `totals` the first `s` totals, where `forms_0 = replicate tables.length (replicate 3 {})` and `(forms_{s+1}, total_s) = sideRust tables point treeValues forms_s s blocks_s layout_s fingerprints_s weights_s beta_s` (the three `sideRust` calls of `verifyBusBalanceRust`). Live: the layouts, `weights`, `point`, `slot_point`, `memory`, `claims`, `bytecode_point`, `forms`' blocks (a `FormsAtH` of `forms_s`), `totals`, the sides' fingerprints not yet consumed.
- **The block loop** (head 2930, back-edges through 2886, exit 3313): after `j` blocks of side `s`, `(forms, padding_rows) = ((tableSelectors.zip blocks).take j).foldl (sideStepRust tables point s sideWeights sideBeta) (forms_s, 0)`; the selectors' and `shifted`'s vectors live.
  - Coordinates (2995/3006): `block_form = (coordinates.zipIdx.take k).foldl (fun f (c, slot) => addScaledRust f c (sideWeights.getD slot 0)) (constantRust sideBeta)` (`blockFormRust`), through `AddScaledC` (L1), which regrows `block_form`'s terms.
  - `padding_weight` (3034/3147): the fold of `paddingWeightRust` (`Model/Multilinear.lean`) over `point.take log_rows` after `k` coordinates, through `ClmulC`.
  - Monomial drop (3285/3298): the first `k` terms' `Vec<usize>` freed.
- **Legacy shapes.** `Spec/Bus/VerifyBusBalance.lean` (whole function, `LayoutAt`, `TranscriptAt`, `BusResultAt`) and `Spec/Bus/BusR.lean` (the apartness the legacy proof needed: the layout and the bytecode it borrows apart from the slot and the transcript; the same holds here: the layout is read at 2447, 2742, 2782 after `res` and `t` are written) are the post's and precondition's templates over `Env`; the faithful contract restates them over `EnvH` with `ContractXTH` (exact stops, section 8, finding 3) and the `Shared/Repr` predicates.

## 5. Cut points and parts

Forty-two parts, each at most 150 instructions and 8 calls, cut at loop heads, after calls and at the shared exits. "Entry" names the cut predicate at the part's first label (the frame slots of section 2 that are live there, the Model state, the live set); "exits" the labels it leaves to.

| part | labels | instr. | calls (allocator) | entry predicate | exits |
| --- | --- | --- | --- | --- | --- |
| B1 | 0 to 70 | 71 | 4 (0) | `HoldsTH` pre at the entry | 71 (depth 0 grind `Ok`), 98 (depth > 0), 186 (`Err`) |
| B2 | 71 to 97 | 27 | 1 (1) | `Grd`: layouts at `0x218`, `0x250`, `0x288`, `log_memory`, `log_bytecode` at `0x130`, `0x128`, the grind done | 269 (cache empty), 284 (first sample cached), halt 3562 |
| B3 | 98 to 185 | 88 | 1 (0) | `Grd₀`: layouts, depth in `a2` | 71, 186 |
| B4 | 186 to 268 | 83 | 6 (6) | `ErrOut code`: the error's words in registers, the layouts live | return |
| B5 | 269 to 379 | 111 | 7 (0) | `Smp k`: `weights` buffer at `s0`, the first `k` samples written | 380 (cut by sample index) |
| B6 | 380 to 475 | 96 | 6 (0) | `Smp k` | 476 |
| B7 | 476 to 533 | 58 | 4 (0) | `Smp 13` | 534 (`weights` complete, `beta` in `a4`, `a5`) |
| B8 | 534 to 618 | 85 | 2 (0) | `Wts`: `weights` at `0x2c0`, `beta` | 619, 2078 (stream end), halt and bounds stubs |
| B9 | 619 to 685 | 67 | 1 (1) | `Gkr0`: `shared`, `count` | 686 (loop head), 2097 (depth 0) |
| B10 | 686 to 765 | 80 | 4 (1) | `GInv L` (section 4) | 766, 2355 (`sumcheck` `Err`) |
| B11 | 766 to 850 | 85 | 3 (0) | `Sc`: `x`, the claim, `equalities` | 851, 2603 (`next_scalars`' `Err`, the first child); 933 and 937 unreachable from B11 (`b11`) |
| B12 | 851 to 936 | 86 | 3 (2) | `Ch1` (the first child pulled) | 937, 2482 (`Err`); 2603 dead from B12 (`b12`) |
| B13 | 937 to 1012 | 76 | 1 (1) | `Chk`: `children` complete | 1013 (product loop), 1809 (replay: `Chk` with `checked = false`, no named cut); 2095 dead (`b13`) |
| B14 | 1013 to 1140 | 128 | 0 | `Prod j k` (accumulator limbs, child `j`, value `k`) | 1141 |
| B15 | 1141 to 1268 | 128 | 0 | the straight-line product's intermediate words at 1141 (the three carry-less products' partial words) | 1269 |
| B16 | 1269 to 1396 | 128 | 0 | as B15 at 1269 | 1397 |
| B17 | 1397 to 1524 | 128 | 0 | as B15 at 1397 | 1525 |
| B18 | 1525 to 1652 | 128 | 0 | as B15 at 1525 | 1653 |
| B19 | 1653 to 1777 | 125 | 0 | as B15 at 1653 | 1013 (`Prod c (k+1)`), 988 (next child) |
| B20 | 1778 to 1842 | 65 | 4 (2) | `Prods`: `products` complete | 1843, 2461 (`GkrLayer`) |
| B21 | 1843 to 1945 | 103 | 4 (2) | `Ys`: `y` | 1946, 2540, 2551 (`Err`) |
| B22 | 1946 to 2070 | 125 | 8 (7) | `Vals`: new `values` | 686 (`GInv (L - step)`), 2071 |
| B23 | 2071 to 2120 | 50 | 2 (1) | `GkrOut` (`verifyGkrRust depth` returned `(count, point, values)`) or `ErrG` | 2121, 2379, 188 |
| B24 | 2121 to 2207 | 87 | 3 (0) | `GkrOut`, `count_root ≠ 0` checked | 2208, 2366, 2378 (`Err`), stubs |
| B25 | 2208 to 2292 | 85 | 4 (0) | `Fin`: `memory`, `memory_final`, `bytecode_final` | 2293, 2472, 2477 (`push` growth) |
| B26 | 2293 to 2354 | 62 | 5 (0) | `Cl`: `claims` (four) | 2403, 2357, 3523 (`Err`) |
| B27 | 2355 to 2414 | 60 | 5 (3) | `ErrC` (an `Err` with the GKR's vectors live) or `Bs` | 2415, 2083 |
| B28 | 2415 to 2481 | 67 | 8 (4) | `Bp`: `bytecode_point` | 2668, 3506, 2516, 2246, 2275 |
| B29 | 2482 to 2560 | 79 | 5 (4) | `ErrCh` | 2588, 2565, 2603 |
| B30 | 2561 to 2667 | 107 | 6 (6) | `ErrCh'` | 2078, 3504 |
| B31 | 2668 to 2796 | 129 | 5 (0) | `Chkd`: the bytecode checks passed or skipped | 2797 (`SInv 0`) |
| B32 | 2797 to 2869 | 73 | 4 (0) | `SInv s` (the side loop's head) | 2870, 3320 |
| B33 | 2870 to 3013 | 146 | 3 (1) | `BInv j` (the block loop's head, 2930; first entry 2885) | 3016, 3313, stubs |
| B34 | 3014 to 3155 | 140 | 5 (0) | `AsForm` (3014, a boundary before the call's `set x1`: the block loop's state) with `add_scaled`'s post | 3156, stubs |
| B35 | 3156 to 3252 | 99 | 6 (0) | `Pw`: `padding_weight`'s value | 3253 |
| B36 | 3253 to 3312 | 58 | 5 (2) | `EvCall` (3253, a boundary before the call's `set x1`: `Pw`'s frame state) with `evaluate`'s post | 2886 (`BInv (j+1)` through 2929) |
| B37 | 3313 to 3394 | 82 | 4 (3) | `BOut`: the side's blocks done | 2794 (`SInv (s+1)`), 3395 |
| B38 | 3395 to 3447 | 53 | 3 (1) | `SOut`: three sides done | 3448 |
| B39 | 3448 to 3491 | 44 | 6 (3) | `OkOut`: `res` written | 254 (epilogue, in B4) |
| B40 | 3492 to 3537 | 46 | 4 (2) | `ErrBc` | 2362 |
| B41 | 3538 to 3563 | 26 | 5 (0) | abort stubs (each one call) | stop |
| B42 | 3564 to 3600 | 37 | 7 (0) | abort stubs | stop |

B14 to B19 are one straight-line `E` product (about 760 instructions, no call). Only its head 1013 has a cut (`Prod j k`); the entries of B15 to B19 (1141, 1269, 1397, 1525, 1653) have none and are open: a proof either composes the product through them as one part (as F1's `EMul` proof composes the carry-less halves) or adds register predicates naming those halves, with no heap or frame content beyond `Prod j k`'s. The 38 back-edges (source to target): 185 to 71 (the grind's `Ok`), 744 to 737, 885 to 872, 905 to 870, 915 to 890, 1005 to 986, 1776 to 1013, 1777 to 988, 1834 to 1823, 1842 to 1823, 1921 to 1895, 1931 to 1913, 2023 to 2020, 2033 to 2020, 2070 to 686, 3006 to 2995, 3147 to 3034, 3288 to 3285, 3298 to 3285, 3300 to 2886, 3312 to 2886, 3376 to 2794, 3386 to 2794, 3394 to 3350 (after `totals` grows), and on the `Err` and exit paths 2085, 2094 to 188, 2391, 2402 to 2083, 2476 to 2246, 2481 to 2275 (after `claims` grows), 2495, 2506 to 2492, 2576, 2587 to 2573, 2662 to 2078, 3491 to 254, 3527, 3537 to 2362.

## 6. Allocator sites (53)

| kind | labels |
| --- | --- |
| inlined `allocate_first_fit` (with `used +=`, `halt` on `Err`) | 79 (`weights`, 256 bytes), 628 (`values`, 48), 2960 (`block_form`, 40) |
| `__rust_alloc` | 722 (`equalities`, `24 len(point)`), 854 (`children`, 96), 974 (`products`, `16 children.len`), 1817 (`y`, `16 step`), 1879 (`values`, 64) |
| `do_reserve_and_handle` | 912 (`children`, 24-byte elements), 1928 (`values`, 16-byte) |
| `grow_one` | 2474, 2479 (`claims`), 3391 (`totals`) |
| inlined `deallocate` (with `used -=`) | normal path: 1805, 1955, 1982, 1996, 2008, 2029, 2043, 2058, 2443, 3294, 3308, 3371, 3382, 3444, 3455, 3467, 3478; `Err` paths: 195, 206, 217, 228, 239, 250, 2090, 2373, 2385, 2397, 2468, 2501, 2528, 2546, 2558, 2582, 2598, 2611, 2632, 2644, 2656, 3519, 3533 |

Indirect allocator sites through callees: `bus_layout` (B2), `next_scalars` (T3), `sumcheck` (T4), `multilinear_eval<E>` (F4), the two `concat`s (T3), `try_map`, `From`, closure 0 (B1), closure 2, closure 3, closure 5, the two `from_elem`s, the drops, `add_scaled` (L1), `eq_kernel` (F4), `Bytecode::evaluate` (B3, scoped), `E::sum<Chain>` (F2, consumes). The peak `P` of B4's contract is `waves.md` section 6's rows `cA`, `cB`, `cS` × 3 and the GKR's own vectors.

## 7. The 154 call sites

`arguments` are the last instructions setting each argument register before the call (`calls2.py`; a register not shown is not set in the 60 instructions before, or is a register the callee does not read); `sp+0x..` an address in this frame. Contract names are `waves.md` 2.3's, `status.md`'s, or this track's (`ClaimC`, `ClaimsFromC`, `TryMapC`, `ShiftedC`, `FormEvalC`; `ConstraintsC` is called from `table_sumcheck` only).

| label | part | callee | contract | arguments | what |
| --- | --- | --- | --- | --- | --- |
| 30 | B1 | `busLayout` | `BusLayoutC` (B2) | `a0=(sp+0x0218); a1=(sp+0x0200); a2=(0x0003); a3=(x21); a4=(x19)` | push layout into `0x218`: `bus_layout(&[0, log_memory, log_bytecode], layout.push)` |
| 39 | B1 | `busLayout` | `BusLayoutC` (B2) | `a0=(sp+0x0250); a1=(sp+0x0200); a2=(0x0003); a3=(x20); a4=(x18)` | pull layout into `0x250` |
| 48 | B1 | `busLayout` | `BusLayoutC` (B2) | `a0=(sp+0x0288); a1=(0x0008); a2=(0x0000); a3=(x24); a4=(x22)` | count layout into `0x288`, no framework rows |
| 68 | B1 | `grindCheck` | `GrindCheckC` (T2) | `a0=(x9); a1=(un (Unsext w) (0x0000))` | `grind_check(bus_grinding_bits(0))` (depth 0) |
| 79 | B2 | `allocateFirstFit` | `AffSpecT` (proved), inlined alloc | `a0=(sp+0x03c0); a1=(x26 0x0008); a2=(0x0008); a3=(0x0100)` | `weights` buffer, 16 E |
| 183 | B3 | `grindCheck` | `GrindCheckC` (T2) | `a0=(x9); a1=(un (Unsext w) (x11))` | `grind_check(bus_grinding_bits(depth))` |
| 195 | B4 | `deallocate` | `DeallocSpecTC` (proved), inlined free | `a0=(x26 0x0008); a1=ld (sp+0x0290); a2=(0x0008); a3=(shl x13 0x0004)` | free count framework, Err path |
| 206 | B4 | `deallocate` | `DeallocSpecTC` (proved), inlined free | `a0=(x26 0x0008); a1=ld (sp+0x02a8); a2=(0x0008); a3=(shl x13 0x0004)` | free count tables, Err path |
| 217 | B4 | `deallocate` | `DeallocSpecTC` (proved), inlined free | `a0=(x26 0x0008); a1=ld (sp+0x0258); a2=(0x0008); a3=(shl x13 0x0004)` | free pull framework, Err path |
| 228 | B4 | `deallocate` | `DeallocSpecTC` (proved), inlined free | `a0=(x26 0x0008); a1=ld (sp+0x0270); a2=(0x0008); a3=(shl x13 0x0004)` | free pull tables, Err path |
| 239 | B4 | `deallocate` | `DeallocSpecTC` (proved), inlined free | `a0=(x26 0x0008); a1=ld (sp+0x0220); a2=(0x0008); a3=(shl x13 0x0004)` | free push framework, Err path |
| 250 | B4 | `deallocate` | `DeallocSpecTC` (proved), inlined free | `a0=(x26 0x0008); a1=ld (sp+0x0238); a2=(0x0008); a3=(shl x13 0x0004)` | free push tables, Err path |
| 271 | B5 | `duplex` | `DuplexC` (T2) | `a0=(x9)` | a sample (weights or beta) when the squeeze cache is empty |
| 286 | B5 | `duplex` | `DuplexC` (T2) | `a0=(x9)` | a sample (weights or beta) when the squeeze cache is empty |
| 302 | B5 | `duplex` | `DuplexC` (T2) | `a0=(x9)` | a sample (weights or beta) when the squeeze cache is empty |
| 318 | B5 | `duplex` | `DuplexC` (T2) | `a0=(x9)` | a sample (weights or beta) when the squeeze cache is empty |
| 334 | B5 | `duplex` | `DuplexC` (T2) | `a0=(x9)` | a sample (weights or beta) when the squeeze cache is empty |
| 350 | B5 | `duplex` | `DuplexC` (T2) | `a0=(x9)` | a sample (weights or beta) when the squeeze cache is empty |
| 366 | B5 | `duplex` | `DuplexC` (T2) | `a0=(x9)` | a sample (weights or beta) when the squeeze cache is empty |
| 382 | B6 | `duplex` | `DuplexC` (T2) | `a0=(x9)` | a sample (weights or beta) when the squeeze cache is empty |
| 398 | B6 | `duplex` | `DuplexC` (T2) | `a0=(x9)` | a sample (weights or beta) when the squeeze cache is empty |
| 414 | B6 | `duplex` | `DuplexC` (T2) | `a0=(x9)` | a sample (weights or beta) when the squeeze cache is empty |
| 430 | B6 | `duplex` | `DuplexC` (T2) | `a0=(x9)` | a sample (weights or beta) when the squeeze cache is empty |
| 446 | B6 | `duplex` | `DuplexC` (T2) | `a0=(x9)` | a sample (weights or beta) when the squeeze cache is empty |
| 462 | B6 | `duplex` | `DuplexC` (T2) | `a0=(x9)` | a sample (weights or beta) when the squeeze cache is empty |
| 478 | B7 | `duplex` | `DuplexC` (T2) | `a0=(x9)` | a sample (weights or beta) when the squeeze cache is empty |
| 494 | B7 | `duplex` | `DuplexC` (T2) | `a0=(x9)` | a sample (weights or beta) when the squeeze cache is empty |
| 514 | B7 | `duplex` | `DuplexC` (T2) | `a0=(x9)` | a sample (weights or beta) when the squeeze cache is empty |
| 531 | B7 | `duplex` | `DuplexC` (T2) | `a0=(x9)` | a sample (weights or beta) when the squeeze cache is empty |
| 561 | B8 | `duplex` | `DuplexC` (T2) | `a0=(x23)` | `next_scalar` inlined: absorb buffer full |
| 600 | B8 | `duplex` | `DuplexC` (T2) | `a0=(x23)` | `next_scalar` inlined: absorb buffer full |
| 628 | B9 | `allocateFirstFit` | `AffSpecT` (proved), inlined alloc | `a0=(sp+0x03c0); a1=(x26 0x0008); a2=(0x0008); a3=(0x0030)` | `values = vec![shared, shared, count]`, 48 bytes |
| 698 | B10 | `duplex` | `DuplexC` (T2) | `a0=(x9)` | `combiner = sample()` |
| 708 | B10 | `polyEval` | `PolyEvalC` (F1) | `a0=(x13); a1=(x20); a2=(x23); a3=(x22)` | `claim = poly_eval(values, combiner)` |
| 722 | B10 | `rustAlloc` | `RustAllocSpecT` (proved) | `a0=(x11 x10); a1=(0x0008)` | `equalities` buffer, `24 len(point)` |
| 758 | B10 | `sumcheck` | `SumcheckC` (T4) | `a0=(sp+0x03c0); a1=(x8); a2=(x9); a3=(x20); a4=(un (Unsext w) (x23 0x0001)); a5=(x18); a6=(x8)` | `sumcheck(claim, 2^step + 1, equalities)` into `0x3c0` |
| 775 | B11 | `nextScalars` | `NextScalarsC` (T3) | `a0=(sp+0x03c0); a1=(x8); a2=(x23)` | child 0 `next_scalars(2^step)` |
| 790 | B11 | `nextScalars` | `NextScalarsC` (T3) | `a0=(sp+0x03c0); a1=ld (sp+0x0160); a2=(x8)` | child 1 (first pull after a `None`) |
| 802 | B11 | `nextScalars` | `NextScalarsC` (T3) | `a0=(sp+0x03c0); a1=ld (sp+0x0160); a2=(x8)` | child 2 (first pull) |
| 854 | B12 | `rustAlloc` | `RustAllocSpecT` (proved) | `a0=(0x0060); a1=(0x0008)` | `children` buffer, 4 `Vec<E>` (`GenericShunt` collect) |
| 876 | B12 | `nextScalars` | `NextScalarsC` (T3) | `a0=(sp+0x03c0); a1=ld (sp+0x0160); a2=(x24)` | the next child |
| 912 | B12 | `doReserveAndHandleGlobal` | `DoReserveSpecT` (proved) | `a0=(sp+0x0520); a1=(x23); a2=(0x0001); a3=(0x0018)` | `children` grows |
| 974 | B13 | `rustAlloc` | `RustAllocSpecT` (proved) | `a0=(shl x9 0x0004); a1=(0x0008)` | `products` buffer, `16 children.len` |
| 1795 | B20 | `polyEval` | `PolyEvalC` (F1) | `a0=(x18); a1=(x9); a2=(x23); a3=ld (sp+0x0030)` | `poly_eval(products, combiner)` |
| 1805 | B20 | `deallocate` | `DeallocSpecTC` (proved), inlined free | `a0=ld (sp+0x0150); a1=(x18); a2=(0x0008); a3=(shl x9 0x0004)` | free `products` |
| 1817 | B20 | `rustAlloc` | `RustAllocSpecT` (proved) | `a0=(shl x10 0x0004); a1=(0x0008)` | `y` buffer, `16 step` |
| 1838 | B20 | `duplex` | `DuplexC` (T2) | `a0=(x20)` | `y` sample |
| 1857 | B21 | `multilinearEvalE` | `MultilinearEvalEC` (F4) | `a0=(sp+0x03c0); a1=ld (x10 0x0008); a2=ld (x10 0x0010); a3=(x9); a4=ld (sp+0x01f8)` | values[0] = `multilinear_eval(children[0], y)` |
| 1879 | B21 | `rustAlloc` | `RustAllocSpecT` (proved) | `a0=(0x0040); a1=(0x0008)` | `values` buffer, 4 E |
| 1903 | B21 | `multilinearEvalE` | `MultilinearEvalEC` (F4) | `a0=(sp+0x03c0); a1=ld (x18 0xfffffffffffffff8); a2=ld (x18); a3=(x9); a4=ld (sp+0x01f8)` | values[i] |
| 1928 | B21 | `doReserveAndHandleGlobal` | `DoReserveSpecT` (proved) | `a0=(sp+0x0520); a1=(x23); a2=(0x0001); a3=(0x0010)` | `values` grows |
| 1955 | B22 | `deallocate` | `DeallocSpecTC` (proved), inlined free | `a0=ld (sp+0x0150); a1=ld (sp+0x00b0); a2=(0x0008); a3=(shl x13 0x0004)` | free `values` or `slot_point` |
| 1972 | B22 | `sliceVecE_AsConcatE_Concat` | `ConcatVecEC` (T3) | `a0=(sp+0x0520); a1=(sp+0x03c0)` | `point = [y, x].concat()` |
| 1982 | B22 | `deallocate` | `DeallocSpecTC` (proved), inlined free | `a0=(x20); a1=(x8); a2=(0x0008); a3=(shl x13 0x0004)` | free the old `point` |
| 1996 | B22 | `deallocate` | `DeallocSpecTC` (proved), inlined free | `a0=(x20); a1=(x9); a2=(0x0008); a3=ld (sp+0x01f0)` | free `y` |
| 2008 | B22 | `deallocate` | `DeallocSpecTC` (proved), inlined free | `a0=(x20); a1=ld (sp+0x00e0); a2=(0x0008); a3=(shl x13 0x0004)` | free `x` |
| 2029 | B22 | `deallocate` | `DeallocSpecTC` (proved), inlined free | `a0=ld (sp+0x0150); a1=ld (x8); a2=(0x0008); a3=(shl x13 0x0004)` | free each child (`children[i]`) |
| 2043 | B22 | `deallocate` | `DeallocSpecTC` (proved), inlined free | `a0=ld (sp+0x0150); a1=ld (sp+0x0148); a2=(0x0008); a3=(x10 x13)` | free `children` |
| 2058 | B22 | `deallocate` | `DeallocSpecTC` (proved), inlined free | `a0=ld (sp+0x0150); a1=ld (sp+0x0040); a2=(0x0008); a3=(x10 x13)` | free `equalities` |
| 2090 | B23 | `deallocate` | `DeallocSpecTC` (proved), inlined free | `a0=ld (sp+0x0150); a1=ld (sp+0x02c8); a2=(0x0008); a3=(shl x13 0x0004)` | free weights, Err path |
| 2096 | B23 | `capacityOverflow` | `AbortsH` (proved) | `-` | `32 d` overflow, dead |
| 2133 | B24 | `nextScalars` | `NextScalarsC` (T3) | `a0=(sp+0x03c0); a1=(x9); a2=(0x0002)` | `memory = next_scalars(2)` |
| 2165 | B24 | `duplex` | `DuplexC` (T2) | `a0=(x18)` | `memory_final`: absorb buffer full |
| 2187 | B24 | `nextScalar` | `NextScalarC` (T2) | `a0=(sp+0x03c0); a1=ld (sp+0x0160)` | `bytecode_final` |
| 2228 | B25 | `tryMapNeverShortCircuitCH2be087e3` | `TryMapC` (B1) | `a0=(sp+0x03c0); a1=(0x0000); a2=(0x0001); a3=(sp+0x0520)` | the two memory claims into `0x3c0` |
| 2232 | B25 | `«from»` | `ClaimsFromC` (B1) | `a0=(sp+0x0308); a1=(sp+0x03c0)` | `claims` from the array at `0x3c0` |
| 2241 | B25 | `closure0` | `ClaimC` (B1, `Bus.Claim`) | `a0=(sp+0x03c0); a1=(0x0002); a2=(x18); a3=(x8); a4=(x23); a5=(x9)` | `claim(2, memory_low, memory_final)` |
| 2273 | B25 | `closure0` | `ClaimC` (B1, `Bus.Claim`) | `a0=(sp+0x03c0); a1=(0x0003); a2=(x8); a3=(x24); a4=ld (sp+0x01f0); a5=ld (sp+0x01f8)` | `claim(3, bytecode_low, bytecode_final)` |
| 2296 | B26 | `indexMle` | `IndexMleC` (F1) | `a0=(x8); a1=ld (sp+0x0130)` | `memory_index` |
| 2302 | B26 | `indexMle` | `IndexMleC` (F1) | `a0=(x8); a1=(x24)` | `bytecode_index` |
| 2309 | B26 | `nextScalar` | `NextScalarC` (T2) | `a0=(sp+0x03c0); a1=(x20)` | `bytecode_share` |
| 2328 | B26 | `sumcheck` | `SumcheckC` (T4) | `a0=(sp+0x03c0); a1=(x20); a2=ld (sp+0x03c8); a3=ld (sp+0x03d0); a4=(0x0003); a5=(x11 L.d_c96_2ea9ab91.lo); a6=(0x0004)` | `sumcheck(bytecode_share, 3, [None; 4])`, equalities static |
| 2344 | B26 | `nextScalar` | `NextScalarC` (T2) | `a0=(sp+0x03c0); a1=(x20)` | `bytecode_value` |
| 2364 | B27 | `dropGlueVecColumnClaim` | drop `Vec<ColumnClaim>` (B2) | `a0=(sp+0x0308)` | Err path: drop `claims` |
| 2373 | B27 | `deallocate` | `DeallocSpecTC` (proved), inlined free | `a0=(x8); a1=ld (sp+0x02f8); a2=(0x0008); a3=(shl x13 0x0004)` | free memory, Err path |
| 2385 | B27 | `deallocate` | `DeallocSpecTC` (proved), inlined free | `a0=(x8); a1=(x23); a2=(0x0008); a3=(shl x18 0x0004)` | free `point`, Err path |
| 2397 | B27 | `deallocate` | `DeallocSpecTC` (proved), inlined free | `a0=(x8); a1=ld (sp+0x02e0); a2=(0x0008); a3=(shl x13 0x0004)` | free tree values, Err path |
| 2414 | B27 | `sliceRefSliceE_AsConcatE_Concat` | `ConcatSliceEC` (T3) | `a0=(sp+0x0350); a1=(sp+0x03c0); a2=(0x0002)` | `bytecode_point = [bytecode_low, slot_point].concat()` |
| 2422 | B28 | `eqKernel` | `EqKernelC` (F4) | `a0=(sp+0x03c0); a1=ld (sp+0x00b8); a2=(x9)` | `eq_kernel(slot_point)` |
| 2429 | B28 | `dot` | `DotC` (F1) | `a0=(x9); a1=ld (sp+0x03d0); a2=ld (sp+0x02c8); a3=ld (sp+0x02d0)` | `dot(eq_kernel, weights)` |
| 2433 | B28 | `mul` | `EMulC` (F1) | `a2=(x27); a3=(x25)` | `dot * bytecode_value` |
| 2443 | B28 | `deallocate` | `DeallocSpecTC` (proved), inlined free | `a0=ld (sp+0x0150); a1=(x9); a2=(0x0008); a3=(shl x13 0x0004)` | free the `eq_kernel` vector |
| 2452 | B28 | `bytecode_Evaluate` | `Bytecode::evaluate` (B3) | `a0=(sp+0x03c0); a1=ld (x21 0x0090); a2=ld (sp+0x0358); a3=ld (sp+0x0360)` | `layout.bytecode.evaluate(bytecode_point)` |
| 2468 | B28 | `deallocate` | `DeallocSpecTC` (proved), inlined free | `a0=(x20); a1=(x18); a2=(0x0008); a3=(shl x9 0x0004)` | free `products`, Err path (GkrLayer) |
| 2474 | B28 | `rawVecColumnClaim_GrowOne` | `GrowOneSpecT` (proved) | `a0=(sp+0x0308)` | `claims.push` grows |
| 2479 | B28 | `rawVecColumnClaim_GrowOne` | `GrowOneSpecT` (proved) | `a0=(sp+0x0308)` | `claims.push` grows |
| 2501 | B29 | `deallocate` | `DeallocSpecTC` (proved), inlined free | `a0=(x20); a1=ld (x8); a2=(0x0008); a3=(shl x13 0x0004)` | free each child, Err path |
| 2528 | B29 | `deallocate` | `DeallocSpecTC` (proved), inlined free | `a0=ld (sp+0x0150); a1=(x9); a2=(0x0008); a3=(shl x13 0x0004)` | free the `eq_kernel` vector, Err path (BytecodeShare) |
| 2539 | B29 | `panicFmt` | `AbortsH` (proved) | `a0=(x10 L.d_c34_99686aef.lo); a1=(0x0045)` | transcript squeeze-state assertion, dead |
| 2546 | B29 | `deallocate` | `DeallocSpecTC` (proved), inlined free | `a0=ld (sp+0x0150); a1=(x10); a2=(0x0008); a3=(shl x18 0x0004)` | free a partial `values`, Err path |
| 2558 | B29 | `deallocate` | `DeallocSpecTC` (proved), inlined free | `a0=(x20); a1=(x9); a2=(0x0008); a3=ld (sp+0x01f0)` | free `y`, Err path |
| 2582 | B30 | `deallocate` | `DeallocSpecTC` (proved), inlined free | `a0=(x20); a1=ld (x18); a2=(0x0008); a3=(shl x13 0x0004)` | free each child, Err path |
| 2598 | B30 | `deallocate` | `DeallocSpecTC` (proved), inlined free | `a0=ld (sp+0x0150); a1=(x8); a2=(0x0008); a3=(x10 x13)` | free `children`, Err path |
| 2611 | B30 | `deallocate` | `DeallocSpecTC` (proved), inlined free | `a0=(x8); a1=(x14); a2=(0x0008); a3=(shl x13 0x0004)` | free `x`, Err path |
| 2632 | B30 | `deallocate` | `DeallocSpecTC` (proved), inlined free | `a0=(x8); a1=(x18); a2=(0x0008); a3=(x10 x13)` | free `equalities`, Err path |
| 2644 | B30 | `deallocate` | `DeallocSpecTC` (proved), inlined free | `a0=(x8); a1=ld (sp+0x0120); a2=(0x0008); a3=(shl x13 0x0004)` | free old `point`, Err path |
| 2656 | B30 | `deallocate` | `DeallocSpecTC` (proved), inlined free | `a0=(x8); a1=ld (sp+0x00b0); a2=(0x0008); a3=(shl x13 0x0004)` | free `values` or `slot_point`, Err path |
| 2685 | B31 | `pow` | `EPowC` (F1) | `a0=(0x0002); a1=(0x0000); a2=(xor x10 0xffffffffffffffff)` | `final_pc = gpow(2^log_bytecode - 1)` |
| 2698 | B31 | `closure2` | closure 2 (B2) | `a0=(sp+0x03c0); a1=(sp+0x0368); a2=(0x0001); a3=(0x0000); a4=(0x0001); a5=(0x0000); a6=(0x0001); a7=(0x0000)` | push fingerprints `framework(gpow 0, 1, 1)` |
| 2716 | B31 | `closure2` | closure 2 (B2) | `a0=(sp+0x0520); a1=(sp+0x0368); a2=(x9); a3=(x20); a4=(x24); a5=ld (sp+0x01e8); a6=ld (sp+0x01f0); a7=ld (sp+0x01f8)` | pull fingerprints `framework(final_pc, memory_final, bytecode_final)` |
| 2741 | B31 | `form_AsSpecFromElem_FromElemGlobal` | `from_elem<Form>` (B2) | `a0=(sp+0x0508); a1=(sp+0x0520)` | `vec![Form::default(); 3]` |
| 2747 | B31 | `vecForm_AsSpecFromElem_FromElemGlobal` | `from_elem<Vec<Form>>` (B2) | `a0=(sp+0x03a8); a1=(sp+0x0508); a2=ld (x21 0x0010)` | `forms = vec![row; tables.len()]` |
| 2829 | B32 | `asSpecFromIterNestedEMapH0a73a2e7_FromIter` | `from_iter` closure 3 (B2) | `a0=(sp+0x04d8); a1=(sp+0x0520)` | `framework_selectors` |
| 2840 | B32 | `asSpecFromIterNestedEMapH0a73a2e7_FromIter` | `from_iter` closure 3 (B2) | `a0=(sp+0x04f0); a1=(sp+0x0520)` | `table_selectors` |
| 2851 | B32 | `asSpecFromIterNestedEMapHe708b3b5_FromIter` | `ShiftedC` (B1) | `a0=(sp+0x0508); a1=(sp+0x0520)` | `shifted = fingerprints.map(beta + f)` |
| 2860 | B32 | `dot` | `DotC` (F1) | `a0=ld (sp+0x04e0); a1=ld (sp+0x04e8); a2=ld (sp+0x0510); a3=ld (sp+0x0518)` | `known = dot(framework_selectors, shifted)` |
| 2960 | B33 | `allocateFirstFit` | `AffSpecT` (proved), inlined alloc | `a0=(sp+0x0520); a1=(x27); a2=(0x0008); a3=(0x0028)` | `block_form = constant(side_beta)`, one term, 40 bytes |
| 3003 | B33 | `addScaled` | `AddScaledC` (L1) | `a0=(sp+0x0520); a1=ld (x8 0x0008); a2=ld (x10 0xfffffffffffffff8); a3=ld (x10)` | `block_form.add_scaled(coordinate, side_weights[slot])` |
| 3015 | B33 | `addScaled` | `AddScaledC` (L1) | `a0=(x9 x10); a1=(sp+0x0520); a2=ld (sp+0x01a8); a3=ld (sp+0x01a0)` | `forms[owner][side].add_scaled(&block_form, selector)` |
| 3042 | B34 | `clmul` | `ClmulC` (F1) | `a0=(x20); a1=(x25)` | `padding_weight` loop: a product's halves |
| 3049 | B34 | `clmul` | `ClmulC` (F1) | `a0=(x20); a1=(xor x27 x25)` | `padding_weight` loop: a product's halves |
| 3077 | B34 | `clmul` | `ClmulC` (F1) | `a0=(x20); a1=(x21)` | `padding_weight` loop: a product's halves |
| 3083 | B34 | `clmul` | `ClmulC` (F1) | `a0=(x27); a1=(x23)` | `padding_weight` loop: a product's halves |
| 3089 | B34 | `clmul` | `ClmulC` (F1) | `a0=(xor x20 x27); a1=(xor x21 x23)` | `padding_weight` loop: a product's halves |
| 3166 | B35 | `clmul` | `ClmulC` (F1) | `a0=(x8); a1=(x21)` | `selector * weight` |
| 3172 | B35 | `clmul` | `ClmulC` (F1) | `a0=(x8); a1=(x22)` | `selector * weight` |
| 3201 | B35 | `clmul` | `ClmulC` (F1) | `a0=(x23); a1=(x8)` | `selector * weight` |
| 3208 | B35 | `clmul` | `ClmulC` (F1) | `a0=(x24); a1=(x9)` | `selector * weight` |
| 3214 | B35 | `clmul` | `ClmulC` (F1) | `a0=(xor x24 x23); a1=(xor x9 x8)` | `selector * weight` |
| 3254 | B35 | `form_Evaluate` | `FormEvalC` (B1) | `a0=(sp+0x0520); a1=ld (x19 0x0008); a2=ld (x19 0x0010)` | `block_form.evaluate(padding)` |
| 3260 | B36 | `clmul` | `ClmulC` (F1) | `a0=(x9); a1=(x23)` | `(...) * (evaluate + 1)` |
| 3266 | B36 | `clmul` | `ClmulC` (F1) | `a0=(x20); a1=(x22)` | `(...) * (evaluate + 1)` |
| 3272 | B36 | `clmul` | `ClmulC` (F1) | `a0=(xor x20 x9); a1=(xor x23 x22)` | `(...) * (evaluate + 1)` |
| 3294 | B36 | `deallocate` | `DeallocSpecTC` (proved), inlined free | `a0=(x27); a1=ld (x9); a2=(0x0008); a3=(shl x13 0x0003)` | free a `block_form` monomial (`Vec<usize>`) |
| 3308 | B36 | `deallocate` | `DeallocSpecTC` (proved), inlined free | `a0=(x27); a1=(x23); a2=(0x0008); a3=(x10 x13)` | free `block_form`'s terms |
| 3339 | B37 | `sumChainIntoIterEIntoIterE` | `ESumChainC` (F2) | `a0=(sp+0x0520)` | `E::sum(framework_selectors.chain(table_selectors))`, consumes both |
| 3371 | B37 | `deallocate` | `DeallocSpecTC` (proved), inlined free | `a0=(x27); a1=ld (sp+0x00d0); a2=(0x0008); a3=(shl x13 0x0004)` | free `shifted` |
| 3382 | B37 | `deallocate` | `DeallocSpecTC` (proved), inlined free | `a0=(x27); a1=ld (sp+0x00d8); a2=(0x0008); a3=(shl x13 0x0004)` | free fingerprints |
| 3391 | B37 | `rawVecE_GrowOne` | `GrowOneSpecT` (proved) | `a0=(sp+0x0390)` | `totals.push` grows |
| 3400 | B38 | `dropGlueEnumerateIntoIteHf1b15719` | drop `Enumerate<IntoIter<Side, 3>>` (B2) | `a0=(sp+0x03c0)` | the sides iterator |
| 3435 | B38 | `memcpy` | `MemcpyGH` (T1) | `a0=ld (sp+0x0010); a1=(sp+0x03c0); a2=(0x0078)` | `Ok(BusResult)`, 120 bytes, into the result slot |
| 3444 | B38 | `deallocate` | `DeallocSpecTC` (proved), inlined free | `a0=(x27); a1=ld (sp+0x00b8); a2=(0x0008); a3=(shl x13 0x0004)` | free `slot_point` |
| 3455 | B39 | `deallocate` | `DeallocSpecTC` (proved), inlined free | `a0=(x27); a1=ld (sp+0x02f8); a2=(0x0008); a3=(shl x13 0x0004)` | free memory |
| 3467 | B39 | `deallocate` | `DeallocSpecTC` (proved), inlined free | `a0=(x27); a1=ld (sp+0x0140); a2=(0x0008); a3=(shl x13 0x0004)` | free `point` |
| 3478 | B39 | `deallocate` | `DeallocSpecTC` (proved), inlined free | `a0=ld (sp+0x0150); a1=ld (sp+0x02c8); a2=(0x0008); a3=(shl x13 0x0004)` | free weights |
| 3484 | B39 | `dropGlueBusLayout` | drop `BusLayout` (B2) | `a0=(sp+0x0288)` | count layout |
| 3487 | B39 | `dropGlueBusLayout` | drop `BusLayout` (B2) | `a0=(sp+0x0250)` | pull layout |
| 3490 | B39 | `dropGlueBusLayout` | drop `BusLayout` (B2) | `a0=(sp+0x0218)` | push layout |
| 3496 | B40 | `sliceIndexFail` | `AbortsH` (T1 stub) | `a0=(0x0000)` | index or slice out of bounds |
| 3503 | B40 | `panicFmt` | `AbortsH` (proved) | `a0=(x10 L.d_c34_99686aef_1.lo); a1=(0x0045)` |  |
| 3519 | B40 | `deallocate` | `DeallocSpecTC` (proved), inlined free | `a0=ld (sp+0x0150); a1=ld (sp+0x0358); a2=(0x0008); a3=(shl x13 0x0004)` | free `bytecode_point`, Err path |
| 3533 | B40 | `deallocate` | `DeallocSpecTC` (proved), inlined free | `a0=(x8); a1=ld (sp+0x00b8); a2=(0x0008); a3=(shl x13 0x0004)` | free `slot_point`, Err path |
| 3543 | B41 | `sliceIndexFail` | `AbortsH` (T1 stub) | `a0=(0x0000); a1=ld (sp+0x0130)` | index or slice out of bounds |
| 3548 | B41 | `sliceIndexFail` | `AbortsH` (T1 stub) | `a0=(0x0000)` | index or slice out of bounds |
| 3555 | B41 | `panicFmt` | `AbortsH` (proved) | `a0=(x10 L.d_c34_99686aef_2.lo); a1=(0x0045)` |  |
| 3561 | B41 | `panicBoundsCheck` | `AbortsH` (T1 stub) | `a0=ld (sp+0x0120); a1=(x10); a2=(x12 L.d_c24_4b16938d.lo)` | index or slice out of bounds |
| 3563 | B41 | `halt` | `HaltH` (proved) | `-` | an inlined allocation failed |
| 3568 | B42 | `panicBoundsCheck` | `AbortsH` (T1 stub) | `a1=(0x0004); a2=(x12 L.d_c24_c749c741.lo)` | index or slice out of bounds |
| 3573 | B42 | `panicBoundsCheck` | `AbortsH` (T1 stub) | `a0=(x24); a2=(x12 L.d_c24_c7afad67.lo)` | index or slice out of bounds |
| 3578 | B42 | `panicBoundsCheck` | `AbortsH` (T1 stub) | `a1=ld (sp+0x0160); a2=(x12 L.d_c24_82d15eff.lo)` | index or slice out of bounds |
| 3584 | B42 | `panicBoundsCheck` | `AbortsH` (T1 stub) | `a0=(x13); a1=ld (sp+0x0130); a2=(x12 L.d_c24_c004e0d3.lo)` | index or slice out of bounds |
| 3589 | B42 | `panicBoundsCheck` | `AbortsH` (T1 stub) | `a1=(0x0004); a2=(x12 L.d_c24_c749c741_1.lo)` | index or slice out of bounds |
| 3594 | B42 | `panicBoundsCheck` | `AbortsH` (T1 stub) | `a1=(0x0004); a2=(x12 L.d_c24_c749c741_2.lo)` | index or slice out of bounds |
| 3600 | B42 | `panicBoundsCheck` | `AbortsH` (T1 stub) | `a0=ld (sp+0x00f0); a1=(x10); a2=(x12 L.d_c24_132ae2fc.lo)` | index or slice out of bounds |

## 8. Findings for the contracts

1. **Wave B1's call sites meet the drafted preconditions.** Closure 0 (2241, 2273): the slot is `sp + 0x3c0` on this (the caller's) stack; the point is `point`'s buffer (`0x120`) with length `log_memory` or `log_bytecode`, both checked at most `point.len` (2121, 2126), so a nonempty point lies in `point`'s live block, and an empty one may have the dangling pointer 8 (depth 0). `try_map` (2228): the out array `sp + 0x3c0` (96 bytes) on the caller's stack, columns `0`, `1`, the closure's captures at `sp + 0x520`: word 1 `point`'s pointer, word 2 `log_memory`, word 3 the address of `memory`'s header (`sp + 0x2f0`, on the caller's stack; its buffer a live block holding two `E` from `next_scalars(2)`, so `memory[column]` never panics here); word 0 is `sp + 0x567`, which closure 1 does not read. `From` (2232): out `sp + 0x308`, the array `sp + 0x3c0`, both on the caller's stack, each claim owning its point's block. Closure 5's `from_iter` (2851): iterator at `sp + 0x520` = `(start, end, &beta)` with `beta` at `sp + 0x4c8` (caller's stack); the slice is the side's fingerprints, a live block from closure 2 for push and pull, and for count `vec![]`: an empty slice with the dangling pointer 8, which the contract must allow. `Form::evaluate` (3254): the form `block_form` at `sp + 0x520` (header on the caller's stack, its terms a live block, monomials live blocks or empty), the column `layout.tables[owner].padding` (a `Vec<E>` in the layout's heap).
2. **Inlined transcript steps.** `sample` (sixteen in R3, R4, R7, R10), `samples`, and two `next_scalar`s (R5, R15's `memory_final`) are inlined: their proof is not `SampleC`'s or `NextScalarC`'s but a lemma on the inlined code over `TranscriptAtH` (T's `Shared/Repr/Transcript.lean`), which must expose the squeeze cache (`0x0` to `0x10`), the absorb buffer and its count (`0xe0`, `0x140`), the stream (`0x148`, `0x150`) and `checked` (`0x160`). The zero-bit grinds of `gkrStepRust` (`grindingBitsRust (3 - 1)`, `grindingBitsRust (step << last)`) are compiled out: B4 needs `TM.grindCheck 0` to be the identity on the transcript, or the Model's step to be read with it removed.
3. **Panics the Model does not have.** The code panics where `verifyBusBalanceRust` reads with `getD` or `take`: `memory[column]` (in `try_map`), `side_weights[slot]` (3556), `forms[owner]` (3574), `forms[owner][side]` (3569), `tables[owner]` (3579), `point[..log_rows]` (3492), `tree_values[side]` (3595), `point[..log_memory]` and `point[..log_bytecode]` (3538, 3544), and `Form::evaluate`'s `column[index]`. B4's contract must take each as `Fail` (exact stop) or exclude it in `Pre` from the layout's shape (`build_layout`'s: every block's owner below `tables.len`, coordinates at most `2^BUS_BITS`, `log_rows` at most the depth, monomial indices below the owner's width), and the same holds of `FormEvalC`'s `Fail` (an index at or above `column.len`). One more panic can be excluded by `Pre` only (review of wave B2's statements, R1-5): `eq_above`'s `&point[variables..]` in closure 3 (`SelectorsC`'s `Pre` asks every placement's `variables` at most the point's length, and `SelectorsC` is a `ContractTH`, so outside its `Pre` it says nothing). `verify_bus_balance` calls it on the push, pull and count layouts with `point` of the push depth, so its own `Pre` must imply that every framework size and every pull and count block's `log_rows` is at most the push depth (true of `build_layout`'s layouts: every table has a push block of the same `log_rows`, and the framework sizes are shared); likewise for every other callee whose `Pre` excludes a panic.
4. **`Bytecode::evaluate`, `table_sumcheck`.** `Bytecode::evaluate` is called with `layout.bytecode` (`layout + 0x90`), `bytecode_point`'s pointer and length, its result slot `sp + 0x3c0`; `E::mul` (2433) is called, not inlined, here, while the GKR's and the padding rows' products are inlined.
5. **Static data.** `sumcheck` at 2328 passes the equalities `&[None; 4]` from a static table (`d_c96_2ea9ab91`), so `SumcheckC`'s `Pre` must allow a read-only slice outside the heap and the stack.

## 9. Contract and cut predicates (wave B2)

The contract `VerifyBusBalanceC` (`ProofF/Bus/VerifyBusBalance/Defs.lean`) and the cut predicates (`Cut.lean`) are written and fuzzed: `contracts/bus_b2_cuts.py` holds their Python twins, driven by `capture_b2_cuts.py` (`--contracts vbb`, `--cut vbb-all`) on the fixtures and by `fuzz_b2_cuts.py` on constructed states, over `vbb_model.py`'s port of `verifyBusBalanceRust`. Each twin checks the Lean structure's fields one by one, by name and in order (`Fr`, `GkrSlots`, `ErrCommon` flattened; a Python check may cover a field whose Lean statement has several leaves, such as `words`, `heap`, `consts`).

The statement review of `3561573e28` (`campaign/faithful/review-wb2-vbb.md`) is applied to the front (round R1): `VW`'s stack clause is the whole frame below the entry's `sp` and every cut carries `Saved` (the 13 callee-saved words) and the proof's address (`Fr`, C1); the live registers and slots the review lists are fields (M1: `LayoutRegs`, `alloc`, `GkrConsts`, the pull and count words, `count` at `Gkr0`); every state cut states its live set up to order, the three `BusLayout`s (`BusLayoutAtH`, `BusLayoutPost`'s shape), aligned buffers, `cap = 0` only for an empty vector, and a budget against the entry's `τ0` (`HeapAt`, M2); the front's `Err` exits have cuts (M3); the `Post` pins the claims' capacity to `4` (M4); `VbbNoFailObligation` and `VbbPreObligation` are stated in `Bus/Obligations/Defs.lean` (M5); `memory.length < 2` follows the two `next_scalar`s in `Fail` (m1); the twin's post checks the proof's blocks (m2). The capture needs no change for C1: its untracked window is the stack below the top frame's `sp`, and with `VW` covering the whole stack below the entry's `sp` no write there can fail `frame`; the twin checks the saved words at every cut.

The review's round R2 is applied too: `ErrG` and `ErrL` keep `ALLOC + 8` at `sp + 0x150` and, at 2603 and 2482, the first child's buffer in `x14` (R2-1); the front's interior has cuts (R2-2, the rows from `Smp` to `Vals` below); `GInv`'s budget is additive (R2-3); `vbbPSplit` is a theorem, `gkrTop l ≤ vbbP l bc` (R2-4); `VbbPreObligation` states `0 < busDepth l` (the depth-0 path, 645 to 2097, is dead under it) and `|tables| = 6` (R2-5).

Round R3: a layer's cuts charge what the layer has used so far, `LHeap`'s `spent` (`layerSpent L |pt| k`, the first `k` of `layerParts`, `layerP`'s summands in allocation order, `layerParts_sum`): `Sc` 2, `Ch1` 3, `Chk` 6, `Prod` and `Prods` 7, `Ys` 8, `Vals` 12 (R3-1; round R4 put the first child's growth, 775, before the children's `Vec`, 854, which follows `Ch1` at 851: R4-1). The interior cuts state every word their parts read (R3-2): `LSlots` the layer's parity at `sp + 0x78`; `Sc` `x`'s pointer in `x16` and its capacity at `sp + 0xa8`, `2^step` in `x23`, `2^64 - 1` in `x24`; `Ch1` the count `1` in `x8`, `2^step` in `x9`, the collected capacity in `x18`, `0` in `x19`, `2^64 - 1` in `x22`, the combiner's low limb in `x23`; `Chk` `3` in `x22`, the low limb in `x23`, `2^64 - 1` in `x24`; `Prod` the cursor `x12` into child `j` at scalar `k`, the end at `sp + 0x180`, `j` and `16 j` at `sp + 0x140`, `0x138`, and `ProdMasks` (the four carry-less masks in `x23`, `x22`, `x19`, `x8` and at `sp + 0x1e0`, `0x1e8`, `0x1f8`, `0x1f0`; `x20`, `x25` the words at `sp + 0x1d0`, `0x1d8`; `0xff0000` in `x21`); `Ys` `3` in `x22`; `Vals` the old point's buffer in `x8`, `x`'s in `x12`, `72` at `sp + 0x1e8`, `16 step` at `sp + 0x1f0`. `next_scalars`' `Err` word 1, tested at 829 and 921 against `2^64 - 1`, is `StreamExhausted` (`2`) by T's strengthened contract (`853e04f953`), copied as `NextScalarsC'` into `Bus/Pending.lean` until faithful has it, so both tests take the `Err` exit; `ErrL` states the word in `x19` at 2482 (2603 also joins the `GkrLayer` exit, whose word differs) (R3-3). `VerifyBusBalancePre` has `0 < busDepth l` (R3-4): `walk` holds `LayoutAtH` for the layout `build_layout` returned, so `VbbPreObligation` at that layout gives it with the other depth conjuncts (the route: `logMemory ≤ depth`, since `stackOffsetsRust`'s depth is at least each stacked size and `logMemory` is one of the framework's, and `1 ≤ logMemory`, `buildLayoutRust`'s first check); `|tables| = 6` is no longer an obligation but the lemmas `tablesRust_length` and `buildLayoutRust_tables` (`Obligations/Defs.lean`). `Smp 1` cuts 284, the first sample taken from the cache (R3-5).

**Allocation-order check** (`contract-fuzz/vbb_allocs.py`, output `run_vbb_allocs.log`). The fuzz cannot see a budget that over-charges (the twins compare it with the actual top), so this walks the template from each layer cut to the next ones, tracking the registers and frame slots that hold constants or `sp + c` (from the cut's stated constants), and checks that every path allocates exactly the parts between the two cuts' prefixes of `layerParts`. The edges a callee's post excludes are listed with the conjuncts that exclude them (table below, printed beside each exclusion); a path may skip a part its target charges (`over`: the equalities when the point is empty, the products on the unchecked path, `eq_kernel` and `evaluate` when the bytecode check is skipped), which only weakens the target. The `Vec` grows at 912 and 1928 are on no path. After the GKR the walk runs from `GkrOut` (2071, `gkrTop`, the first four of `vbbParts`) through `Chkd` against `spentTo`'s prefixes (`Mem` 4, `Fin` 5, `Cl` 10, `Bs` 11, `Bp` 12, `Chkd` 14, `SInv 0` 17), with the frame facts a callee's post gives (`AFTER`: the claims' length and capacity after 2232, the capacity at least 4 after a grow). The loops' budgets depend on the data (`sideP`, `blocksP`), so there each edge's allocations are checked against the kinds its target charges beyond its source: `SInv k` to `BInv 0` the selectors and `shifted`; `BInv j` to `Pw j` the block's form, its `add_scaled`s (one per coordinate) and the one into `forms[owner][side]`; `Pw j` to `BInv (j+1)` or `BOut` nothing; `BOut k` (or `SInv k` with no block) to `SInv (k+1)` or `SOut` the totals' growth, which `BOut`'s budget leaves out; `SOut` to `OkOut` nothing. Every walk converges and no path allocates outside its target's charge.

| excluded edge | why | the conjunct |
| --- | --- | --- |
| 785, 797, 810, 882 to the next label (the arm testing word 0 against `2^64 - 2`) | word 0 of `next_scalars`' result is never `2^64 - 2` | `NextScalarsC` (`Shared/Contracts/Transcript.lean`), post, `some` arm: `m'.getMem (regs .x10 + Vec.cap) = collectCap n` (`Vec.cap = 0`, at most 4); `none` arm: `ResultVecEAt m' (regs .x10) none []`, word 0 `ResultVecE.Err.tag = 2^64 - 1` |
| 829 to 831, 921 to 923 | word 1 on `Err` is not `2^64 - 1` | `NextScalarsC`, post, `none` arm: `m'.getMem (regs .x10 + ResultVecE.Err.f0) = VerifierError.StreamExhausted.tag` (`2`; review R3-3) |
| 1863 to 1864, 1908 to 1932 (to the `Err` exits 2540, 2551) | `multilinear_eval` returns `Ok` | `MlCall.mle_len` (`mle.length = 2 ^ pt.length`), with F4's `MultilinearEvalEC`, whose `Err` arm needs `|evals| ≠ 2^|point|`: owed until F's `MultilinearEvalEC` merges into this branch |
| 2245 to 2246 (no grow at the first `push`) | the claims' capacity is 2 after `From` | `ClaimsFromPost` (`Bus/ClaimsFrom/Defs.lean`): `ColumnClaimsAtH m' (regs .x10) [c0, c1] (bf :: (b0 ++ b1))` gives the length 2, `m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = 2#64` the capacity (`45392969d4`) |
| 2274 to 2477 (a second grow) | the capacity is at least 4 after the first | `GrowOneSpecT` (`Alloc/Hyps.lean`): the new capacity `max (2 * hdrCap regs m) 4` |

**Liveness check** (L's `contract-fuzz/liveness.py` at `2b1e526d1e`, in `--cuts` mode; options `contract-fuzz/vbb_liveness.args`, dead-on-purpose table `vbb_liveness.dead`, cut list `vbb_liveness.cuts`; output `run_liveness_vbb.log`, 51 cuts, 0 gaps; review of round 5's re-check, which retired B's own `vbb_liveness.py`). At each cut label it computes from the template the registers live there and the frame slots loaded before their next store, following frame pointers (`--frame`): a load or store through a register or slot holding `sp + c`, the side records read through `sp + 0x3d0 + 80 side` (`--index 0x3d0:0xf0`), and what a callee reads through a frame-pointer argument (`--arg` per callee and argument, `--obj` per object; `--out` for a result the callee writes first, fallible ones included). Then it checks that the cut's Lean structure, through the definitions it names, mentions each: a register `regs .xN`, a slot `getMem (spOf R0 + c)`, or a word a structural predicate covers (`--span`: `BusLayoutAtH` 7 words, `LayoutsAt` the three layouts, `ColumnClaimsAtH`, `FormAtH`, `FormsAtH`, `FormVecsAtH`, `BusResultAtH` 3). Narrower rows than the callee's general reads: `sp + 0x567`, word 0 of `try_map`'s captures, which its inlined closure 1 never loads (`--obj 0x567:0`); `drop<Enumerate<IntoIter<Side, 3>>>`, called only at 3400 where the iterator is empty (`SOut`'s `iter_end` and the store of 3 at 3396), reads `alive.start` and `alive.end` only (`--arg …:0:16`); `bus_layout`'s framework sizes are 24 bytes. Each call site's arguments come from section 7's table (`--site-args`); `verify_bus_balance` returns through its slot, so `a0`, `a1` are not read at `ret` (`--ret`). The dead table lists, with reasons: the return address (stored at entry); the `Err` payload words (`VerifyBusBalancePost` states only the tag); the auxiliary call-site cuts' words other than their arguments (no part starts at or right after them; `MlCall`'s `x11`, `x13` are unpinned on purpose, part B21 takes the slices from `Ys`); and the side records at `SInv`, `BInv`, `AsForm`, `Pw`, `EvCall`, `BOut`, which `RecordsAt` states for the sides still to come through `RecordAt`'s `let`-bound address (which the tool does not resolve; read by hand), the earlier sides' records being dead. What the tool does not mechanize: the failure paths of fallible callees, whose result slots `--out` treats as written (B's earlier tool followed each and found every unstated word reaching only the `Err` payload, `a0`, `a1` or a dead exit, at this template); and the empty buffers' dangling pointers at `Smp` 269 and `ErrL`, whose nonempty case the second-layer truncation patches `trunc-gkr-children-l1`, `trunc-gkr-children-2-l1` reach at `ErrL` 2482 and 2603, while 269 and 2461 are reached only in the `small` patch (no tables, point empty): there the pointers were checked by reading the Lean (`BusLayoutAtH`'s and `layerErrRest`'s owned-block lists pin a nonempty buffer's pointer).

**`AsForm.pre`'s `own`** (round 5, minor): `pre : ∃ own τ, AddScaledPre …` is provable as stated, since `AddScaledPre` ties `own` by `FormAtH m (regs .x10) f own` and `FormsAt` gives the same form at the same address; the part after `add_scaled` (B34) needs the lemma that `FormAtH`'s blocks are determined by memory, to identify `own` inside `bfm` and rebuild `Pw`'s `perm` and `FormsAt`.

**`OUT` callees' posts** (the out-kill rule needs the killed words stated on every return): `BusLayout`, `ClaimsFrom`, `Claim`, `FromElemForm`, `FromElemForms`, `Selectors`, `Shifted`, `EqKernelC` (`EqKernelPost`: `EVecAtH m' (regs .x10) ..`), `ConcatVecEC` and `ConcatSliceEC` (`FreshEVec live regs m' live' ..`) are total (`ContractTH`) and state the whole result header; `TryMapC` and `FrameworkC` are `ContractXTH`, whose failing return is a stop, and state the result on every return. `FromElemFormC` (2741, no `a2`) reads only `x2`, `x10`, `x11`.

**Kept apart for `BoolVerdict`** (WFcommon rule 18): every cut's allocator invariant is its own field (`HeapAt.allocator`, `GInv.allocator`, `LHeap.allocator`, `BInv`, `AsForm`, `Pw`, `EvCall`'s `allocator`: `∃ τ, HeapPre env.alloc live [] τ m`), apart from the top's bound (`HeapAt.budget` and each `budget` field), so the `Ok` side and memory safety can be stated without the budget. The `Ok` cuts' `model` fields are `Ok` runs; `ErrCommon.model` (every `Err` cut) is `run t = none ∧ ¬ VerifyBusBalanceFail l bc t`, its `¬ Fail` a conjunct of its own. The cuts from `Mem` to `OkOut` state the layouts (`layouts : LayoutsAt l (spOf R0) m bL`, review R5-1), and `SOut` the records' iterator's end (`iter_end`, `sp + 0x3c8 = 3`, R5-2). `spentTo_four` (`spentTo l bc 4 = gkrTop l`) and `spentTo_twenty` (`spentTo l bc 20 ≤ vbbP l bc`) sit beside `vbbPSplit`.

**`OkOut`'s claims capacity and `¬ Fail`** (cut amendment, `wb2-defence.md`): `OkOut` carries `claims_cap` (the result's claims capacity, `4`, from `Rest.claims` at `SOut` and the result's copy) and `no_fail : ¬ VerifyBusBalanceFail l bc t`. `FailSplit.lean`'s `vbbFail_split` splits `Fail`, after `chkdRun` and both fingerprints, into `EarlyFail` (the point's slices, `memory`'s length, `Bytecode::evaluate`) and `SideFailAt` per side, `sideFail` into `SideHeadFail`, `BlockFail` per block and `tree_values[side]`. The cuts carry the negations of the pieces checked so far, each its own field after `model`: `Fin` `pt_mem`, `pt_bc`; `Cl`, `Bs`, `Bp` also `mem_len`; `Chkd` also `eval`; `SInv` and `SOut` `early` and `sides_ok` (the sides before, `List.range k`); `BInv` and `BOut` also `blocks_ok` (the side's blocks before, `take j` or `take n`); `AsForm` also `blk_owner`, `blk_side`, `blk_coords` (block `b`'s checks at 2937, 2944, 2996); `Pw` and `EvCall` also `blk_table`, `blk_rows` (3018, 3021).

The field count is the structure's fields with `Fr`, `GkrSlots`, `LSlots`, `LHeap`, `ErrCommon`, and after the GKR `PostHd`, `Kept`, `FinAt`, `ShareAt`, `SideHd`, `LoopAt`, `Rest` and `FormsAt` flattened, which is also the twin's check count: one Python check per Lean field, by the same name and in the same order.

| cut | label(s) | kind | fields = Python checks | reached: fixtures (seed 9901), constructed |
| --- | --- | --- | --- | --- |
| `Grd` | 71 | interior | 16 | 23, 24 |
| `Smp k` | 269, 284, 380, 476 (`k = 0, 1, 7, 13`) | interior | 20 | 0, 23, 23, 23; 1, 24, 24, 24 |
| `Wts` | 534 | interior | 18 | 23, 24 |
| `Gkr0` | 619 | interior | 22 | 23, 22 |
| `GInv` | 686 | interior | 30 | 171, 125 |
| `Sc` | 766 | interior | 33 | 171, 124 |
| `Ch1` | 851 | interior | 34 | 171, 123 |
| `Chk` | 937 | interior | 33 | 171, 122 |
| `Prod j k` | 1013 | interior | 36 | 2028, 1368 |
| `Prods` | 1778 | interior | 33 | 171, 115 |
| `Ys` | 1843 | interior | 32 | 171, 120 |
| `MlCall` | 1857, 1903 | auxiliary | 9 | 171 and 342, 120 and 240 |
| `Vals` | 1946 | interior | 33 | 171, 120 |
| `GkrOut` | 2071 | interior | 26 | 23, 17 |
| `ErrOut` | 186 | interior | 10 | 1, 1 |
| `ErrG` | 2078 | interior | 11 | 0, 7 |
| `ErrG2` | 2083 | interior | 11 | 0, 16 |
| `ErrL` | 2355, 2461, 2482, 2603 | interior | 13 | 0, 1 at 2355, 2 at 2461, 1 at 2482, 4 at 2603 |
| `Mem` | 2121 | interior | 23 | 23, 17 |
| `Fin` | 2208 | interior | 25 | 23, 14 |
| `Cl` | 2293 | interior | 28 | 23, 14 |
| `Bs` | 2403 | interior | 35 | 23, 11 |
| `Bp` | 2415 | interior | 36 | 23, 11 |
| `Chkd` | 2668 | interior | 33 | 23, 8 |
| `SInv k` | 2797 | interior | 27 | 69, 19 |
| `BInv j` | 2930 | interior | 41 | 3381, 701 |
| `Pw` | 3156 | interior | 50 | 3381, 697 |
| `BOut` | 3313 | interior | 38 | 69, 14 |
| `SOut` | 3395 | interior | 25 | 23, 3 |
| `OkOut` | 3448 | interior | 13 | 23, 3 |
| `TryMapCall` | 2228 | auxiliary | 11 | 23, 14 |
| `ClaimCall` | 2241, 2273 | auxiliary | 10 | 23 and 23, 14 and 14 |
| `ScCall` | 2328 | auxiliary | 15 | 23, 13 |
| `EvalCall` | 2452 | auxiliary | 9 | 23, 9 |
| `FwCall` | 2698, 2716 | auxiliary | 10 | 23 and 23, 8 and 8 |
| `FormsCall` | 2747 | auxiliary | 8 | 23, 8 |
| `SelCall` | 2829, 2840 | auxiliary | 9 | 69 and 69, 19 and 19 |
| `ShCall` | 2851 | auxiliary | 9 | 69, 19 |
| `AsCoord` | 3003 | auxiliary | 8 | 13639, 3151 |
| `AsForm` | 3014 | boundary | 50 | 3381, 697 |
| `EvCall` | 3253 | boundary | 50 | 3381, 697 |

`Smp 0` (269) needs the bus grind to leave no ground challenge, which no fixture's does; the constructed `small` reaches it. The layer cuts keep `GInv`'s budget raised by the layer's charges so far (`τ + gkrP L |pt| ≤ τ0 + gkrTop l + layerSpent L |pt| k`). The entries of B15 to B19, inside the product at 1013, have no cut and are open (section 5).

**Dead `Err` exits 2540 and 2551.** Both are reached only from the layer's `multilinear_eval` calls (1857, then 1903 for the other two children) when the call returns `Err`: 1863 and 1866 test the first call's result, 1908, 1935 and 1945 the loop's. `multilinear_eval(mle, point)` returns `Err` only when `mle.len() != 1 << point.len()`. At both calls `mle` is a child, `next_scalars(1 << step)` (`ChildrenAt`: `2 ^ step` scalars each), and `point` is `y`, `samples(step)` (`Ys.y`: `step` of them), so `MlCall.mle_len` (`|mle| = 2 ^ |pt|`) holds and neither exit is taken.

**Constructed states** (`fuzz_b2_cuts.py` on `fibonacci-rate4`, `run_fuzz_b2_cuts_fibonacci.log`): each patches the call's entry state before the contract's `Pre`, and every run holds the contract (`Pre`, post or exact stop) and every cut it reaches.

- `ground` (a ground challenge waiting, depth 14): `grindFail`, the run stops with `a0 = 2` in `grind_check`; with `vbb-stop-loose` the stop fails (`run_fuzz_b2_cuts_mutation_vbb-stop-loose.log`).
- `ground-empty` (the same, the stream exhausted): `Err` at 186, no stop. `ground-small` (no blocks, both logs 1, depth 2): no grind, the ground challenge is the first weight; `Err` in the GKR (`GkrLayer`, 2461, 2603, 2078, 2083).
- `owner-push`, `owner-pull`, `owner-count` (a block's owner at `|tables|`): the stop at 3574 (`forms[owner]`) on each side. `count-coords` (a count block and a push block of two coordinates swap their coordinates): the stop at 3556 (`side_weights[slot]`). `monomial` (a coordinate's index at its table's padding length): the stop in `Form::evaluate`.
- `unchecked` (`checked = false`): the replay, to `Ok`.
- `trunc-*` (the stream cut at `shared`, `count`, a layer's sumcheck, its first and second child, `memory`, `memory_final`, `bytecode_final`, the share, the bytecode sumcheck, `bytecode_value`), `flip-bv` (`BytecodeShare`), `bytecode-word` (`BytecodeValue`), `bytecode-len` (`evaluate`'s size `Err`): every `Err` exit but `BusCountZero`.
- `small` (as `ground-small` with no ground challenge): the weights' first sample duplexes (`Smp 0`, 269), then the same GKR `Err`. `one-row` (a push block made one row, the depth unchanged): `padding_weight`'s loop is skipped (3153) and `Pw` holds on the skip path.
- Mutations caught: `vbb-pre-tight` (the `Pre` twin), `vbb-stop-loose` (the stop), `cut-err` (`ErrOut`), `cut-errl` (`ErrL`, at 2355 and 2603 among others), `cut-saved` (`Saved`, at every cut it reaches), `cut-smp`, `cut-lsc`, `cut-ch`, `cut-chk` (caught at `Chk` and every later layer cut, which keep the children), `cut-prod`, `cut-prods`, `cut-ys`, `cut-vals`, `cut-cursor` (`Prod`'s cursor, R3-2), `cut-stream` (`ErrL`'s error word at 2482, R3-3), `cut-pw`, `cut-asf` (`AsForm`'s partial total) and `cut-evw` (`EvCall`'s weight), with the earlier `cut-<family>` and `vbb-post-off`.

**Unreached, and why**: `BusCountZero` (2115) needs a GKR that verifies with `count = 0`, a forged proof; `tables[owner]` (3579) is shadowed by `forms[owner]` (`|forms| = |tables|`); `forms[owner][side]`, `tree_values[side]`, `point[..log_rows]`, `point[..log_memory]` and `point[..log_bytecode]` are excluded by `Pre` or the Model's shapes (`Defs.lean`'s docstring); a push block of 17 coordinates needs a fresh heap buffer under `Pre` (the count side's case reaches the same panic); labels 2540 and 2551 (the layer's `multilinear_eval` `Err`) are dead, as argued above; no `Room` (the heap's top within `vbbP` of its end) needs a heap-shaping harness the capture does not have; `nextScalarFail`, `nextScalarsFail` and `sumcheckFail` after the first `sample` are dead (it clears the ground challenge).

**Open** (for the proofs, or a later wave):

- `vbbP_le` at the allowance, which needs `main`'s `k ≤ 23` (`LayoutBounds` alone gives `logBytecode ≤ 30`, and `evaluateP` then exceeds `cB`), review M6;
- `blockBuildP`'s independence of the weights (`add_scaled`'s monomials, lengths and `monoCost` do not depend on the weight; no zero term is dropped), review M6;
- a forms predicate exposing the terms' capacities (`FormVecsAtH` hides what `blocksP` tracks in `fc.2`), for the side cuts, review M6;
- `VbbNoFailObligation`, `VbbPreObligation` (track E, at `walk`'s call);
- the entries of B15 to B19 inside the product at 1013 (no cut: composed with `Prod j k`'s part or given register predicates by the proof);
- `0 < busDepth l` is `VbbPreObligation`'s (not proved from `LayoutBounds`: the depth needs `stackOffsetsRust` under a sum bound);
- `NextScalarsC'` (`Bus/Pending.lean`) re-pointed at T's `NextScalarsC`: done at the merge of faithful `514f87070c`, the copy deleted;
- `MultilinearEvalEC` (F4) for the excluded edges 1863 and 1908, owed until it merges; `NextScalarsC` is at the image (`Transcript.NextScalars.total_image`), so the three exclusions resting on it rest on a proved contract;
- `Prod` and `Prods` keep their slots in `memSlots` (a definition, not a structure): the name check (`cmp.py`) compares them at the structure's level only, so their slots are checked by count (the Lean field count equals the twin's check count), not name by name.

**`Err` words, for the parts (review of `4a03285028`, accepted).** Two edges into an `Err` cut with a `word` field must be refuted, not proved: 2077 to 2078 (from `GkrOut`'s path, `x16` the point's buffer; dead since `sp + 0xc0`, the point's length, would have to be `2^64 - 1`, which 2076 tests) and 936 to 2603 (`ErrL` at 2603, where `sp + 0x148` holds the children vector's pointer, not an error word; dead since the children vector's capacity in `x11`, which 935 tests against `2^64 - 1`, is 4 or a grown one, from 857 and the reserve's post). The review (`review-wb2-r5-recheck.md`, addendum) traces every other entry to a discriminant below 31. The callees' words enter as named hypotheses until their contracts carry `ErrWordOk`: `GrindCheckC`, `SumcheckC` (track T is adding both), `NextScalarC` (singular; the coordinator has told T), the GKR layer's, `evaluate`'s (`EvaluateC` carries it from `4a03285028`) and `dot`'s; `NextScalarsC` pins `StreamExhausted`, which implies it.

**Capacity pins owed by T (coordinator's decisions after the cut sweep).** `Sc`'s and `ShareAt`'s point capacity (`SumcheckC`'s `Ok` arm) and `BpAt`'s `bytecode_point` capacity (`ConcatSliceEC`'s post) are pinned in the cuts but given by neither callee's frozen post (only `EVecAtH`, capacity at least the length). T adds both pins in one change. Until it is merged, `b10` (and the part entering `ShareAt` after 2328) and the part reaching `Bp` after 2414 (B27) take the pin as a named premise; each is discharged in one line after the merge.
