# Map: `verifier::keccak::verify_layer` on the faithful image (wave K1, for K2)

The template is `Rv64mc/GenF/Tmpl/Verifier/Keccak/VerifyLayer.lean` (1,850 instructions, `GenF.Idx.Verifier.Keccak.VerifyLayer`, `out/genF.elf` sha256 `8174ecc2...`), the Rust `guest/verifier/src/keccak.rs` (`fn verify_layer`, with `instance_weights` and `Transcript::sample`'s first call inlined), the Model `Model.verifyLayerRust` (`Rv64mc/Model/KeccakGkr.lean`) and its pieces `projectedRust`, `iotaRust`, `instancePowersRust`, `instanceWeightsRust`, `atLocalRust`, `nextWeightsRust`, `linearTransposeRust`. Label `N` is `Llabel N` and pc `2N`. The annotated listing is `scratchpad/run-wk1/maps/vl.t` (`ann.py`, `tidy.py`), the live-register counts `scratchpad/run-wk1/maps/live.py`. Nothing here was run through `capture.py --cut`.

## 0. What differs from the plan and from the legacy proof

- **`instance_weights` is inlined here** (labels 575 to 1184, about 610 instructions: the 24 powers by an `E` product loop with three `clmul` calls each, then the 16 embeddings by a branch-free loop over the bits), not in `open` as `waves.md` 3.5 says.
- **`KeccakShape::segments` is inlined** (labels 317 to 341 and 1737 to 1745), and so are four `E` products whose `clmul`s are calls (12 `clmul` sites): `functional * product[c]` (245 to 257), `weight * E::sum(...)` in `iota` (365 to 377), `iota * E::sum(mu)` (474 to 486), `powers[b - 1] * s` (632 to 644). The five other products call `E::mul` (1416, 1433, 1439, 1627, 1633).
- **`depth ≤ 24` is needed in the contract**, as for `open`: the inlined `segments()` gives `1` for every `depth > 12`, including `depth > 24` where `Model.KeccakShape.segments` is `0`. rustc used that `verify_keccak`, the only caller, indexes `eq_kernel(&segment)[segments() - 1]` first.
- **The projected value's 16 mask tests are unrolled diamonds** (labels 74 to 233): each `RMFE_PROJECT[i] >> c & 1` is a branch on the symbolic `c`, so one iteration has `2^15` paths (the `c = 0` split and 14 diamonds). The executor must stop at every join (section 5's `V-P` lemmas); a part across two diamonds without a cut between them doubles its paths.
- **`mu` must have 16 elements and `weights` at least 64**: the code bounds-checks `mu[i]` for `i < 16` (labels 39, 84 to 228, panics 1769 to 1811) and `weights[z]` for `z < 64` (452, panic 1751). `Model.KeccakSized` says only `weights.length = 1600` and `point.length = logSteps - 4 + 1`; the contract also needs `mu.length = 16` (true of every claim `verify_keccak` builds: `eq_kernel(&instance[..4])`, then `instance_weights`).
- The second `grind_check` (`grinding_bits(2) = 0`) is gone (its `bits == 0` return inlined), and the second `sample` is a call (`Transcript::sample`, 1591); the first `sample` is inlined (`ground.take()`, then `Sponge::duplex` at 570).
- **Frame** `0x4e0` bytes. The legacy proof (`Rv64mc/Proof/Keccak/VerifyLayerW/`: `Head`, `Iota`, `Loop`, `Check`, `PartsB1` to `PartsD3`) is for another template; its invariants' Model shapes carry over. Its corrected contract `FnTP` took `point ≠ []`, `weights.length = 1600` and `step < 2^63`; here `mu.length = 16`, `step < depth ≤ 24` and `4 ≤ log_steps` are what the code's panics need.
- **Heap shape `alloc`** (confirmed): the result `Claim` owns three blocks the call allocated (`mu` by the inlined allocation at 692, `point` by the first `sumcheck`, `weights` by `linear_transpose`); every other block it allocates or receives is freed on every path (17 `deallocate` sites).

## 1. Arguments, result, frame

- `a0` the result (`Result<Claim, VerifierError>`, 88 bytes; `Err` the niche `-1` in word 0 and the error in word 1, or words 1 and 2 when a callee's `Err` is forwarded); `Ok`'s `Claim`: `mu` at 0, `point` at `0x18`, `weights` at `0x30` (written by `linear_transpose`'s `sret`), `value` at `0x48`.
- `a1` the transcript, `a2` `log_steps`, `a3` `depth`, `a4` `step`, `a5` the claim (by reference).

| slot | written at | holds |
| --- | --- | --- |
| `0x478 .. 0x4d8` | 1 to 13 | `s11 .. s0`, `ra` |
| `0x200`, `0x208` | 17, 16 | `log_steps`, `depth` (`0x200` reused from 306 for the projected sum's high limb) |
| `0x60`, `0x1f8` | 30, 32 | the claim, `step` |
| `0x40`, `0x48` | 34, 35 | the transcript, the result |
| `0x50`, `0x58`, `0x238` | 36, 45, 33 | `product`'s cap, ptr, len (`next_scalars(47)`) |
| `0x210 .. 0x258` | 49 to 73 | `RMFE_PROJECT`'s masks (static data), `mu.len` (`0x258`); reused from 306 |
| `0x2b0 ..` | each call's `sret` | the scratch result slot of every call (`next_scalars`, `eq_kernel`, `sumcheck`, the powers array `0x2b0 .. 0x430`, `try_from_fn`'s 25 `E`, `Zip`) |
| `0x8`, `0x10` | 706, 690 | `ALLOCATOR`, its `HoleList` |
| `0x28`, `0x30` | 696, 697 | `s`'s limbs |
| `0x38` | 854 | `mu`'s buffer (16 `E`, 256 bytes) |
| `0x210` | 1263 | `equalities`' buffer (`24 point.len`) |
| `0x168`, `0x170`; `x23` | 1286, 1287 | `point`'s len, ptr; its cap in `s7` |
| `0x178`, `0x180`, `0x160`, `0x128` | 1288 to 1292, 1332 | `local`'s cap, ptr; the second sumcheck's value |
| `0x158`; `x25`, `x24` | 1303 | `t`'s cap; ptr, len |
| `0x268 .. 0x278`; `0x148`, `0x150`, `0x140` | 1326 to 1330 | `eq_z`'s header; `eq_lane`'s cap, ptr, len |
| `0x130`, `0x138` | 1353, 1354 | `at_local` |
| `0x440 .. 0x450` | `from_iter` at 1612 | the next weights' `Vec` (1,600 `E`) |
| `0x458 .. 0x470` | 1338 to 1340, 1605 to 1608 | `Chunks` for `Zip::new`; then `from_iter`'s iterator (`&lane_weights`, `&eq_z`, `0`, `1600`) |

## 2. Regions

| # | labels | instr. | Rust | loops | calls (site) | exits |
| --- | --- | --- | --- | --- | --- | --- |
| V0 | 0 to 28 | 29 | prologue; `product = next_scalars(47)?` | | `next_scalars` 23 | 28 to 333 (`Err`) |
| V1 | 29 to 73 | 45 | `if checked`; `mu.len ≥ 2`; the masks | | | 31 to 549 (unchecked); 40 to 1810 |
| V2 | 74 to 299 | 226 | **projected loop** over `c < 47`: the `c = 0` split and 14 mask diamonds (74 to 233), `product[c]` bound (235), `functional * product[c]` (237 to 299) | head 74, back-edge 299 | `clmul` 245, 251, 257 | bounds 1763 to 1811 |
| V3 | 300 to 360 | 61 | `segments = eq_kernel(&point[pack_bits..])`; inlined `segments()` (with 1737 to 1745); `iota`'s set-up | | `eq_kernel` 313 | 305 to 1746 |
| V4 | 361 to 458 | 98 | **`iota` segment loop** (head 421): `RC` index and bound (428), the bit loop (446 to 458) over `z < 64`, `iota += weight * E::sum(...)` (361 to 420) | segment head 421, back-edge 448 (to 361); bit loop head 449, back-edges 451, 458 | `clmul` 365, 371, 377 | 429 to 1798; 453 to 1751 |
| V5 | 459 to 548 | 90 | `E::sum(mu)` loop; `projected + iota * sum == value`; `segments` freed | mu sum 465, back-edge 470 | `clmul` 474, 480, 486; `deallocate` 541 | 504, 530 to 1193 (`KeccakProduct`) |
| V6 | 549 to 626 | 78 | `grind_check(3)?`; inlined `sample` (`ground.take()` or `duplex`); `powers = [ONE; 24]` | | `grind_check` 552, `duplex` 570 | 554 to 555 (`Err`) |
| V7 | 627 to 683 | 57 | **powers loop**: `powers[b] = powers[b - 1] * s` | head 627, back-edge 683 | `clmul` 632, 638, 644 | |
| V8 | 684 to 856 | 173 | `mu`'s buffer (inlined allocation, 256 bytes); the powers and embeddings into registers and slots | | aff 692 | 695 to 1812 (`halt`) |
| V9 | 857 to 1092 | 236 | **embedding loop** over `b` in `1..24`: each of the 16 weights `^= powers[b]` where `RMFE_EMBED[i] >> b & 1`, branch-free (`0 <u x` masks) | head 857, back-edge 1092 | | |
| V10 | 1093 to 1184 | 92 | `mu` written, `kappa = E::sum(mu)`, `value = poly_eval(&product, s)` | | `poly_eval` 1184 | |
| V11 | 1185 to 1266 | 82 | `equalities = point.map(Some).collect()` (overflow check 1190, inlined allocation, fill), `sumcheck(.., 3, &equalities)?` | fill 1249, back-edge 1256 | `capacity_overflow` 1192, aff 1228, `sumcheck` 1266 | 1230 to 1812 (`halt`); 1271 to 1487 (`Err`) |
| V12 | 1267 to 1350 | 84 | `sumcheck(.., 4, &[None; 11])?` (the static `d_c264`), `t = next_scalars(3)?`, `eq_z`, `eq_lane`, `if checked`: `Zip::new`, `E::sum` closure 3 | | `sumcheck` 1281, `next_scalars` 1297, `eq_kernel` 1311, 1316, `Zip::new` 1345, closure 3 1350 | 1285 to 1497; 1302 to 1508; 1305 to 1756; 1331 to 1587 (unchecked) |
| V13 | 1351 to 1443 | 93 | `at_local * (kappa t[0] + (kappa + t[1]) t[2]) == value` | | `E::mul` 1416, 1433, 1439 | `t` bounds 1832 to 1849; 1443 to 1589 (equal) else 1444 |
| V14 | 1444 to 1571 | 128 | the error paths' drops: `KeccakLayer` (1444 to 1486), forwarded `Err`s (1487 to 1518), the shared ladder (1519 to 1571) | | `deallocate` 1457, 1471, 1482, 1525, 1535, 1547, 1556, 1568 | to 1572 |
| V15 | 1572 to 1586 | 15 | epilogue | | | `ret` |
| V16 | 1587 to 1657 | 71 | `beta = sample()`; `lane_weights` (`try_from_fn`); `weights` (`from_iter`); `value = t[0] + beta (t[1] + beta t[2])`; `linear_transpose(&weights)` into the result; `Ok(Claim)` | | `sample` 1591, closure 4 1602, closure 5 1612, `E::mul` 1627, 1633, `linear_transpose` 1642 | `t` bounds 1814 to 1831 |
| V17 | 1658 to 1736 | 79 | the `Ok` path's drops: `weights`, `eq_lane`, `eq_z`, `t`, `local`, `equalities`, `product` | | `deallocate` 1664, 1678, 1689, 1700, 1710, 1722, 1732 | to 1572 |
| V18 | 1193 to 1214, 333 to 336 | 26 | `KeccakProduct`'s drop of `segments`; `product`'s `Err` forwarded | | `deallocate` 1208 | to 1561, 1572 |
| V19 | 1737 to 1849 | 113 | `segments()`'s `depth < 4` arms (1737 to 1745); `slice_index_fail` (2), `panic_bounds_check` (10), `halt` | | stubs | stop |

Sum: 1,850. Allocator sites: aff 692, 1228; `deallocate` × 17. Calls: 66.

## 3. Call sites

| label | callee | contract | arguments |
| --- | --- | --- | --- |
| 23, 1297 | `next_scalars` | `NextScalarsC` (frozen, T3) | `a0 = sp + 0x2b0`, `a1` transcript, `a2 = 47`, `3` |
| 245, 251, 257, 365, 371, 377, 474, 480, 486, 632, 638, 644 | `clmul` | `ClmulC` (frozen, F1) | the Karatsuba halves of one inlined `E` product (`a0`, `a1` words) |
| 313, 1311, 1316 | `eq_kernel` | `EqKernelC` (frozen, F4) | `a0 = sp + 0x2b0`, `point.ptr + 16 pack_bits`, `point.len - pack_bits`; `sp + 0x280`, `local.ptr`, `6`; `sp + 0x298`, `local.ptr + 0x60`, `local.len - 6` |
| 552 | `grind_check` | `GrindCheckC` (frozen, T2) | `a0` transcript, `a1 = 3` |
| 570 | `Sponge::duplex` | `DuplexC` (frozen, T2) | `a0` the transcript (its sponge at offset 0) |
| 692, 1228 | `allocate_first_fit` | `AffSpecT` through `alloc_site` | `a0 = sp + 0x458` / `sp + 0x2b0`, `a1 = ALLOCATOR + 8`, `a2 = 8`, `a3 = 256` / `24 point.len` |
| 1184 | `poly_eval` | `PolyEvalC` (frozen, F1) | `a0` `product.ptr`, `a1` its len, `a2`, `a3` `s` |
| 1192 | `capacity_overflow` | `AbortsH` (T1) | only where `24 point.len` overflows `isize` |
| 1266, 1281 | `sumcheck` | `SumcheckC` (frozen, T4) | `a0 = sp + 0x2b0`, `a1` transcript, `a2`, `a3` value, `a4 = 3`, `a5 = equalities`, `a6 = point.len`; `a4 = 4`, `a5 = d_c264` (11 `None`, static), `a6 = 11` |
| 1345 | `Zip<Chunks, Iter>::new` | K1's `Zip::new` contract | `a0 = sp + 0x2b0`, `a1 = sp + 0x458` (`Chunks`: `weights.ptr`, `weights.len`, 64), `a2 = eq_lane.ptr`, `a3 = eq_lane.ptr + 16 eq_lane.len` |
| 1350 | `E::sum` (closure 3) | K1's closure 3 contract | `a0 = sp + 0x2b0` (the `Map`: the `Zip`, then `&eq_z` at `+ 0x38`); result in `a0`, `a1` |
| 1416, 1433, 1439, 1627, 1633 | `E::mul` | `EMulC` (frozen, F1) | limbs in `a0` to `a3` |
| 1591 | `Transcript::sample` | `SampleC` (frozen, T2) | `a0` transcript |
| 1602 | `try_from_fn` (closure 4) | K1's closure 4 contract | `a0 = sp + 0x2b0` (`[E; 25]`), `a1 = eq_lane.ptr`, `a2 = eq_lane.len`, `a3`, `a4` `beta` |
| 1612 | `from_iter` (closure 5) | K1's closure 5 contract | `a0 = sp + 0x440`, `a1 = sp + 0x458` (`&lane_weights`, `&eq_z`, `0`, `1600`) |
| 1642 | `linear_transpose<E>` | K1's contract | `a0 = result + 0x30`, `a1 = weights.ptr`, `a2 = weights.len` |
| 541, 1208, 1457 .. 1568, 1664 .. 1732 | `deallocate` | `DeallocSpecTC` through `dealloc_site` | `a0 = ALLOCATOR + 8`, `a1` the buffer, `a2 = 8`, `a3 = 16 cap` (24 for `equalities`, 256 for `mu`); each skipped where its cap is 0 |
| 1750, 1762; 1755, 1768, 1803 .. 1849; 1813 | `slice_index_fail`; `panic_bounds_check`; `halt` | `AbortsH`; `HaltH` | |

Which `deallocate` frees what: 541, 1208 `segments`; 1457, 1678 `eq_lane`; 1471, 1689 `eq_z`; 1482, 1700 `t`; 1525, 1710 `local`; 1535 `point`; 1547, 1722 `equalities`; 1556 `mu`; 1568, 1732 `product`; 1664 the next weights (`from_iter`'s, after `linear_transpose`).

## 4. Loops and their invariants' Model shape

- **Projected** (head 74, `c` in `s4`): the accumulator `(s0, s8)` (`x8`, `x24`) is the limbs of `sumRust` of the first `c` terms of `projectedRust`'s map (`sumRust (functional c * product[c])` prefix); `s5` (`x21`) `mu`'s ptr, `a7` (`x17`) the cursor `product.ptr + 16 c`; the frame's masks unchanged. **Inside an iteration**, at the join of diamond `i` (labels 101, 111, 121, 131, 141, 151, 161, 171, 182, 193, 204, 214, 225, 234; the first, 97/101, also takes the `c = 0` split at 76): `(s9, s10)` (`x25`, `x26`) is the limbs of the xor of `mu[i']` over `i' ≤ i` with `bit64 (rmfeProjectRust.getD i' 0) c`, the `filter` prefix of `projectedRust`'s inner `sumRust`.
- **`iota` segments** (head 421, the count left in `0x248`, the segment cursor `a6`/`x16` over `segments`' buffer to `0x230`): `(x24, x20)` (spilled to `0x250`, `0x260` across the bit loop) is the limbs of `iotaRust`'s `foldl` over the first `seg` pairs of `(eqKernelRust (point.drop packBits)).zipIdx.take segments`. **Bit loop** (head 449, `z` in `a0`): `(s11, s0)` (`x27`, `x8`) is the xor of `weights[z']` over `z' < z` with `bit64 RC[depth (seg + 1) - step - 1] z'`; `a2` the cursor `weights.ptr + 16 z`.
- **`E::sum(mu)`** (head 465): `(s6, s3)` the xor of `mu[0 .. k]`.
- **Powers** (head 627, `s7` the cursor `sp + 0x2c0 + 16 (b - 1)`): the 24 `E` at `sp + 0x2b0` are `(List.range' 1 (b - 1)).foldl (…) (List.replicate 24 1)`, `instancePowersRust`'s prefix.
- **Embeddings** (head 857, `b` in `ra`/`x1`, from 1 to 24): the 16 weights (in registers and the slots `0x68 .. 0x250` that V8 sets up) are `sumRust` over `b' < b` of `powers[b']` with `bit32 (rmfeEmbedRust.getD i 0) b'`, `instanceWeightsRust`'s prefix; the `b = 0` term (`powers[0] = 1`) is V8's initial value.
- **`equalities` fill** (head 1249): `k` entries written as `Some(point[k'])` (tag 1), `OptEVecAtH`'s prefix of `point.map some`.

## 5. Cut points and parts

| part | labels | instr. | calls | notes |
| --- | --- | --- | --- | --- |
| V-A | 0 to 73, 333 to 336 | 78 | `next_scalars` | to 74, 549, or `Err` to 1572 |
| V-P0 .. V-P13 | 74 to 100, then one diamond each: 101 to 110, 111 to 120, …, 225 to 233 | 27, then 9 to 11 each | | **one lemma per diamond** (2 paths and a bounds stop each), the join's invariant of section 4; 14 lemmas, each cheap; a macro over the offsets keeps them short |
| V-Q | 234 to 299 | 66 | `clmul` × 3 | the product with `product[c]`, the accumulator, the back-edge |
| V-R | 300 to 360, 1737 to 1745 | 70 | `eq_kernel` | `segments()` inlined: the legacy `slotBits_table`-style case lemma for `segments` (K1's `Segments.segments_cases`) |
| V-S | 361 to 445 | 85 | `clmul` × 3 | one `iota` segment (head 421 to 445, then 361 to 420 after the bit loop); with **V-S0**, the bit loop 446 to 458 by induction |
| V-T | 459 to 548, 1193 to 1214 | 112 | `clmul` × 3, `deallocate` × 2 | the mu-sum loop (a small induction), the product check, `segments` freed on both paths |
| V-U | 549 to 626, 553 to 558 | 78 | `grind_check`, `duplex` | |
| V-V | 627 to 683 | 57 | `clmul` × 3 | one powers iteration |
| V-W1, V-W2 | 684 to 763, 764 to 856 | 80, 93 | aff (and `halt`) | cut at 764 (4 live registers) |
| V-X | 857 to 1092 | 236 | | one embedding iteration, branch-free and call-free: one part if the executor handles it in budget (no call, no branch); otherwise cut at 998 (23 live registers: the 16 weights' accumulators) |
| V-Y | 1093 to 1184 | 92 | `poly_eval` | |
| V-Z | 1185 to 1266 | 82 | `capacity_overflow`, aff, `sumcheck` | with **V-Z0**, the fill loop 1249 to 1256 |
| V-AA | 1267 to 1350 | 84 | `sumcheck`, `next_scalars`, `eq_kernel` × 2, `Zip::new`, closure 3 (6) | the `Err` arms 1285, 1302 to the ladder |
| V-AB | 1351 to 1443 | 93 | `E::mul` × 3 | `KeccakLayer` or 1589 |
| V-AC | 1587 to 1657 | 71 | `sample`, closures 4 and 5, `E::mul` × 2, `linear_transpose` (6) | |
| V-AD | 1658 to 1736, 1572 to 1586 | 94 | `deallocate` × 7 | the `Ok` path's drops and the return |
| V-E1 | 1444 to 1518 | 75 | `deallocate` × 3 | `KeccakLayer`; the forwarded `Err`s of `sumcheck` and `next_scalars` |
| V-E2 | 1519 to 1571 | 53 | `deallocate` × 5 | the shared ladder |
| V-H | 1746 to 1849 | 104 | stubs | stops |

**19 parts, 14 diamond lemmas and 3 small loop inductions** (the bit loop, the mu sum, the fill; the powers and embedding loops are one iteration per part). Largest: V-X (236, no call, no branch) if left whole, else V-T (112, 5 calls). No part has more than 7 calls. The plan's 15 parts is short by the diamonds and the inlined `instance_weights`.

## 6. The contract (proposed for K2) and what `Pre` must exclude

`ContractXTH` (an `alloc`), the post two-sided on `(Model.verifyLayerRust ⟨log_steps, depth⟩ step claim).run t`: `Ok` with the result's `KeccakClaimAtH` (its three blocks in `bufs`, fresh) and `TranscriptAtH` of `t'`, `Err` exactly where `none` (`KeccakProduct`, `KeccakLayer`, a callee's `Err`). `Pre` must exclude every panic on announced data:

| panic | label | excluded by |
| --- | --- | --- |
| `mu[i]`, `i < 16` | 40, 84 to 228 (to 1769 .. 1811) | `claim.mu.length = 16` |
| `product[c]` | 236 to 1763 | `NextScalarsC`: 47 scalars |
| `point[pack_bits..]` | 305 to 1746 | `4 ≤ log_steps ≤ point.length + 4` |
| `RC[depth (seg + 1) - step - 1]` | 429 to 1798 | `step < depth ≤ 24` (then `depth · segments ≤ 24`) |
| `weights[z]`, `z < 64` | 453 to 1751 | `64 ≤ weights.length` |
| `local[..6]` | 1305 to 1756 | `SumcheckC`: 11 coordinates |
| `t[0..3]` | 1352 .. 1849, 1613 .. 1831 | `NextScalarsC`: 3 scalars |
| `24 point.len` overflow | 1192 | `point.length < 2^59` |
| allocation | 695, 1230 to 1812 | the exact stop: `¬ Room` |

and `depth ≤ 24` again for the inlined `segments()` (section 0). At `verify_keccak`'s sites (`step < depth = 12`, `KeccakSized`, `mu` of 16) all hold.
