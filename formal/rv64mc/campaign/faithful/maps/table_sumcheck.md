# Map: `verifier::bus::table_sumcheck` (faithful image)

Template `Rv64mc/GenF/Tmpl/Verifier/Bus/TableSumcheck.lean`, function `GenF.Idx.Verifier.Bus.TableSumcheck`: 1573 instructions, 24 calls (`allocate_first_fit` 6, `deallocate` 15, `sumcheck`, `memcpy`, `next_scalars`, `grow_one`, `Table::constraints`, `dot` 2, `Form::evaluate`, `clmul` 3, the panics and `halt`). Contract `TableSumcheckC` (`Rv64mcFaithful/ProofF/Bus/TableSumcheck/Defs.lean`, `ContractXTH`, stop `TableSumcheckFail`). Model `Model.tableSumcheckRust`, `tableWeightsRust`, `termsRust` (`Rv64mc/Model/Bus.lean`). Labels are the listing's (a state at label `k` is at body index `2 k`); the listing was printed from the template with a small script (the shape of `contract-fuzz/liveness.py`'s parser), the live sets by `liveness.py --sret sumcheck:40,nextScalars:24,constraints:24` (its `a0` to `a7` before a call are its default arity's, wider than each callee reads).

**Statement status**: the frozen statement was false (see the last section); 9935807e63 adds the fix proposed there (`TableSumcheckPre` keeps the inputs apart from the transcript), and the parts below assume it.

## Arguments and frame (`sp = top - 0x240`)

Registers at entry: `a0` slot, `a1`/`a2` tables (80-byte `Table`, opcode at 72), `a3`/`a4` heights, `a5`/`a6` bus forms (24-byte `Vec<Form>`), `a7`/`t3` constraint powers, `t4`/`t5` form powers, `t6` equality point's pointer. Stack words at `top + 0` (equality point's length), `top + 8`, `top + 16` (target's limbs), `top + 24` (transcript).

| slot | holds | from |
| --- | --- | --- |
| `0x1d8` to `0x238` | the thirteen saves (`ra`, `s0` to `s11`) | 1 to 13 |
| `0x90`, `0x58`, `0x50`, `0x70`, `0x68`, `0x60`, `0x40`, `0x88`, `0x28`, `0x98` | `t6` (eqp ptr), `t5`, `t4` (fps len, ptr), `t3`, `a7` (cps len, ptr), `a5` (forms ptr), `a2` (tables len), `a1` (tables ptr), `a0` (slot), `a3` (heights ptr) | 14 to 26 |
| `s5`, `s6`, `s0` | forms len, heights len (`s6` to label 1088, spilled at `0xa8` in the weights loop), `8 · heights.len` (`- 8` at 241) | 19, 21, 24 |
| `0x1c0`, `0x1c8`, `0x1d0` | the first allocator slot (`vec![None; n]`); from 1084 the rows' `Vec` header (cap `tables.len`, ptr, len `k`) | 42, 1084 |
| `0x198` to `0x1b8` | `sumcheck`'s result (cap or the niche `-1`, ptr, len, claim's limbs); then each allocator slot, `constraints`' `Vec`, `next_scalars`' result | 88 |
| `0x18`, `0x10`, `0x08` | challenges' length `n` (the point's capacity, the point's free at 1433 and 1508), the claim's limbs | 98 to 102 (221: `0`) |
| `0x20`, `0x48` | the reversed point's pointer and length (`8`, `0` when `n = 0`) | 159, 162 (221 to 224) |
| `0x30`, `0x00`, `0x38` | `16 · tables.len` (the weights' size), forms len, the weights' pointer (`8` when no table) | 185, 186, 205 (228) |
| weights loop, 231 to 294 | `0xa0` point end, `0x158`/`0x180`/`0x178`/`0x190` the class masks `0x8888…` (data `d_c8_d07a1b83`), `0x4444…`, `0x2222…`, `0x1111…`; `0x188`/`0xc0`/`0x170`/`0x150`/`0x168` the reversal masks `0xff000000`, `0xff00`, `0x0f0f…`, `0x3333…`, `0x5555…`; `0x80` weights + 8, `0x78` `tables.len + 1`, `0xc8` the inner loop's end `heights + 8 + 8 · min(tables.len, heights.len - 1)`, `0xb0` the point's cursor, `0xa8` heights len | 252 to 294 |
| per coordinate `v` | `0xe0`, `0xd8` the challenge's and `eqp[v]`'s high limbs, `0xb8` the challenge's low limb, `0xd0` `equality`'s low limb (`ch.lo ^ eqp[v].lo ^ 1`), `0xe8` `v` | 314 to 324 |
| per table `k` (inner) | `0x148` `tables.len - k`, `0x140` the heights' cursor, `0x138` the weight's high limb's address, `0x160` the weight's high limb; the product's spills `0xf8` to `0x130` | 1055, 1056, 351, 328 |
| rows loop | `0x178` `min(tables.len, heights.len)`, `0x190` `TABLE_WIDTHS` (data `d_c48_a47cc263`) | 1090, 1099 |
| terminal loop | `0x168` rows ptr, `0x170` `N_CONSTRAINTS` (data `d_c48_401b839e`), `0x160` the zip's length, `0x180` the cursor after table `k`, `0x188`, `0x190` the terminal's limbs | 1185 to 1189, 1251 to 1253 |

## Regions

| labels | instr. | what | calls |
| --- | --- | --- | --- |
| 0 to 30, 69 to 77 | 40 | saves, args spilled; `n = max(heights)` (`heights.len = 0`: 65; one height: 31; else the loop 72 to 77 over `heights[1..]`) | none |
| 31 to 64, 78 to 84 | 41 | `n > 0x0555…` to 122 (excluded: `24 n ≤ 2^63 - 1`); `vec![None; n]`: `24 n` bytes, `used +=`, tags `0` stored every 24 bytes (loop 61 to 63 for `n ≥ 2`, the last at 84); `n = 0` dangling `8` | 1 alloc (fail: 1560) |
| 85 to 92 | 8 | `sumcheck(sp + 0x198, tr, target, 4, opts, n)` | `sumcheck` |
| 93 to 137 | 45 | `Err` (word 0 `= -1`) to 124: slot `(-1, w1, w2)`, the options freed (1513 to 1520), epilogue; `Ok`: `n`, claim spilled, options freed (103 to 116), `16 n ≤ 2^63 - 8` else 123 (unreachable, `n` bounded) | `deallocate` ×2 |
| 138 to 182, 221 to 226 | 51 | the reversed point: `16 n` bytes, the loop 164 to 170 copying from the end; `0x20`, `0x48`; challenges freed (172 to 182); `n = 0`: 221 | 1 alloc, `deallocate` |
| 183 to 230 | 48 | weights `vec![ONE; tables.len]`: `16 · tables.len` bytes (no capacity check: `80 · tables.len < 2^64`), the fill loop 212 to 217; `n = 0` or no table to 1063 | 1 alloc |
| 231 to 295 | 65 | the weights loop's constants (above); `t1 = min(tables.len, heights.len - 1)` | none |
| 296 to 325 | 30 | **coordinate head (cut `WO v`, label 303)**: `v = eqp.len` to 1555 (excluded); no heights to 296; `eqp[v]`, the challenge, `equality`'s low limb, `v` spilled; to 1053 | none |
| 1053 to 1062 | 10 | **table head (cut `WI v k`, label 1053)**: `tables.len - k = 0` to 1549 (excluded: `heights.len ≤ tables.len`); the height, `v < height` in `a0`; `a5` the factor's low limb; to 326 | none |
| 326 to 1052 | 727 | **the product** `weights[k] *= height > v ? equality : challenge`: the factor's high limb `(-(v < h) & eqp[v].hi) ^ ch.hi` (482 to 485); `Model.eMul` inlined (three `clmul`s, each two `clmul_low`s by multiplications of the class masks, one on reversed operands, and `reduce`), stored at 1043, 1048; next height to 1053, or the coordinate's end to 296 (`v + 1 = n` to 1063) | none |
| 1063 to 1100, 1370 to 1377 | 46 | rows: `Vec::with_capacity(tables.len)` (`48 · tables.len` bytes), header at `0x1c0`; `min(tables.len, heights.len)` at `0x178`, `0` to 1167 | 1 alloc |
| 1101 to 1166 | 66 | **row head (cut `RW k`, label 1101)**: `point.len < height` to 1536 (unreachable: `height ≤ n`); the prefix `16 h` bytes and `memcpy` (`h = 0`: dangling); `opcode > 5` to 1562 (excluded); `next_scalars(sp + 0x198, tr, TABLE_WIDTHS[opcode])`; `Err` to 1378; `k = cap` to 1162 `grow_one` (unreachable: `k < tables.len`); the row's six words at `rows + 48 k`; `k + 1`, back to 1101 or to 1167 | 1 alloc, `memcpy`, `next_scalars`, `grow_one` |
| 1167 to 1190, 1398 to 1407 | 34 | `checked` byte at `tr + 0x160`, unchecked to 1413; the zip's length `min(rows, forms, tables)`, `0` to 1406 (terminal `0`) | none |
| 1235 to 1291 | 57 | **terminal head (cut `TM k`, label 1235)**: `opcode ≥ 6` to 1567 (excluded); `n_k = N_CONSTRAINTS[opcode]`, `cursor + n_k` checked (1543, excluded by `Σ nConstraints ≤ |cps|`); `constraints(sp + 0x198, table, evals)` (its `JUMP` panic is `TableSumcheckFail`'s); `dot(cps[cursor..], n_k, cons)`; the constraints' buffer freed | `constraints`, `dot`, `deallocate` |
| 1292 to 1369 | 78 | the forms' values: `16 · |forms_k|` bytes (or dangling), the loop 1319 to 1328 of `evaluate(form, evals)` (cut `EV k j`, label 1319; `FormFail`); `dot(fps, values)` (its length assertion is `TableSumcheckFail`'s); `weight_k * (summand + values)` by three `clmul`s (Karatsuba); values freed | 1 alloc, `evaluate`, `dot`, `clmul` ×3, `deallocate` |
| 1191 to 1234 | 44 | the reduction and `^=` into the terminal `(a6, a5)`; `k + 1 = zip` to 1408, else 1235 | none |
| 1408 to 1412 | 5 | terminal `≠` claim to 1439 | none |
| 1413 to 1438 | 26 | `Ok`: the rows' header copied to the slot; weights freed; the point freed (to 1513) | `deallocate` ×2 |
| 1439 to 1445 | 7 | `Err(TableSumcheckTerminal)`: slot `(-1, 14)`; to the drop with `k` rows | none |
| 1378 to 1397 | 20 | `next_scalars`' `Err` at row `k`: slot `(-1, w1, w2)`; the row's prefix freed; to the drop with `k` rows | `deallocate` |
| 1446 to 1479 | 34 | **drop (cut `DR j`, label 1457)**: row `j`'s point and evaluations freed where their caps are nonzero | `deallocate` ×2 |
| 1480 to 1520 | 41 | the rows' buffer, the weights, the point freed where nonzero | `deallocate` ×3 |
| 1521 to 1535 | 15 | epilogue | none |
| 1536 to 1572 | 37 | panics: `slice_index_fail` (point prefix; cps range), `panic_bounds_check` (weights; eqp; `TABLE_WIDTHS`; `N_CONSTRAINTS`), `halt` on an allocation failure | panics, `halt` |

## Cut predicates and invariants (Model terms)

Notation: `n = maxHeight heights`; `(ch, claim, t₁)` from `TM.sumcheck target 4 (replicate n none)`; `pt = ch.reverse`; `W v k` the weights after `v` whole coordinates and the first `k` tables of coordinate `v` (`tableWeightsRust`'s outer fold over `pt.zipIdx.take v`, then the inner `modify` over `heights.zipIdx.take k`); `Z = tables.zip heights`; `R k, t₂ₖ` the first `k` rows and the transcript (`(Z.take k).mapM (rowStep pt)`); `acc k = (terminal, cursor)` after `k` steps of `termsRust`'s fold.

- **Heap**: from label 93 the live set is `live` plus, in order of allocation, the challenges' buffer (to 182), the point `bP` (to the exit), the weights `bW` (to the exit), the rows' buffer `bR`, each row's prefix and evaluations' blocks, and transiently the constraints' and the values' buffers (freed in the same table's step). `Mm`-style memory invariant (as `Bus/BusLayout`'s): the entry's memory kept outside the frame below the saves, the slot, the transcript, the allocator's static and the free heap, so that every input slice is read at its entry value (this needs the slices apart from the transcript: see below).
- **After `sumcheck` (label 93)**: `Ok` with `ch` (length `n`, a `SumcheckC` Model lemma) in a `Vec` at `0x198`, claim at `0x1b0`, `0x1b8`, transcript `t₁`; the options' block `bO` live.
- **`WO v`** (label 303), `v < n`: `a3 = v`, `0xb0 = pt + 16 v`, `bW` holds `W v 0` (`EVecAtH`-style words), `s6 = heights.len`, every constant above.
- **`WI v k`** (label 1053), `k < heights.len`: `a1 = tables.len - k + 1`, `a2 = heights + 8 k`, `a4 = weights + 16 k + 8`, `a3 = v`, the per-coordinate slots; `bW` holds `W v k`. Product: `W v (k + 1)`.
- **`RW k`** (label 1101), `k < min(tables.len, heights.len)`: `s0 = k`, `s5 = heights + 8 k`, `s7 = 48 k`, `s8 = tables + 80 k + 72`, `s10` the rows' pointer, the header's len `k`; the first `k` rows at `rows + 48 j` (`RowAtH` with their blocks), transcript at `t₂ₖ`; `bW` holds the final weights.
- **`TM k`** (label 1235), `k < zip`: `s8 = k`, `(a6, a5) = limbs (acc k).1`, `a0 = (acc k).2` (`Σ nConstraints` of the first `k` tables); `¬ termsFail` on the first `k`.
- **`EV k j`** (label 1319): `s5` form `j`'s address, `s6 = values + 16 j + 8`, `s7` the forms' end; values `formEvaluateRust f evals` of the first `j` forms written; `¬ FormFail` on them.
- **`DR j`** (label 1457): `s0 = rows + 48 j + 32`, `s4` the end, rows `j..` still owned; the live set less the first `j` rows' blocks.
- **Exit `Ok`** (label 1413): rows `R m` with `m = min(tables.len, heights.len)`, transcript `t₂`, and (checked) terminal `= claim`.

## Cut plan (parts under `ProofF/Bus/TableSumcheck/`)

1. `Entry` (0 to 92, 65 to 84): the max loop (induction), `vec![None; n]` and its fill loop, the `sumcheck` call (`SumcheckC`, a hypothesis).
2. `Point` (93 to 182, 221 to 226, 124 to 137 with 1513 to 1535): `sumcheck`'s `Err` exit; the options freed; the reversal loop; the challenges freed.
3. `Weights` (183 to 325, 296 to 306): the weights' buffer and fill; the constants; the coordinate head.
4. `Prod` (1053 to 1062, 326 to 1052): one theorem, about fourteen executor stretches as `Layout/FormEval/Mul.lean`'s `mulBlock` (same inlined `eMul`, scheduled differently), plus the factor's selected high limb.
5. `Rows` (1063 to 1166, 1370 to 1377): the rows' buffer, the row loop (`next_scalars` at the image, `memcpy`, `grow_one` unreachable).
6. `Drop` (1378 to 1397, 1439 to 1535): the two `Err` exits' clean-up (the row drop loop by induction), shared with `Ok`'s frees.
7. `Term1` (1167 to 1291, 1398 to 1407): the checked test, the zip's length, the terminal head, `constraints`, the first `dot`.
8. `Term2` (1292 to 1369, 1191 to 1234): the forms' values, `evaluate` loop, the second `dot`, the three `clmul`s and the reduction.
9. `Exit` (1408 to 1438): compare, `Ok`, frees.
10. `TableSumcheck.lean`: loops composed, `run`, `total`, `total_image` (`SumcheckC` hypothesis; `next_scalars` at the image with `KeccakFData env`, `env.stackLimit.toNat % 8 = 0`; `dot` with the class-mask word; `Table::constraints`, `Form::evaluate`, allocator, `deallocate`, `memcpy`, `clmul`, panics at the image).

Model lemmas the parts need (none exists yet): `maxHeight` as the loop's running max; `TM.sumcheck`'s point has `n` coordinates; `tableWeightsRust` as the nested loop's invariant (`foldl_modify_zipIdx` is private in `Model/Bus.lean`: restate it); `N_CONSTRAINTS[opcode] = nConstraints`, `TABLE_WIDTHS[opcode] = width`, `(tb.constraints evals).length = tb.nConstraints` (the first `dot` never fails); `termsRust`'s fold step by step.

## The frozen statement was false (fixed in 9935807e63)

`TableSumcheckPre` does not keep the input slices (and the four stack words) apart from the transcript's 360 bytes, which `sumcheck` and `next_scalars` write (`stream_offset` at `+336`, the sponge at `+0`) before the code re-reads the heights (labels 1057, 1101), `eqp` (308 to 316), the tables' opcodes (1124, 1129, 1240), the bus forms (1292 onwards), the powers (`dot`) and stack word 0 (303). Concrete run: one table (opcode below 6), `heights = [1]` placed at `trAddr + 336` (`UsizeSliceH` allows `sp ≤ ptr`, `KeptH` allows the caller's stack, `TranscPre`'s `DstOk` allows the transcript there), `t.streamOffset = 1` (so `TranscriptAtH.streamOffset` and `UsizeSliceH` agree on the word), `t.checked = false`, a stream long enough and no ground challenge, `eqp` of length 1. Then `n = 1`, `sumcheck` reads three scalars (`sumcheckRoundPoly 4 _ none`: `nextScalar`, `nextScalars 2`), the word becomes `4`, and at label 1103 `point.len = 1 < 4` sends the run to `slice_index_fail` (1536) with room and with `TableSumcheckFail` false (`sumcheck` succeeded, no row's `next_scalars` was reached, unchecked): a stop `ContractXTH` does not allow. Proposed fix: in `Pre`, each of the tables' `80 · |tables|` bytes, the heights, the bus forms' headers and their `FormsAtH` blocks, `cps`, `fps`, `eqp` (each `xs = [] ∨ Apart …`) and the four stack words apart from `trAddr`'s `GenF.Layouts.Transcript.byteSize` bytes; every call site has them (Rust's `&mut Transcript` aliases nothing).

## Status after wave B2

Every label from 0 to 1535 has a part but the unreachable `grow_one` arm (1162 to 1166, excluded at composition by `k < tables.len`) and the panics (1536 onwards, reached only by excluded branches; `halt` on an allocation failure enters every allocation site through `HaltH`). The loops `RW k` (`rw_loop`) and `TM k` (`term_tail`) are proved; `ok_term` composes `ok_mid` through `mid_term` from sumcheck's `Ok` (label 93) with at least one table, `next_scalars`' `Err` returning with `TableSumcheckPost` (`ns_join`, `ns_post`, `ns_mem`). The terminal's exits meet the Post: `tm_loop` accumulates every table's no-panic facts (`TOk`, exported by `tm_pre` and `tm_vals`), `term_tail`'s and `TmK`'s exits carry them and, at `Ok`, every word above `top` or of a block still in use but the slot's kept (`ok_out`, `pt_free`, `ok_tail`, `cmp_tail`, `Kt.above`); `tmk_err` and `tmk_ok` discharge `TmK`'s `Err` and `Ok` conjuncts (`te_post`, `to_post`, `tok_terms`). `tmk_rw` lifts both to `TmK` from `HJ` and `RW` at the full length (`tr_move` proves `tmk_ok`'s `hTk`), after the rows and for an empty zip (`rw_zero`: `RW 0` at the rows' entry). The terminal's stops now hold only where the transcript is checked (`term_tail` enters the loop after the checked byte's test; `termsFail` counts only there). `tms_all` gives them from the contract's two stops: an allocation stop asks for less than `Room τ P` (`tm_room`, `tms_room`: `ttau c k + tcost X[k] ≤ τ' + Σ tcostT`), a panic is `termsFail` (`tm_terms`), so `TableSumcheckFail`. `ok_stops` does the same for every stop from label 93 to the rows (the point, the weights, the rows' buffer, a row's prefix and `next_scalars`; `rcost_pre`, `rowsFail_of_take`), with `bud_le` (the parts' tops within `tableSumcheckP`) and `sc_hi` (`sumcheck`'s top within its peak, from `PostRel` with or without room: `hi_post`). So `ok_term` takes only the contract's stops `hstR` (no `Room τ0 D`), `hstF` (`TableSumcheckFail`), `D = tableSumcheckP` and `sumcheck`'s top `hg`. With no table (`zero_mid`, `ZeroTail.lean`) there is no height, so `n = 0` and none of the point, the weights and the rows' buffer is allocated: `rw_head`'s `T = 0` exit, `zero_join`, `zip_head` (zip `0`), then `ok_tail` unchecked or `cmp_tail` against the terminal `0`, every free skipped because `TailB`'s three conjuncts are guarded by the counts the frame holds (`0x1c0`, `0x40`, `0x18`, all `0`), and `to_post` (no row, `bufs = []`) or `te_post`; no generalization of `tm_join` was needed, and the path has no stop. `TableSumcheck.lean`: `run` is `run_head` with its `hOk` through `ok_term` (`τ2` the top after the point's buffer, `hg` by `sc_hi`, `hq0` by `tr_keep`, the context facts from `TableSumcheckPre`); `total` unpacks `ContractXTH`; `total_image` takes every callee at the image (`SumcheckC` by `Transcript.Sumcheck.total_image`). Each part is an `At p i Q ret top rest pc r M` theorem from its entry pc (twice the label) with a continuation `hk` at each exit pc; heap parts carry `Mx` (`Mem.lean`), the frame and heap invariant from label 0.

| file | labels | theorems | callees entered as |
| --- | --- | --- | --- |
| `Defs` | none | the contract: `TableSumcheckPre`, `TableSumcheckPost`, `TableSumcheckFail`, `tableSumcheckP`, `TableSumcheckC` | none |
| `Basic`, `Mem` | none | the frame (`Masks`); `Mx`, the memory between the parts, and `Mx.call`, `Mx.free`, `Mx.alloc`, `Mx.mono` | none |
| `ModelL`, `ModelR` | none | `sumcheck_length`, `constraints_length`, `termsRust_eq`; `maxHeight`'s bounds, `rowsK`, `rowsFail_of_take`, `tableSumcheckRust_run`, `width_lt` | none |
| `Entry`, `MaxLoop`, `Alloc`, `NoneFill` | 0 to 84 | `entry`, `mx_all`, `alloc_opts`, `nf_all` | `AffSpecT.site`, `HaltH` |
| `SumcheckCall` | 85 to 92 | `sc_call` (post `ScPost`) | `SumcheckC` (hypothesis) |
| `Front`, `FrontCall` | 0 to 92 | `mem1_get`, `front_opts`, `tr_keep`, `front_call` (`sc_call` at the spilled memory) | allocator, `SumcheckC` |
| `ScOk`, `ScErr`, `Epi` | 93 to 137, 1521 to 1535 | `sc_ok`, `sc_err`, `epi` | `DeallocSpecTC.site` |
| `ScTag`, `ErrPath`, `ErrExit`, `RunHead` | 93 to 137, 1515 to 1535 | `sc_tag`, `sc_err_path`, `out_safe`, `call_mx`, `call_err`, `tsc_none`; `run_head` (`sumcheck`'s `Err` to `TableSumcheckPost`, its `Ok` a continuation) | deallocate |
| `PtAlloc`, `Rev`, `ChFree` | 138 to 182, 221 to 226 | `pt_alloc`, `rv_loop`, `ch_free`, `pt_zero` | allocator, deallocate |
| `OkEntry`, `RevFree` | 93 to 182, 221 to 226 | `call_ok` (to the point's reversal), `sc_words`; `rev_free`, `pt_none` | as the parts |
| `WtAlloc`, `WFill`, `WSetup`, `WLoop`, `WCut`, `Prod` | 183 to 1062 | `wt_alloc`, `wbuild`, `weights`, `wo_loop`, `prod_step` | none (the product inlined) |
| `DvIn`, `WtMid` | 183 to 1063 | `kept_rds`, `Dv.of_in` (the weights' data from the inputs); `Dv.dw`, `wt_mid` | allocator |
| `RowHead` | 1063 to 1100, 65 to 68 | `rw_head`, `no_height` | allocator |
| `RowAlloc` | 1101 to 1121 | `rw_alloc` (to 1122 or 1128) | allocator |
| `RowCp` | 1122 to 1131 | `rw_cp`, `rw_h0` (to 1132) | `MemcpyGH` (byte post passed on) |
| `RowNs` | 1132 to 1144 | `rw_ns` (post `NsPost`; to 1145 or 1378) | `NextScalarsC` |
| `RowPush` | 1145 to 1161 | `rw_push` (to 1101, 1162 or 1167) | none |
| `RowCut`, `RowPost`, `RowLoop` | 1101 to 1161 | the cut `RW`, `Yw.mono`, `RowsOk.keep`; `pushM_keep`, `rw_post` (`RE` at 1378); `rw_loop` | allocator, `memcpy`, `next_scalars` |
| `Zip` | 1167 to 1190, 1398 to 1412, 1439 to 1445 | `zip_head`, `ex_cmp`, `ex_err` | none |
| `TmHead` | 1235 to 1269 | `tm_head` (precondition on the spilled memory `tmS`) | `ConstraintsC` |
| `FpDot` | 1270 to 1279, 1330 to 1336 | `cs_dot`, `fp_dot`, `fp_dot0` | `DotC` |
| `TmFree`, `FmAlloc` | 1280 to 1318, 1358 to 1377 | `cv_free`, `fm_alloc`, `tm_free`, `rows_empty` | allocator, deallocate |
| `EvLoop` | 1319 to 1329 | `ev_step`, `ev_loop` (an invariant `I` of the memory) | `FormEvalC` |
| `TermMul`, `TermRed` | 1337 to 1357, 1191 to 1234 | `tm_mul`, `tm_red` | `ClmulC` |
| `TmCut`, `TmPre`, `TmVals`, `TmFin` | 1191 to 1369 | the cut `TM`, `tacc_succ`, `ttau_succ`, `Kt.trans`; `tm_pre` (to `TA k`), `tm_vals` (to `TV k`), `tm_fin`, `limbs_term` | as the parts |
| `ErrOut`, `Drop`, `DropLoop` | 1378 to 1397, 1446 to 1479 | `err_out`, `drop_loop` | deallocate |
| `NsTail` | 1378 to 1397, 1446 to 1520 | `ns_tail` (`next_scalars`' `Err` to the epilogue) | deallocate |
| `OkExit`, `TailFree` | 1413 to 1438, 1480 to 1520 | `ok_out`, `pt_free`, `rw_free`, `wt_free`, `pt_free2` | deallocate |
| `TailAll`, `Back` | 1408 to 1520 | `tail_free`, `drop_all`; `ok_tail`, `drop_tail`, `err_tail`, `cmp_tail` | deallocate |
| `OkMid` | 93 to 1063 (sumcheck's `Ok`) | `ok_pos`, `ok_zero`, `ok_mid`: exports the weights' slots `0x30`, `0x00`, `x22 = heights.len`, the transcript kept since `sumcheck`'s return, the entry's spilled arguments, `bP ∉ live` | as the parts |
| `RowJoin` | 1063 to 1167 | `rwh_mk`: `RwH` (the rows loop's fixed facts) from `Pre`, the widths' data words and `rw_head`'s exit; `RwH`'s point facts hold only for `0 < n` (`RowPre`); `rows_join`: `rw_head`, `RW 0`, `rw_loop`, exits 1370 (`T = 0`), 1167 (`min T h = 0` or after the rows, with `HJ`), 1378 | allocator, `memcpy`, `next_scalars` |
| `RowsNone` | 1370 to 1377, 1089 to 1091 | `z1090`, `z_tail`, `zero_join`: no table, to 1167 with `zM0` | none |
| `MidJoin` | 1063 | `mid_join`: `ok_mid`'s `hX` facts carried to `M5` (`k51`, `k51f`) and into `rows_join` | as `rows_join` |
| `TermAll` | 1167 to 1520 | `term_tail`: the checked test, the zip, the terminal loop, the comparison and both exits | as the parts |
| `TermPre`, `TermJoin` | 1167 to 1520 | `tmh_mk`: `TmH`/`TRd` for `term_tail` from the rows' exit (`tf0`, the forms' blocks chosen); `drop_facts`, `tslot_mk`, `tailB_mk`; `tm_join`: `term_tail` from the rows' exit, its stops and exits packaged as `TmK` for each choice of the forms' blocks | as `term_tail` |
| `MidTerm` | 1063 to 1535 | `hj_fr`, `rw_fr`, `rw_zero`, `wt_keep` (the frame's words and the weights carried across `rw_head` and the rows loop); `ns_join`: `RE k` (1378) through `ns_tail` to `ns_post`; `mid_term`: `mid_join` with its exits at 1167 through `tm_join` and at 1378 through `ns_join` | as the parts |
| `NsPost` | 1520 to the return | `not_rowsFail_at`, `tsc_rows_none`, `tsc_rows_nf` (the Model after row `k`'s `Err`); `ns_mem` (the blocks left in use are the caller's); `ns_post`: `epi` with `TableSumcheckPost`'s `Err` arm | as `epi` |
| `TmLoop`, `TOkFail` | 1191 to 1408 | `TOk`, `tm_loop` (every table's `TOk` at the exit); `tok_terms`: every `TOk` gives `¬ termsFail` | as the parts |
| `TePost`, `TmkErr` | 1520 to the return | `not_rowsFail_some`, `te_post`: `Err(TableSumcheckTerminal)` with `TableSumcheckPost`; `tmk_err`: `TmK`'s `Err` conjunct | as `epi` |
| `ToPost`, `TmkOk` | 1520 to the return | `tsc_ok_run`, `to_post`: `Ok` with `TableSumcheckPost` from `RowsAtH` at the slot; `slot_ne`; `tmk_ok`: `TmK`'s `Ok` conjunct (`hTk`, `hbud` from its caller) | as `epi` |
| `TrMove`, `TmkAll` | 1167 to the return | `tr_move` (`tmk_ok`'s `hTk`); `TmS`, `tcostT`, `tcost_le`, `tmk_rw`: `TmK` from `HJ`, `RW` at the full length, the frame's words, the budget and the stops | as the parts |
| `TmRoom` | 1235 to 1369 | `tm_room`, `tms_room` (the allocation stops from `¬ Room τ P`), `tms_of` | none |
| `TmFail`, `OkStops` | 93 to 1369 | `tm_terms`, `tms_all` (`TmS` from the contract's stops); `bud_le`, `rcost_pre`, `hi_post`, `sc_hi`, `ok_stops` (`ok_term`'s stops from the contract's) | none |
| `ZeroTail` | 1063 to the return, no table | `zero_mid`: `ok_mid`'s `hZ` (`rw_head`, `zero_join`, `zip_head`, `ok_tail` or `cmp_tail`, `to_post` or `te_post`; the transcript at `zM0` from sumcheck's return) | as the parts |
| `OkTerm` | 93 to 1535 | `ok_term`: `ok_mid`'s `hX` discharged by `mid_term` (weights `wOut`, claim's limbs, `sumcheck_length`, the transcript from `ScPost`), `TmK`'s exits by `tmk_rw` (`rw_zero` for an empty zip), `hZ` by `zero_mid` | as the parts |
| `TableSumcheck.lean` | 0 to the return | `run` (`run_head`, `ok_term`), `total`, `total_image` | at the image |

Named hypotheses the parts take (each to be discharged at composition): `SumcheckC`, `NextScalarsC`, `ConstraintsC`, `FormEvalC`, `DotC`, `ClmulC`, `MemcpyGH`, `AffSpecT`, `DeallocSpecTC`, `HaltH`; the allocator's data words at `0xa0002008` (`d_ALLOCATOR_k.addr`) and `0xa0002010` (`d_c48_17b0761f_at8`); `env.alloc = AllocEnv.image`; and per part the frame reads, windows and alignment of the words it loads, stated in the executor's address forms. All are discharged in `total_image`, whose hypotheses are environment facts only: `env.alloc = AllocEnv.image`, `KeccakFData env`, `env.stackLimit.toNat % 8 = 0`, and in `env.data` `clmul`'s class mask at `0xa0000348`, the bound `0x0555555555555555` at `0xa0000388`, `TABLE_WIDTHS` at `0xa0001258` and `N_CONSTRAINTS` at `0xa0000a08` (`DataWords` of the template's words).

## Stop budgets (wave B2)

`alignSize 0 = 16`, so a stop stated at an allocation the code skips for a zero size (`vec![]`, a dangling pointer) asks for 16 bytes of `Room` that `tableSumcheckP` does not charge: with no table `P = 0`, and with an empty forms list the terminal's last table can end exactly at `τ + P`. Each allocation part's stop now carries its size's positivity (`0 < n` in `alloc_opts` and `pt_alloc`, `0 < T` in `wt_alloc` and `rw_head`, `0 < h` in `rw_alloc`, `0 < |forms|` in `fm_alloc`), proved in the branch that allocates, and `ok_mid`'s `hX` carries `0 < T`. With these, each stop's inequality follows from `Room τ P`, `PostRel` (sumcheck's drift `allocP (16 n)` against its peak `sumcheckP 4 n`) and the parts' tops: the options `τ + allocP (24 n)`, the point `g'.hi + alignSize (16 n)`, the weights `+ alignSize (16 T)`, the rows' buffer `+ alignSize (48 T)`, the rows `rtau`, the terminal `ttau`, each a prefix of `tableSumcheckP`'s sum.
