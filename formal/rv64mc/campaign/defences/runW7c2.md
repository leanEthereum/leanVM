# Defence: wave 7, track T3 (bus), batch 2: `bus::table_sumcheck` (54)

Base: 6e39b111e. Branch `formal/rv64mc-total-t3-2`, worktree `/home/devops/leanEthereum/leanVM-t3`. Head: eb3c58014. Commits: c225727b4 (Base, Ret, Ent), e7a471fd8 (Point), eb3c58014 (docs: ledger row, obligation, README, wip/README). Evidence: `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Bus.TableSumcheckT.Point` -> `Build completed successfully (4761 jobs).` (Point 9.9 s, Ent 8.5 s, Ret 2.4 s), no warning from these modules; no `sorry`, `axiom`, raised `maxHeartbeats` or `maxRecDepth` anywhere in them (`grep -rn 'sorry\|maxHeartbeats\|maxRecDepth' Rv64mc/Proof/Bus/TableSumcheckT` is empty). No existing statement changed: the diff adds four modules and edits `README.md`, `notes/total-status.md`, `campaign/wip/README.md`.

## Plan (written before proving)

The function (`crates/verifier/src/bus.rs`, `table_sumcheck`; template `Gen/Tmpl/Verifier/Bus/TableSumcheck.lean`, 517 instructions, frame `0x150` bytes, 13 saved registers in the `104` bytes below `top`) in the template's order:

| instructions | what | calls | loop |
| --- | --- | --- | --- |
| 0-43 | prologue; `n_rounds = max(table_log_heights)` | | L1 head 39 (cursor `x10`, measure the heights left) |
| 44-64 | `vec![None; n_rounds]` at `sp + 0xb8`; `sumcheck` into `sp + 0x90`; `Err` (`-1`) to 73 | from_elem Option (84), sumcheck (85) | |
| 65-110 | `point`'s buffer (`alloc(16 len)` or dangling), header at `sp + 0x90`, `reserve` | alloc (6), reserve (38), handle_error | |
| 111-140 | the challenges reversed into `point`; spills to the frame | | L2 head 133 (measure the challenges left) |
| 141-147 | `weights = vec![ONE; tables.len()]` at `sp + 0xb8` | from_elem E (58) | |
| 148-202 | the weights' products | `E::mul` (25), panic_bounds_check | L3 head 166 (variables left), L4 head 197 (heights left) |
| 203-232 | `rows = Vec::with_capacity(tables.len())` at `sp + 0xd0` (48-byte elements) | alloc, handle_error | |
| 241-311 | per (table, height): `point[..height].to_vec()`, `next_scalars(width)`, the push (never full: `grow_one`'s branch refuted, `rows.len < min(tables.len, heights.len) ≤ cap`) | alloc, memcpy (227), next_scalars (44), slice_index_fail, handle_error | L5 head 241 (pairs left) |
| 312-329, 481-488 | `transcript.checked()`; zip lengths | | |
| 330-454 | per (table, row, forms, weight): `n_constraints`, `constraints` into `sp + 0x90`, `dot`, `form_values` (alloc, reserve), `Form::evaluate` per form, `dot`, `E::mul` | 49, 145, 28, 6, 38, 146, 25 | L6 head 330 (tables left), L7 head 415 (forms left) |
| 455-480, 76-90 | the terminal check, the result into `sret`, the epilogue | | |

**Contract** (module `Proof/Bus/TableSumcheckT.lean`, parts under `Proof/Bus/TableSumcheckT/`):

- `PreT` (`Ctx` at the entry's `sp`): `sret` (`a0`) 24 bytes `InWin`, 8-aligned, at or above `sp + 32` (so apart from the four stack arguments and `Owned`), apart from the transcript and its proof; the transcript (the stack word at `sp + 24`) `TranscriptAtT`, `OwnedT`, at or above `sp + 32`; `tables` (`a1`, `a2` elements of 80 bytes) none or `InWin`, 8-aligned; `table_log_heights` (`a3`, `a4`) none or `InWin`, 8-aligned; `bus_forms` (`a5`, `a6` elements of 24 bytes) none or `InWin`, 8-aligned and below `NEXT`, each a `VecT` of 24-byte `Form`s with `FormsT` of its buffer; `constraint_powers` (`a7`, `t3`) and `form_powers` (`t4`, `t5`) `Owned` and none or `InWin`, 8-aligned; `equality_point` (`t6`, length at `sp + 0`) none or `InWin`, 8-aligned.
- `PostT`: the transcript `TranscriptAtT`, `OwnedT` again, its proof's address kept, and unless `sret` holds `Err` (`-1`) `RowsT`: `VecT` of 48-byte rows, the buffer fresh unless the capacity is `0`, each row's point (`+0`) and values (`+24`) a `VecT` of `E`s. `Out`: `sret`'s 24 bytes, the sponge, the stream offset.

**Cuts and invariants**: every part keeps `BaseM` (`SavedT.MemOk` with the 13 slots and `Out`; the transcript `TranscriptAtT` and its proof's address), carried across a call by `base_call` (the callee writes at most frame words below the slots, words allocated since the entry, the sponge and the stream offset) and across stores by `base_slot` (frame) and `base_fresh` (allocated since the entry). The arguments' facts are stated on the entry's memory `m` and read through `keep_low` (every word below `NEXT` at the entry is kept: nothing the function or its callees write lies there, since `sret` and the transcript are at or above `top`). The frame's spilled words are named in each part's invariant as `SavedT.Saved` lists. Each loop is a `Total.loop` with the items left as the measure.

**Callee posts each part uses**: from_elem Option's `ClonePostT` (`VecT` 24, length, fresh) for `sumcheck`'s `eq_factors` (`inWindow` from `BufT`); `sumcheck`'s `PostT` (transcript kept; challenges `VecT` of `n_rounds`); `alloc`'s `AllocPost` (fresh); `reserve`'s `ReservePost` (capacity already enough: header kept) and `VecT`; from_elem E's `ClonePostT` (weights `VecT`, length `tables.len()`); `next_scalars`' `PostT` (transcript kept, `OkVec`); `constraints`' `PostT` (`VecT`, so `dot`'s slice); `n_constraints`' post (unused but the value).

## Decisions

### D1. The contract (`TableSumcheckT/Base.lean`)

- **What**: `Ctx` (the entry's facts, a structure so the executor leaves it whole), `PreT := Ctx env (regs .x2) regs m`, `RowsT`, `PostT`, `Out`, `specT`, `Mem`/`BaseM` (13 slots, transcript), and the lemmas `keep_low`, `keep_args`, `keep_args4`, `base_call`, `base_callF`, `tr_keep`, `base_store`, `base_slot`, `base_fresh`, `owned_sp`, `slot_apart`.
- **Why**: one frame invariant for every part, carried by lemmas (lesson of batch 1: callee contracts' bookkeeping out of the executor). `sret` and the transcript at or above `top + 32` make every argument word below `NEXT` at the entry, and the four stack arguments, untouched by the function and its callees (`keep_low`, `keep_args`), so the slices' facts stay on `m`. `bus_forms` below `NEXT` (not just `Owned`) for the same reason: its `Form`s are read after calls that write the sponge.
- **Claims (Pre at the one site)**: `walk` (42) step 284 (`sites2.py tableSumcheck`): `sret = sp + 0x2c0` (walk's frame: `InWin`, aligned, `top + 32 ≤ sret`), transcript `sp + 0x98` (walk's, stored at `sp + 0x18`: `top + 32 ≤ T`; its `TranscriptAtT`/`OwnedT` are walk's own obligations, as for `sumcheck`); `sret` apart from the transcript (`0x2c0 ≥ 0x98 + 360`) and from the proof (main's frame); `tables`, `table_log_heights` from the `Layout` (`x15 = *(sp+0x208)`, `x13 = *(sp+0x280)`: vectors, so `BufT`); `bus_forms` (`*(sp+0x78)`, `*(sp+0x80)`) `verify_bus_balance`'s result: needs its post to give `VecT` of each `Vec<Form>` with `FormsT` and the outer buffer below `NEXT` (obligation for 48); `constraint_powers`, `form_powers` (`x27`, `x24`, `x19`, `x20`: the split of `powers`' vector: `Owned` by `BufT`/`Live`, a suffix of it likewise); `equality_point` (`x18`, length `*(sp+0x88)`): bus's point, a vector. Argued from the template, not proved (walk is not total).
- **Use of `PostT` by `walk`** (template steps 285 to 381): the tag at `sret` (`-1` is `Err`, step 289); then for at most six rows it reads row `+0x20`/`+0x28` (values' pointer, length) and `+0x8`/`+0x10` (point, cloned by `Vec<E>::clone` (55), `CloneSpecT` asks `BufT`): `RowsT`'s per-row `VecT`s; `RowsT`'s fresh rows buffer keeps the row headers apart from `claims`' buffer, which walk writes in the same loop. The values' buffer is only read (its contents are values), so `NextScalarsT.OkVec`'s `VecT` (no freshness) suffices. After, walk calls `sample` and `Transcript` methods: `PostT`'s `TranscriptAtT`, `OwnedT`, proof address.

### D2. The epilogue (`Ret.lean`): `base_out` (a store into `sret` keeps `BaseM`, by `Apart`), `ret_ok` (instruction 76 to the return, `PostK`).

### D3. The maximum and `sumcheck` (`Ent.lean`)

- `l1`: `Total.loop`, measure `len - j` (heights left), the cursor's exit test refuted by toNat arithmetic. `max_ok`: the three entry paths (`len = 0`, `len = 1`, the loop from `j = 1`).
- `sc_ok`: one executor run over `from_elem::<Option<E>>` and `sumcheck`. `sumcheck`'s pre and post are sealed (`ScPre`, `ScPost`, `@[irreducible]`, `sc_seal`) and discharged by `scpre_of` (transcript from `BaseM` after `base_callF` across `from_elem`; `eq_factors` from `from_elem`'s `ClonePostT` `VecT` by `eqf_ok`). `err_ok`: three stores into `sret`, `base_out3`, `ret_ok`.
- **Callee pre discharged**: `FromElemOptPreT` (frame slot `sp + 0xb8`, element `sp + 0xd0`) by the closer; `SumcheckT.PreT` by `scpre_of`: the obligation "`table_sumcheck` (54, step 59) passes its fresh `Vec<Option<E>>`" (`notes/total-status.md`, `sumcheck`'s obligations) is discharged there.

### D4. The point (`Point.lean`)

- `pt1_ok` (65 to `reserve`'s return, 111): `alloc` (`mono_stop` to `AbortStop`), `reserve` sealed (`RsPre`, `RsPost`, `rs_seal`), its pre by `rspre_of`, its post by `rs_after` (the capacity is already `n`, so `ReservePost` keeps pointer and capacity, length `0`). `S111`.
- `pt2_ok` (111 to 133 or 142): the ten spills (`spill`, `spill_ok`), the count `((16 n - 16) >> 4) + 1 = n` (`count_eq`). `l2`: `Total.loop`, measure `N - j`, exit by `rev_ne`.
- **Executor notes**: two kernel "deep recursion" failures came from `omega` over `simp only [BitVec.toNat_add, BitVec.toNat_ofNat]` with large literals and `x.isLt`; fixed by stating the two `toNat` equations separately (`rev_ne`, `count_eq`). `refine hok _ _ ⟨…⟩` with the memory left to unification hit `maxRecDepth`; fixed by giving the memory (`spill …`) and quantifying the continuations over `P`. No raised `maxHeartbeats`, no `maxRecDepth` option.

## Not done

`table_sumcheck` (54) is **not total**: its main theorem, `Table` instance and ledger row are not written. Committed and building: the parts above, instructions 0 to 142 (prologue, maximum, `sumcheck`, `Err`, point, reversal, epilogue). Left, with the plan's cuts (each one or two executor runs):

1. 142 to 202: `from_elem::<E>` into `sp + 0xb8` (`ClonePostT`: weights `VecT`, length `tables.len()`, fresh), the outer loop over the point's `N` variables (head 166; `variable == eq len` → `panic_bounds_check`; `eq[variable]` read by `Ctx.eq`), the inner loop over the heights (head 197; `log len - 1 ≥ weights.len()` → panic, so every `weights[index]` is in the fresh buffer), `E::mul` (post values only) and two stores into the weights' buffer per pass (`store2`). Measures: variables left, `x22 / 8`.
2. 203 to 232: `rows` (`alloc(48 len)`, no overflow check in the code: `Ctx.tab`'s `InWin (80 len)` bounds it), header at `sp + 0xd0`; zip length.
3. 241 to 311 (loop head 241, pairs left): `point[..height]` (`slice_index_fail` unless `height ≤ N`), `alloc(16 height)` (check, `handle_error`), `memcpy` from the point (`CopyPreT`: source `PointOk`, destination fresh), `table.width()` from the static table `d_c48_a47cc263` (index `≤ 5` checked; needs a new environment fact `widths table (InData)`, `DataRef.InData env [(L.d_c48_a47cc263, d_c48_a47cc263_words)]`), `next_scalars` into `sp + 0x90` (seal it like `sumcheck`; `NextScalarT.PreT` from `BaseM`), `Err` → `sret`, the push: `grow_one`'s branch refuted (`rows.len < min(tables.len, heights.len) ≤ cap`), six stores into the rows' buffer. Invariant: `RowsT`'s per-row `VecT` for the rows written (the values' `VecT` moved from `sp + 0x90` by its three words).
4. 312 to 330, 481 to 488: `transcript.checked()` (byte at `T + 352`), zip lengths.
5. 330 to 454 (loop head 330; inner 415): `n_constraints` (pre `True`), cursor checks (`slice_index_fail`), `constraints` into `sp + 0x90` (`ConstraintsT.PreT`: its `SliceT` from the row's values `VecT`: discharges `notes/total-status.md`'s obligation for 54 step 365), `dot` (needs a two-length variant of `DotSafeT.dotSafe`: `DotOwnT.specT` at `elemsAt` of each slice, as the lengths may differ and `dot` then aborts), `form_values` (`alloc`, `reserve`), `Form::evaluate` per form (`FormEvaluateT.PreT` from `BusFormsT` and `keep_low`), `dot`, `E::mul`.
6. 455 to 480: the terminal check, `Ok(rows)` or `Err` into `sret`, `ret_ok`.
7. The main theorem `kept` (`rv_autoT` to instruction 29, `E29`, then the parts), `total` (`PostT` from `PostK` by `OwnedT.of_next`), `Table/BusT7c2.lean`, the ledger row, README.

Where to look hardest (for what is committed): `Ctx.forms` (below `NEXT`) and `Ctx.hS`/`hT` (`top + 32`) against what `walk` and `verify_bus_balance` can give; `RowsT` against walk's loop.

# Session 2

Base: eb3c58014. Branch `formal/rv64mc-total-t3-2`, worktree `/home/devops/leanEthereum/leanVM-t3`. Scratch drafts in `scratchpad/runW7c2s2/` (never under `Rv64mc/`). Commits so far: 9cc8f3626 (W).

## D5. The weights (`W.lean`, instructions 142 to 202)

- **What**: `w0_ok` (from_elem::<E> into `sp + 0xb8`, the spill of `tables.len()` at `sp + 0x50`, `W + 8` at `sp + 0x68`, to the outer head 166 or, with `N = 0`, to 203), `l3` (outer loop, `Total.loop`, measure `N - v`), `l4` (inner loop, measure `len - j`), `nx_ok` (163 to 166/203), `wstep` (one weight's `E::mul` and its two stores keep every memory fact), `pok_of_vec` (a `ClonePostT` vector as a `PointOk`), `FW.store`, `last_eq`. New invariants: `WW` (the frame words `sp + 0x50`, `sp + 0xc0`, `sp + 0xc8`: `tables.len()`, `W`, `tables.len()`), `S203`, `L3`, `L4`. The weights are described by `PointOk env m M W tables.len()` (a fresh buffer of `16 len` bytes unless empty), reused from the point.
- **Why**: the bounds checks are what make the stores safe: `x8 == eq.len()` aborts (167), so every variable read is below the equality point's length (`L3`'s `v ≤ eq.len()`, strict after the test); `len - 1 ≥ weights.len()` aborts (197), so every weight index `j ≤ len - 1 < tables.len()` lies in the fresh buffer. `L4`'s weight cursor is stated `tables.len() = 0 ∨ x25 = W + 8 + 16 j` because `from_elem`'s post says nothing of the dangling pointer when `tables.len() = 0`; the disjunct is resolved after the test at 197.
- **Claims**: `l3` raises `maxHeartbeats` to `1000000` (comment in the file): the executor's window side goals at the equality point's loads fail (only a bit-vector disequality from 167 bounds the variable) and are closed after it; the declaration fails at 600000 and passes at 800000 (`lake env lean` on the draft with each value). Exposing the point's window facts to the executor made it slower (fails at 800000), so they stay sealed.
- **Evidence**: `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Bus.TableSumcheckT.W` -> `Built Rv64mc.Proof.Bus.TableSumcheckT.W (40s)`, `Build completed successfully (4787 jobs).`, no warning from the module.

## D6. The rows' set-up (`R.lean`, instructions 203 to 240), commit 7bfb8e046

- **What**: `r0_ok` from `S203` to the rows' loop head (`L5` with `0` rows) or, with no pairs, to 312 (`S312`). New: `Saved.store`, `Saved.keep'` (the `SavedT.Saved` list kept by a store at another offset, by pointwise agreement), `frCs`/`frVs`/`FR` (one `Saved` list for the frame words the rest reads: `FW`'s but `sp + 0x80`, `sp + 0x88`, which the rows' loop reuses, then `WW`'s), `fr_of`, `FR.keep`, `RH` (rows' header at `sp + 0xd0`), `RowsOk` (the rows' buffer: none, or a window, aligned, allocated since the entry, `48 L < 2^63`, and the first `n` rows' point and values each `VecT`), `hdr3`, `mul48`, `RowsOk.mono0`, `S312`, `L5`.
- **Why**: `RowsOk` is what `RowsT` needs at the end (`VecT` of the header from `RH`, the buffer fresh, each row's two vectors), stated on the rows' buffer instead of `sret` so the loop can extend it. `48 L < 2^63` comes from `Ctx.tab` (`InWin (80 L)`); the code has no overflow check of its own.
- **Evidence**: `lake build Rv64mc.Proof.Bus.TableSumcheckT.R` -> `Built ... R (3.8s)`, `Build completed successfully (4789 jobs).`

## D7. The rows' loop, first half (`RA.lean`, instructions 241 to 263), commit b349ad165

- **What**: `ra_ok` from `L5` (pair `k`) to 264 (`S264`): the height `h` (`slice_index_fail` unless `h ≤ N`), the size check (`ovf16`, a copy of `SelectorPoint.ovf`, to avoid importing a partial-proof module), `alloc(16 h)` and `memcpy` from the point, or the dangling pointer when `h = 0`. `PQ` (the copy: none, or aligned, in the heap above the rows' buffer, below `NEXT`), `RowsOk.keep` (rows kept by a memory agreeing below `NEXT`), `fk` (the frame's words kept).
- **Callee pre discharged**: `memcpy`'s `CopyPreT false` (destination fresh from `alloc`, source the point with `h ≤ N`, apart since the point lies below `NEXT` at the call); `alloc`'s `AllocPre` (`16 h < 2^63` from the size check).
- **Evidence**: `lake build Rv64mc.Proof.Bus.TableSumcheckT.RA` -> `Built ... RA (8.6s)`, `Build completed successfully (4791 jobs).`

## D8. The rows' loop, second half: parked (`campaign/wip/TableSumcheckRB.lean`)

- **What**: `ns_seal` (`next_scalars` sealed as `NsPre`/`NsPost`), `nspre_of` (its precondition at the call, slot `sp + 0x90`, from `BaseM`), `push6`/`push6_ne`/`push6_get`/`push6_next` (a row's six stores), `push_ok`/`push_ok'` (a row pushed, point `(h, Q, h)` and the values' header copied from `sp + 0x90`, extends `RowsOk` to `k + 1`), `base_push6`, `Saved.keepOut` (frame words outside `next_scalars`' slot kept), `E473` (the `Err` exit's state), `S481` (after the last pair), `S270`, and `rb2_ok` (270 to the head 241, the exit 481, or `Err` at 473; `grow_one`'s branch refuted by `rows.len = k < L = cap`).
- **Obstacle**: every lemma checks and `rb2_ok` elaborates, but its last two bullets (`refine hnext ...`, `refine hend ...`) make the kernel fail with `deep recursion detected` after 140 s at 26 GB; with them replaced by `sorry` the file checks in 9 s. Suspects, not yet bisected (each try costs 140 s and 26 GB, near the host's cap): the `set Y0 := push6 ...` let against the goal's unfolded stores, or `rfl`/`decide` inside them. A next attempt should state the facts on the goal's memory term as the executor writes it (no `set`), and bisect the two `refine`s piece by piece with a `timeout` and the memory watched.
- **Executor notes**: a window side goal at the load of the transcript's address (`top + 24`) failed slowly until `(hC.lts _).2.2` (`top + 32 ≤ 0xc0000000`) was in the context; a hypothesis `tr m top` and the executor's `m.getMem (top + 24#64)` are different `omega` atoms (state such facts with the unfolded form).

## Not done (Session 2)

`table_sumcheck` (54) is **not total**. Committed and building: instructions 0 to 263 and the epilogue (`Base`, `Ret`, `Ent`, `Point`, `W`, `R`, `RA`). Left, in order:

1. `rb1`, 264 to 270 (`S264` to `S270`): the table's kind `[T + 80 k + 72]` (window from `Ctx.tab`, `k < L`), `5 <u kind` aborts (`panic_bounds_check`), the width's address `data + 8 kind` in the static data (`hW.data_ok` on `hdata`'s pair `kind`, as `TableT.nConstraints_total`); the run to 270 alone was checked (one goal, 3 s).
2. `rb2_ok` (parked, above): the kernel failure.
3. The rows loop: `Total.loop` on `∃ k, n = min L hlen - k ∧ L5 ... k`, composing `ra_ok`, `rb1`, `rb2_ok`; `hnext` from the induction hypothesis.
4. The `Err` exit from 473 (`E473`): `[sret + 8] = x26`, `[sret + 16] = x21`, `[sret] = -1`, then `ret_ok` (as `Ent.err_ok`).
5. 312 to 330 and 481 to 488: `transcript.checked()` (byte at `tr + 0x160`), the zip length `min(L, rows.len, forms.len, weights.len)`; with `checked = false` straight to `Ok(rows)` (464 to 470).
6. The terminal loop 330 to 454 (`n_constraints`, `constraints` into `sp + 0x90`, two `dot`s, `form_values`, `Form::evaluate` per form, `E::mul`): the plan of session 1, item 5, stands.
7. The final check 455 to 480, `Ok(rows)` from `RH` (header) and `RowsOk` (each row's `VecT`, the buffer fresh) into `sret` gives `RowsT`; then `kept`/`total`, `Table/BusT7c2.lean` (new environment fact `DataRef.InData env [(L.d_c48_a47cc263, d_c48_a47cc263_words)]` in the legend), the ledger row `yes`, obligations, README, and 54's entry removed from `campaign/wip/README.md`.

Session 2 head: see the final commit below (docs and the parked draft).

Session 2 commits: 9cc8f3626 (W), 7bfb8e046 (R), b349ad165 (RA), eeb0a1937 (docs: ledger row, README, wip README, the parked `TableSumcheckRB.lean`). Head: eeb0a1937. Evidence for the whole: `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Bus.TableSumcheckT.RA` (imports R, W) -> `Build completed successfully (4791 jobs).`, no warning from these modules; `grep -rn sorry Rv64mc/Proof/Bus/TableSumcheckT` is empty. No existing statement changed (`Base.lean` untouched). Where to look hardest: `W.l3`'s raised `maxHeartbeats` (1000000, justified in its comment and the commit message); `RowsOk`'s and `L5`'s invariants against what the terminal loop and `RowsT` need; `R.r0_ok`'s use of `Ctx.tab` for `48 L < 2^63` (the code does not check it).

# Session 3

Base: eeb0a1937. Branch `formal/rv64mc-total-t3-2`, worktree `/home/devops/leanEthereum/leanVM-t3`. Scratch drafts in `scratchpad/runW7c2s3/` (never under `Rv64mc/`). Commits: 2c0488b78 (RB), 470215194 (RL), cdc1e0c0f (TF), 3792ddfb1 (DotSafe2T), aa63c8ed2 (docs, head).

**Memory cap.** `ulimit -v 25165824` makes every `lake env lean` abort at start on this host ("failed to create thread: Resource temporarily unavailable": Lean reserves more address space than it uses). Every Lean command instead ran under a watchdog (`scratchpad/runW7c2s3/chk.sh`, `build.sh`) that polls the RSS of this worktree's `lean` processes each second and kills one above 24 GB; it fired on each runaway bisection step below (killed at 25.2 to 26.2 GB, about 90 s), never on a real check.

## D9. The kernel runaway of `rb2_ok` (session 2's D8): found and fixed (`RB.lean`, 2c0488b78)

- **What**: bisected with `sorry` placeholders (each step a full file check, 9 s when fine): every conjunct of `hnext` and of `hend` checks except the one on `x27` in `S481` (`R .x27 = regs .x12`), whose register is a load from the pushed memory. On the goal `Tactic.rf ... .x27 = regs .x12`, `simp only [Tactic.rf]`, `dsimp only [Tactic.rf]`, `unfold Tactic.rf`, `change ... ; exact`, `exact h56` all run away (elaboration, not only the kernel: no message before the kill); `rw [Tactic.rf]` and `rw [Tactic.rf_get_x27]` close it in no time. The draft's `set Y0 := push6 …` was not the cause; it is replaced by `generalize` of the store chain to a variable `Y` anyway (the later facts are about `Y`).
- **Lesson** (for the campaign): read a register of the executor's register file by `Tactic.rf_get_x<k>`, never by `simp only [Tactic.rf]` / `rfl` / `exact` against a different term, when its value is a `getMem` (the unifier unfolds `getMem` instead of the register file). Likewise `assumption` among several `M.getMem (top + c) = v` hypotheses hit `maxRecDepth` (TF's `hTC`); name the hypothesis.
- **`rb1_ok`** (264 to 270): the kind `[T + 80 k + 72]` (window from `Ctx.tab`), `5 <u kind` aborts, `shl3`, the width's address `hdata`'s pair `kind` by `hW.data_ok`. New hypothesis of the part: `hdata : DataRef.InData env [(L.d_c48_a47cc263, d_c48_a47cc263_words)]` (the main theorem will carry it; a new legend entry).
- **Evidence**: `lake build Rv64mc.Proof.Bus.TableSumcheckT.RB` -> `Build completed successfully (4793 jobs)`, RB 8.6 s.

## D10. The rows loop and the `Err` exit (`RL.lean`, 470215194)

- `l5`: `Total.loop` on `∃ j, k = min L hlen - j ∧ L5 … j`, each pass `ra_ok`, `rb1_ok`, `rb2_ok`; the exit continuation is taken for every row count `n` (`∀ n, S481 … n → …`): the rest needs only `n ≤ L` (`RowsOk`), not `n = min(L, hlen)`.
- `err473_ok`: `[sret + 8] = x26`, `[sret + 16] = x21`, `[sret] = -1` (`base_out3'`, the stores' order), `ret_ok`.
- **Evidence**: `lake build Rv64mc.Proof.Bus.TableSumcheckT.RL` -> `Build completed successfully (4795 jobs)`.

## D11. Before and after the terminal loop (`TF.lean`, cdc1e0c0f)

- `z481_ok` (481 to 488) and `z312_ok` (312 to 314) to `S315` (instruction 315: the zip length so far `≤ L, ≤ n, ≤ forms.len`, `sret` in `x13`, the transcript's address in `x10`, and `x27 = 0 ∨ x12 = tables`); `S481` gained `R .x12 = regs .x11` (the tables' pointer, which the terminal loop reads before reloading it). `z630_ok` (315 to 329): the byte `checked` at `tr + 0x160` (window from `TranscriptAtT`), `0` to `Ok(rows)` (928), the zip with the weights' length, `0` to the end (457), else to the loop's head `L6` (instruction 330) after the store of `W` at `sp + 0x70` (which overwrites `FR`'s equality-point word: the loop's frame list is `tcCs`/`tcVs`).
- `L6` (head, table `t < Z`): `x8 = RP`, `x11 = W`, `x12 = tables`, `x26 = 0x7ffffffffffffff8`, `t`, `Z ≤ L, n, forms.len`, `BaseM`, `tcCs`, `RH`, `RowsOk n`, `PointOk W L`. Not in it, on purpose: the constraint powers' offset `x20` (the body checks `x20 + nc` for overflow and against the length, 690 to 696) and the accumulator `x13`, `x14` (values only).
- `fin_ok` (457 to 480): the target comparison; `Err` (`[sret + 8] = 14`, `[sret] = -1`) or `ok928_ok`: `Ok(rows)` from `RH` into `sret`, `RowsT` by `rowsT_of` (from `RowsOk`, the header's three words, `hW.next_ge` for the pointer's `0x10000000 ≤`).
- **Evidence**: `lake build Rv64mc.Proof.Bus.TableSumcheckT.TF` -> `Build completed successfully (4797 jobs)`.

## D12. `dot` on two lengths (`Proof/Multilinear/DotSafe2T.lean`, 3792ddfb1)

- **What**: `PreS2` (each slice owned by the caller, none or in a window and aligned, lengths independent) and `dotSafe2` (`HoldsT … PreS2 True`) from `DotOwnT.specT` at `elemsAt` of each slice, as `DotSafeT.dotSafe` does for one length. `#print axioms` pinned.
- **Why**: the terminal loop's two `dot` calls (`constraint_powers[x20..x18]` with the constraints' values; `form_powers` with the forms' values) pass slices whose lengths the code does not compare; `dot` itself asserts it (`assert_failed`, an abort).
- **Evidence**: `lake build Rv64mc.Proof.Multilinear.DotSafe2T` -> `Build completed successfully (4489 jobs)`.

## Not done (Session 3)

`table_sumcheck` (54) is **not total**. Committed and building: every instruction but the terminal loop's body (330 to 454). Left, in order:

1. The terminal loop body, `L6 … t` at 330 to `L6 … (t + 1)` at 330 or `SF` at 457 (`Total.loop`, measure `Z - t`). Per pass (template, pc = 2 × instruction): 660 to 686 the accumulator's spill (`sp + 0x80`, `0x88`), the weight `W + 16 t` (`PointOk W L`, `t < L`), the kind `[tables + 80 t + 72]`, `n_constraints` (pre `True`); 688 to 696 the constraint powers' range `[x20, x20 + nc)` checked against `[sp + 0x30]` (497 aborts); 698 to 730 the row `RP + 48 t` (`t < n`), `forms[t]` (`t < forms.len`, `BusFormsT`), `constraints(sp + 0x90, kind, row values)` (`ConstraintsT.PreT`: its `SliceT` from `RowsOk`'s values `VecT`, discharging the obligation for 54 step 365); 732 to 742 `dot(cp + 16 x20, nc, constraints' ptr, len)` (`DotSafe2T.dotSafe2`; the first slice owned and in a window as a part of `Ctx.cp`'s `ESl`); 746 to 800 `form_values`: the size check (451 handle_error), `alloc(16 cnt)` or dangling, header at `sp + 0x90`, `reserve` (capacity already `cnt`: `Point.lean`'s `rs_after` pattern); 806 to 850 the inner loop over the forms (`Form::evaluate` per form, `FormEvaluateT.PreT` from `BusFormsT` and `keep_low`; two stores per form into the fresh buffer); 852 to 898 `dot(fp, fp_len, fv, cnt)`, `E::mul`, the accumulator, the reloads (`sp + 0x48`, `0x50` (written with `Z` at 766), `0x70`). Cut it into parts of one or two calls each, with the inner loop its own `Total.loop`.
2. The main theorem `kept`/`total` (`rv_autoT` to instruction 29, `E29`, then the parts: `max_ok`, `sc_ok`/`err_ok`, `pt1_ok`, `pt2_ok`/`l2`, `w0_ok`/`l3`/`l4`/`nx_ok`, `r0_ok`, `l5`, `err473_ok`, `z481_ok`/`z312_ok`, `z630_ok`, the loop, `fin_ok`, `ok928_ok`), `PostT` from `PostK`; `Table/BusT7c2.lean` with the new environment fact `DataRef.InData env [(L.d_c48_a47cc263, d_c48_a47cc263_words)]` in the legend; the ledger row `yes`, obligations, README, and 54's entry removed from `campaign/wip/README.md` (its file is already gone).

Where to look hardest: `L6`'s contents against what the loop body needs (it is my reading of the template, not yet used by a proof); `S481`'s new `x12` conjunct; `l5` taking the exit for any `n`.

# Session 4

Base: aa63c8ed2. Head: a52f9ceec. Branch `formal/rv64mc-total-t3-2`, worktree `/home/devops/leanEthereum/leanVM-t3`. Scratch drafts in `scratchpad/runW7c2s4/`. Every Lean check ran under `campaign/scripts/lean-check.sh` (copied from the main checkout; resident-memory watchdog). Commits: ebf50368c (TA), 2ce0bb469 (TB, ConstraintsOwnT), 07d485ec2 (TC).

`L6` checked against the body (template instructions 330 to 449): it holds what the body reads (`x8` rows, `x11` weights, `x12` tables, `x26` bound, `x22`, `x27`; the frame words `tcCs`; `RH`, `RowsOk`, `PointOk W`). The body overwrites only frame words outside `tcCs` and `RH` (`sp + 0x50, 0x60, 0x68, 0x78, 0x80, 0x88, 0x90..0xa8`), and reloads `x8, x11, x12, x26, x27` at 443 to 448, so `L6` is re-established at the back edge. `x20` (the constraint powers' offset) need not be in it: 344 to 348 check `x20 + nc` for overflow and against the length on every pass.

## D13. What a pass keeps (`TA.lean`)

- `PM` (BaseM, `tcCs`, `RH`, `RowsOk`, `PointOk W`), carried by `pm_call` (a call writing at most the slot `[sp + 0x90, sp + 0xa8)` and fresh memory: `constraints`, `reserve`, and every `out = False` callee), `pm_slot` (frame stores outside `PM`'s words), `pm_buf` (stores into the pass's buffer, above the rows' buffer; `RowsOk.keepR`, rows kept by agreement on the rows' buffer only, since after `alloc` the buffer lies below `NEXT`).
- `ta_ok` (330 to 349): spills, weight, kind, `n_constraints`, the range checks (`slice_index_fail`). `nowrap`: an unsigned `a ≤ a + b` means no wrap.

## D14. The constraints and their `dot` (`TB.lean`), and `ConstraintsOwnT`

- `tb_ok` (349 to 372). `Table::constraints`' pre (`cspre_of`): `sret = sp + 0x90` (frame), the columns `SliceT` from the row's values `VecT` (`row_slice`, from `RowsOk`, `t < n`): discharges the obligation for 54 step 365 in `notes/total-status.md`.
- **Finding**: `dot`'s precondition (`DotOwnT.PreT`, via `DotSafe2T.PreS2`) asks every slice `Owned`, empty or not; `ConstraintsT.PostT` says nothing of the empty result's pointer (`BufT` with capacity `0` leaves it free), so the call could not be discharged from it. Added `Proof/Layout/ConstraintsOwnT.lean`: a second contract whose post adds `len = 0 → ptr = 8` (the dangling pointer the template stores), proved over the template (the same proof as `ConstraintsT.total`, the new conjunct closed by the executor), with `specT_of` back to `ConstraintsT.SpecT`. No existing statement changed.
- The constraint powers' range (`cp_slice`): from `Ctx.cp` and the checked `x20 + nc ≤ len`.

## D15. The forms' values' buffer (`TC.lean`)

- `tc_ok` (372 to 415 or 427): the size check (`ovf16`), `alloc` or dangling, header, `reserve` (`rs_keep`: capacity already `cnt`, pointer and length kept), to `L7` (forms' loop head, `j = 0`) or `S427` (no forms). `FormsOk` (the forms `t` from `BusFormsT` on the entry's memory, `forms_ok`), `BufOk` (the buffer fresh, above the rows' buffer).
- **Executor notes**: `rw [Transcript.getMem_setMem_off (by decide)]` and `keep_k _ (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)` each ran away (21 to 26 GB): the second because `simp only` puts `% 2^64` of large literals in an `omega` goal; prove each `toNat` by `tn` separately, give addresses explicitly, use `simp (disch := decide) only [getMem_setMem_off]`.
- `BufOk`'s empty case is `c = 0 ∧ B = 8` (f8786789d): the second `dot` (TE) asks the forms' values' slice owned even when empty; `TC` shows the reloaded pointer is the stored dangling `8` (`rs_keep`).

## D16. The forms' values (`TD.lean`, 59319bb83)

- `l7`: `Total.loop` with the forms left, per form `Form::evaluate` and two stores (`pm_buf`). `fepre_of`: `FormEvaluateT.PreT` from the form's `FormT` on the entry's memory (`BusFormsT` via `forms_ok`), transferred by `keep_low` (everything read lies below the entry's `NEXT`); the terms `Owned` by `Live`, `TermsW` from each term's monomial `VecT`; the column `TabW` from the row's values (`row_slice`). This discharges, for 54 (step 420), the `Form::evaluate` obligation of `notes/total-status.md` (the 48 half stays open; the entry is not struck).
- **Executor note**: stepping instruction 426 (`x12 = [sp + 0x60]`) right after the two stores at symbolic addresses `x24 - 8`, `x24` never finished (well under the memory cap, over 200 s). `l7` stops at 426 (`S426`) and `x426_ok` steps the load from a memory variable.

## D17. A pass's end and the loop (`TE.lean`, 8e94259c1)

- `te_ok` (427 to 449): `dot(fp, fp_len, B, c)` (`dotSafe2`: the form powers from `Ctx.fp`, the buffer from `BufOk`), `E::mul` (post dropped), the reloads; to `L6 (t + 1)` or `SF`. `l6`: `Total.loop` over `Z - t` composing `ta_ok`, `tb_ok`, `tc_ok`, `l7`, `x426_ok`, `te_ok`.
- **Evidence** (all session 4): `campaign/scripts/lean-slot.sh --timeout 1200 lake build Rv64mc.Proof.Bus.TableSumcheckT.TE` -> `Build completed successfully (4847 jobs).` (TA 4.3 s, TB 7.7 s, TC 8.1 s, TD 7.8 s, TE 3.4 s); `lake build Rv64mc.Proof.Layout.ConstraintsOwnT` -> `Build completed successfully (4583 jobs).`, its `#print axioms` pinned. No `sorry`, no raised `maxHeartbeats` in the new modules; no existing statement changed.

## Not done (Session 4)

`table_sumcheck` (54) is **not total**: every instruction has its part (0 to 517), the main theorem is left. Head: see the final commit (`docs(formal): ...`). Left, in order:

1. `kept : HoldsT env p i need (PreT env) (PostK env) Out (Stop := AbortStop)`, as `SumcheckT.kept` does: `rv_autoT hp stop [0?] with [hL, hlim]` to get `hC : Ctx` (here `PreT` is `Ctx` itself, so possibly one `hpre`), then build the continuations from the end backwards: `fin_ok`, `ok928_ok` (TF); `l6` (TE, applied at `t = 0` via `∃ t, k = Z - t ∧ L6 … t`); `z630_ok` (its `hloop` is `fun Z R M h => l6 … _ R M ⟨0, rfl, h⟩`); `z481_ok`, `z312_ok`; `err473_ok`; `l5` (RL) with `rb*`; `r0_ok`; `w0_ok`, `l3`, `l4`, `nx_ok` (W); `pt1_ok`, `pt2_ok`, `l2` (Point); `sc_ok`, `err_ok`, `max_ok`, `l1` (Ent); then `rv_symT hp stop [58]` from the entry and prove `E29` (`KRegs`, the saved registers' stores give `Mem` with `slotCs`/`slotVs`, `BaseM`'s transcript by `TranscriptAtT.frameF` as in `SumcheckT.kept`, `F1`). Contracts it needs (Table side): `from_elem` Option (84), `sumcheck` (85), `alloc` (6), `reserve` (38), `handle_error`, `from_elem` E (58), `E::mul` (25), `memcpy`, `next_scalars` (44), `n_constraints` (49), `ConstraintsOwnT` at 145 (new `Table` theorem from `ConstraintsOwnT.total` and `LayoutT2.jumpConstraints`), `dot` (28, `DotT2.dotOwn`), `Form::evaluate` (146), `slice_index_fail`, `panic_bounds_check`; `grow_one` is never reached (refuted in `rb2_ok`).
2. `total : specT` from `kept` with `Isa.TContract.mono`, `OwnedT` from `PostK`'s `TranscriptAtT` and the frame (`OwnedT.of_next`), as `SumcheckT.total` does with its `out_miss`.
3. `Table/BusT7c2.lean` (hypotheses: `hnext`, `hend`, the clmul table, the N_CONSTRAINTS table, `DataRef.InData env [(L.d_c48_a47cc263, d_c48_a47cc263_words)]` as a new legend entry), the ledger row `yes`, the `Form::evaluate` obligation's 54 half, README, 54's entry removed from `campaign/wip/README.md`.

Where to look hardest: `ConstraintsOwnT` (a second contract; its post conjunct closed by the executor in the non-jump case); `pm_call`'s slot bound (bytes `[sp + 0x90, sp + 0xa8)`, `constraints`' `SretVecOut` and `reserve`'s `GrowOut` both inside); `BufOk`'s change; the older modules (Base, Ent, Point, Ret) have lines over 120 columns (not changed here).

# Session 5

Base: a52f9ceec. Head: 65b96bcb5 (one commit: `feat(formal): table_sumcheck total (TableSumcheckT.kept, total; BusT7c2.tableSumcheck, constraintsOwn)`). Branch `formal/rv64mc-total-t3-2`, worktree `/home/devops/leanEthereum/leanVM-t3`. Scratch draft in `scratchpad/runW7c2s5/K.lean`. Every Lean check ran under `lean-check.sh` (resident-memory watchdog); no check passed 4.2 GB.

`table_sumcheck` (54) is **total**.

## D18. The main theorem (`Proof/Bus/TableSumcheckT.lean`)

- **What**: `tail_ok` (from `S65`, instruction 65, to the return): built backwards as continuations, `fin_ok`/`ok928_ok` (per `RP n`), `z630_ok` with `hloop := l6 … ⟨0, rfl, h⟩`, `z481_ok`/`z312_ok` into it, `l5` (its `hend` through `z481_ok`, its `herr` `err473_ok`), `r0_ok` (`hloop := l5 … ⟨0, rfl, h⟩`, `hok := z312_ok` at `n = 0`), `w0_ok` (`hloop := l3 …`), `l2`/`pt2_ok`/`pt1_ok`. `kept`: `rv_autoT hp stop [2]`, `Ctx` from `hpre_2 ▸ hpre_6`, `max_ok (sc_ok … (err_ok …) (tail_ok …))`, then `rv_symT hp stop [58]` (instruction 29) and `E29`: `KRegs` by `rfl`, `x8`, `x18`, `x20` by `rw [Tactic.rf_get_x…]` (their values are loads, session 3's lesson), the frame, code and static data by `rv_closeT`, `Saved` by `simp (disch := decide)`, the transcript and its proof's address by `TranscriptAtT.frameF`, `F1` by `simp (disch := decide)`. `total`: `Isa.TContract.mono` of `kept`, `OwnedT` from `Ctx.tO` by `OwnedT.of_next` (the frame's `NEXT` monotone, `PostK`'s proof address).
- **Executor note**: without `top + 32 ≤ 0xc0000000` in the context (`(hC.lts _).2.2`), `rv_symT` to 58 timed out at 200000 heartbeats (the stack arguments' loads at `top`, `top + 8`, `top + 16`, `top + 24`, session 2's lesson again); with it, the whole module checks in 4.5 s. No staging beyond `tail_ok` was needed; no raised `maxHeartbeats`.
- **Callee contracts `kept` takes** (15, each `336 + need_X ≤ need`): `FromElemOptSpecT` (84), `SumcheckT.specT` (85), `AllocSpecT`, `ReserveSpecT 8 16` (`Vec<E>`), `Aborts` handle_error, `FromElemSpecT` (58), `EMulT.specT`, `Aborts` panic_bounds_check, `MemcpySpecT`, `NextScalarsT.specT` (44), `Aborts` slice_index_fail, `nConstraintsSpecT` (49), `ConstraintsOwnT.SpecT` (145), `DotOwnT.specT` (28), `FormEvaluateT.specT` (146); plus `hdata`, the widths table. Every callee's `Pre` is discharged in the parts (sessions 1 to 4); `grow_one` is never reached (refuted in `rb2_ok`), so it takes no contract.

## D19. The `Table` instances (`Table/BusT7c2.lean`)

- `constraintsOwn` (145): `ConstraintsOwnT.total` with `LayoutT2.jumpConstraints … |>.mono_need (by decide)`; hypotheses `hnext`, `hend`, `hc : FieldT.ClmulTable env`.
- `tableSumcheck` (54): `TableSumcheckT.total` at `Verifier.Bus.TableSumcheck.tmpl_eq`/`wf`, the fifteen stack bounds by `decide`, the callees' instances (`VecT2.fromElemOptionE`, `TranscriptT7b.sumcheck`, `RuntimeT.alloc`, `AllocT.reserveE`, `RuntimeT.handleError`, `VecT2.fromElemE`, `FieldT.eMul`, `RuntimeT.panicBoundsCheck`, `CopyUseT.memcpy`, `TranscriptT4.nextScalars`, `RuntimeT.sliceIndexFail`, `LayoutT.nConstraints`, `constraintsOwn`, `DotT2.dotOwn`, `FormT7c.formEvaluate`). Hypotheses: `hnext`, `hend` (env), `hk : HashT.KeccakTables env`, `hc : FieldT.ClmulTable env`, `hopt` (from_elem bound, `d_c8_d6dfd6bc` at 84's link), `hnc` (N_CONSTRAINTS table, `d_c48_401b839e` at 49's link), `hw : DataRef.InData env [(Verifier.Bus.TableSumcheck.link.d_c48_a47cc263, Verifier.Bus.TableSumcheck.d_c48_a47cc263_words)]` (new legend entry `table_sumcheck widths (InData)`; the width only feeds `next_scalars`' count, so only the address matters for safety).
- Both `#print axioms` pinned to `[propext, Classical.choice, Quot.sound]`, as is `TableSumcheckT.total`.

## Post and Pre at the caller

- `PostT` (54) at `walk` (42, step 284, its only site by `sites2.py tableSumcheck`): conjuncts 1 to 3 (transcript `TranscriptAtT`, `OwnedT`, proof address) for walk's later transcript calls; conjunct 4 (`RowsT` unless the tag at `sp + 0x2c0` is `-1`, tested at step 289) for the claims loop (290 to 381, rows' pointer `sp + 0x2c8`, length `sp + 0x2d0`). Recorded as `notes/total-status.md`'s obligation for 54 (rewritten: 54 total, walk discharges `Ctx`).
- `PreT` = `Ctx`: discharged by walk's future proof (same obligation, unchanged in content).

## Ledger and docs

- Row 54 `yes` (`BusT7c2.tableSumcheck`, open: env; clmul table; keccak tables (InData); from_elem bound (InData); N_CONSTRAINTS table (InData); table_sumcheck widths (InData)); row 145 gains `ConstraintsOwnT`/`BusT7c2.constraintsOwn`.
- Obligations: `Form::evaluate`'s 54 half noted met (`fepre_of`, TD), 48 open; `sumcheck`'s 54 site noted met (`scpre_of`); `next_scalars`' 54 site noted met (`nspre_of`); 54's obligation rewritten for walk with the conjuncts it uses. "Owed": 54's functional contract (`Spec.Bus.TableSumcheck`). Summary counts left to the merge.
- README: `Proof/` bullet (TableSumcheckT, ConstraintsOwnT), `Table/` list (`BusT7c2`). 54's entry removed from `campaign/wip/README.md` (now empty of entries).

## Evidence

- `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Bus.TableSumcheckT Rv64mc.Table.BusT7c2` -> `Built Rv64mc.Proof.Bus.TableSumcheckT (3.9s)`, `Built Rv64mc.Table.BusT7c2 (1.4s)`, `Build completed successfully (5774 jobs).`; no warning from these modules (the only warnings are the existing `module`-system notes of `Proof/Field/Reverse` and `ESumBlockT`).
- `grep -n 'sorry\|maxHeartbeats' Rv64mc/Proof/Bus/TableSumcheckT.lean Rv64mc/Table/BusT7c2.lean` is empty; lines at most 120 characters; `git status` clean.

## Not done (Session 5)

Nothing of 54 is left. Not in scope: the review rounds; the older modules' lines over 120 columns (Base, Ent, Point, Ret; session 4's note).

## Where to look hardest

`tail_ok`'s composition taking `l5`'s exit at any `n` and `z312_ok` at `n = 0` (both as their parts state them); `E29`'s `Saved` and `F1` closed by `simp (disch := decide)` over the prologue's sixteen stores; the new environment fact's wording in the legend.
