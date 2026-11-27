# Defence: wave 7, track T3, batch 2 (run W7c3): `verify_gkr_grand_products` (152), parts

Base: `6e39b111e`. Branch `formal/rv64mc-total-t3b-2`, worktree `/home/devops/leanEthereum/leanVM-t6`. Head: `8da5f5e33`.

## Commits

- `b08cb757d` feat(formal): verify_gkr_grand_products' parts: base, epilogue, entry (GkrT, part)
- `74c781328` feat(formal): verify_gkr_grand_products' layer head part: combiner, claim, sumcheck (GkrT.Head)
- `22497c3ae` feat(formal): verify_gkr_grand_products' children part: the shunt over next_scalars, first child (GkrT.Children, part)
- `c0d2d3e38` feat(formal): verify_gkr_grand_products' children loop (GkrT.Children)
- `8da5f5e33` feat(formal): verify_gkr_grand_products' reserve contract, docs; products part in wip (GkrT, unfinished): `Products.lean` (`rs_sealed`: `reserve` (38) at step 239, `RsPre`/`RsPost`; `GInv`, the state at 287), `campaign/wip/Rv64mc/Proof/Bus/GkrT/ProductsOk.lean` (the products part's executor run, ten goals left by `sorry`, outside the library), `campaign/wip/README.md` (what each goal needs and the parts after it), `README.md`'s `Proof/` bullet, row 152's module column (still `no`).

## Status

- **152 is not total yet.** The proof is cut into parts at program counters (template label `k` is program counter `2k`); the parts below build, with no `sorry`, raised `maxHeartbeats` or axiom; the parts still missing are listed under "Not done" and in `campaign/wip/README.md`. No `Table` theorem and no `Table/BusT7c3.lean` (they go with the main theorem); row 152 stays `no`, its module column names the parts. I stopped for my context budget, not for an obstacle: every part met so far closed.
- **48 not attempted** (it waits on 152).

## The contract (`Proof/Bus/GkrT/Base.lean`)

- **What**: `PreT`: the transcript (`a2`) `TranscriptAtT` and `OwnedT` at the entry's stack pointer; the 64-byte result (`a0`) in a window, 8-byte aligned, `Owned`, apart from the transcript and its proof. The depth (`a1`) is any word. `PostT`: the transcript `TranscriptAtT` and `OwnedT` again, its proof's address kept, `ResOk`: unless the result's first word is the niche `usize::MAX` (`Err`), the point at `a0` and the values at `a0 + 40` are each `VecT` (16-byte elements). `Out`: the result's 64 bytes, the sponge, the stream offset. `Stop := AbortStop`.
- **Why**: class D, safety. `verify_bus_balance` (48, its only caller, `cg.json`) reads the result's tag, then uses `point` (slices `&point[..log_memory]`, bounds-checked by `slice_index_fail`, and passed to `eq_above`, `padding_weight`, `concat`, which ask `OwnSlice`/`SliceT`, given by `VecT`'s `BufT`) and `tree_values[side]` (bounds-checked by `panic_bounds_check`), and continues with the transcript. So neither length is needed. Rejected: stating `point`'s length (`depth`), which would need `samples`', `sumcheck`'s and `concat`'s lengths carried through the loop and no caller's safety reads it.
- **Pre at the one site** (`python3 campaign/scripts/sites2.py verifyGkrGrandProducts`): 48 step 99, `x10 = sp + 0x2c8` (48's frame: window, alignment, `Owned` at the callee's stack pointer; apart from the transcript, which is `walk`'s frame above 48's, and from the proof, `main`'s), `x12 = x22` (48's transcript argument, so 48's own precondition must carry `TranscriptAtT`/`OwnedT`, as every transcript caller does: ledger "Obligations", the transcript chain).

## Decisions

### D1. Sealed callee contracts carrying `BaseM`

- **What**: every call in the parts goes through a wrapper `xx_sealed` whose precondition is an `@[irreducible]` definition (`NsPre`, `GcPre`, `FiPre`, `ScPre`, `SsPre`: the call's stack pointer and argument registers, and `BaseM` of the memory at the call) and whose postcondition is another (`NsPost`, `TrPost`, `FiPost`, `ScPost`, `SsPost`: `BaseM` of the returned memory, what it keeps of the frame (`FKeep`, `FKeepP`) and of the function's heap (`HKeep`), and the callee's useful result facts). Each wrapper is `Isa.TContract.mono` of the callee's total contract.
- **Why**: with the callees' own posts, the executor unpacked `TranscriptAtT`/`OwnedT` into some twenty disjunctive hypotheses per call; a part with two calls and three stores then exceeded 200k heartbeats (bisected: `stop [50, 74]` passed, `stop [50, 78]` timed out). Sealed, each call leaves one goal (the sealed pre) and one hypothesis (the sealed post). Lesson of batch 1 (`ShuntScalarsT.CallPre`) extended to the post.
- **Claims**: no executor change; the wrappers are proved from the callees' `specT`s (`NextScalarT`, `GrindCheckT`, `SampleT`, `FromIterOptT`, `SumcheckT`, `ShuntScalarsT`), so the obligations the ledger lists for those calls are discharged inside the wrappers: `next_scalar` (109) at steps 20 and 28 (`ns_sealed`), `grind_check` (51) at 86 (`gc_sealed`), `sample` (52) at 90 (`smp_sealed`), `spec_from_iter_nested` (141) at 106 (`fi_sealed` with `srcT_of`: the point's elements from its `VecOk`, or the empty `[8, 8)` on the first layer), `sumcheck` (85) at 118 (`sc_sealed`: the result `sp + 0x88`, the equalities from `FiPost`: `VecT` of 24-byte elements gives `inWindow` and alignment), the shunt over `next_scalars` (171) at 140 and 184 (`ss_sealed`: transcript, `ObjT` of the slot, shunt and residual, apartness, the size word's window), `poly_eval` (108) at 98 (`PolyEvalSafeT.polySafe`, `OwnSlice.of_bufT` from the values' `SlOk`).

### D2. `BaseM` and the frame's words across stores

- **What**: `BaseM` (`SavedT.MemOk` with the thirteen saved slots, the transcript, its proof's address). Stores: `bs_slot`/`bq_slot` (a frame slot `top + c`, `c` checked by `decide`), `bq_fresh`/`bq_fresh0` (a block `q` the function allocated, carried as `BQ`). Reads through store chains: `rdf` (frame, `getMem_setMem_off` by `decide`), `rdq` (frame and one block, `rd_qf`/`rd_fq`/`rd_q0`/`rd_0q`, side conditions by `decide`), `rdk` (block offsets `24 k + o`, by `omega` in a cleared context).
- **Why**: a first version discharged the address inequalities by `omega` over the part's context; a failing `omega` (the equal-address case) in a context of a few hundred hypotheses took minutes, and one `tnw` proof made the kernel recurse too deeply. Literal offsets by `decide` avoid both.

### D3. Children: at most three, capacity four

- **What**: `CInv` (loop head, instruction 181) carries the start word `k` (`= x23`, `1 ≤ k ≤ 3`), the buffer `Blk` of 96 bytes and `ChOk` (each of the `k` headers `VecOk`). Measure `3 - k` (`ch_loop`, `Total.loop` with `n ≤ 2 ∧ CInv (3 - n)`). The `Some` branch has `k < 3` from 171's `Adv` (the start below the end, else `None`); the reserve branch (`k = 4`) is refuted (`hc : ofNat (3 - n) = 4` against `3 - n ≤ 3`).
- **Claims**: `do_reserve_and_handle` (39) at step 195 is never reached: proved (the branch is refuted), so its obligation does not arise.

### D4. An `omega` failure met

- `example (a t : Nat) (h2 : a + 8 ≤ t - 304) : a + 8 ≤ t - 280 := by omega` fails with "maximum recursion depth" on this toolchain (`a + 8 ≤ t - 30 → a + 8 ≤ t - 28` passes). Worked around with `Nat.le_trans h2 (Nat.sub_le_sub_left _ _)` (`Head.lean`, `rd`). Recorded for the executor's maintainers: the executor's own `omega` calls could meet it.

## Parts done (each builds: `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Bus.GkrT.Products` (which imports every other part) -> `Build completed successfully (4771 jobs).`, no warning from these modules; `grep -n "sorry\|maxHeartbeats\|native_decide\|bv_decide\|admit" Rv64mc/Proof/Bus/GkrT/*.lean` -> no hits; lines at most 120 characters (checked by character count); no `Table` theorem yet, so no axioms pin yet)

| module | theorem | from -> to (program counters) |
|---|---|---|
| `GkrT/Base` | contract, `BaseM`, store/read lemmas | |
| `GkrT/Fin` | `fin_ok` (78: epilogue), `err_ok` (70, 840, 850, 856, 860, 870, 872, 882: an error's three stores), `okr_ok` (814: `Ok`'s eight stores) | -> return |
| `GkrT/Entry` | `ent_ok` | 28 -> 78 (errors), 814 (depth 0), 162 (`HInv`, loop head) |
| `GkrT/Head` | `hd_ok` | 162 -> 246 (`SInv`), 840, 860 |
| `GkrT/Shunt` | `ss_sealed`, `fk_ss`, `kp_above` | |
| `GkrT/Children` | `c1_ok`, `ch_push`, `ch_loop` | 246 -> 362 (`CInv 1`), 404 (`DInv 0`); 362 -> 404 (`DInv k`) |
| `GkrT/Products` | `rs_sealed`, `GInv` | (the part 404 -> 574 is in `campaign/wip`) |

## Not done (152)

The parts from instruction 202 (program counter 404, `DInv k`) to the loop's back edge or exit:

1. **Products** (202 to 287): residual and niche checks (to `err_ok` 850, 856), the `checked` byte at `T + 0x160` (unchecked: `[0x58] = x21`, to 287), the capacity checks (to `handle_error`, `Aborts`), `alloc(16 k)` (null to `handle_error`), the header at `sp + 0x88`, `reserve` (`ReserveT`, no growth: `k ≤ cap - 0`), the product loop at 254 (measure `k - i`) with the fold loop at 266 (measure `len - j`, `E::mul`, reads in child `i`'s buffer from `ChOk`), stores at `pp + 16 i` (`i < k = cap`), then `poly_eval` (`polySafe`, `OwnSlice` of the products) and the comparison (to `err_ok` 882). Invariant at 287: `Core` with the challenges' pointer at `sp + 0x58` (x21 is clobbered), the children `(x20, x23)` with `ChOk`.
2. **Values** (287 to 367/373): `grinding_bits`, `grind_check` (`gc_sealed`), `samples` into `sp + 0xe0` (a sealed `SamplesT` wrapper is needed: slot, sponge apart), the shunt over `multilinear_eval` (172) set up at `sp + 0xb8`, its first `next` at 318 and the collecting loop at 345/351 (as `ch_loop`: cursor `q + 24 j`, end `q + 24 k`, measure `k - j`, capacity 4 never reached, so `reserve` at 364 refuted). `ShuntEvalT.PreT` needs each child header `Obj` (from `Blk`: heap, below `NEXT`) with `SliceE` (from `ChOk`'s `BufT`), `y`'s header at `sp + 0xe0` (`SamplesT.PostT`'s `VecT`), the residual `sp + 0xf8` apart from the cursor word. A sealed wrapper for 172 like `ss_sealed` (`FKeepP` of the slot, cursor word, residual; `HKeep`).
3. **Tail** (367/373 to 81 or 400): residual and niche checks (`err_ok` 870, 872), the two headers at `sp + 0x88` (y from `sp + 0xe0`, x from `sp + 0x60`, `0x58`, `x25`), `concat` (110, `ConcatVecET`: both `VecT`), `layer - step` (`step = 2 - layer % 2`, so `step ≤ layer`), back to `HInv` (point from concat's `VecT`, values from the collect's `(cap 4, x21, j)` or `(0, 8, 0)`) or to `okr_ok` (814) with both vectors' `VecOk`.
4. **Assembly**: `Total.loop` at 162 with measure `layer.toNat` (decreasing by `step ∈ {1, 2}`, `step ≤ layer`), the prologue (`rv_autoT ... stop [28]`, `EInv`), `total` with `fin_ok`'s continuation, the `Table` instance (`Table/BusT7c3.lean`: `ShuntEvalT`'s, `ShuntScalarsT`'s, `SumcheckT`'s, `ConcatVecET`'s, `SamplesT`'s, `FromIterOptT`'s, `ReserveT`'s, `PolyEvalOwnT`'s, `EMulT`'s, `GrindCheckT`'s, `SampleT`'s, `NextScalarT`'s, `GrindingBitsT`'s, alloc, `handle_error`, `panic_nounwind_fmt` instances), row 152, obligations struck (171 at 140/184, 172 at 318/354, 141 at 106, 85 at 118, 108 at 98 and 278, 110 at 392, 109, 51, 52, 132 at their steps), README.

## Where to look hardest

- `ss_sealed`'s side conditions (`kS`, `kH` offsets, apartness by `omega` on literals) at both sites.
- `fk_ss`: the frame words read after the shunt's `next` are outside its `OutT` (slot, start word, residual), each checked by `decide` on the offsets.
- `PostT` omits `point`'s length; argued above from 48's template, not proved (48 is not total).

# Session 2 (base `8da5f5e33`)

Same worktree and branch. Commits, oldest first:

- `7335f92ef` feat(formal): verify_gkr_grand_products' products setup (GkrT.ProductsOk, part)
- `a514776fe` feat(formal): verify_gkr_grand_products' products loop and poly_eval (GkrT.ProductsLoop, part)
- `3bde0b94c` feat(formal): verify_gkr_grand_products' values part, sealed samples and shunt over multilinear_eval (GkrT.Values, part)
- `4c0c7d162` feat(formal): verify_gkr_grand_products' values first part (GkrT.ValuesOk, part)
- `ab4e63068` feat(formal): verify_gkr_grand_products' values loop (GkrT.ValuesLoop, part)
- `7bc0c3445` feat(formal): verify_gkr_grand_products' tail and layer loop (GkrT.Tail, part)
- `15cd22247` feat(formal): verify_gkr_grand_products total (GkrT.Total, BusT7c3.verifyGkrGrandProducts)

Head: `15cd22247`. **152 is total**: `Rv64mc.Proof.Bus.GkrT.total`, `Rv64mc.Table.BusT7c3.verifyGkrGrandProducts` (open hypotheses: `env`'s two facts, `HashT.KeccakTables`, `FieldT.ClmulTable`, `Scaled::new`'s divisor and `spec_from_iter_nested`'s data word (`DataRef.InData`), all already in the legend through `MultilinearT7d.shuntEval` and `VecT2.fromIterOptionE`).

## S2-D1. The products' setup (`GkrT/ProductsOk.lean`, `pr_ok`, instructions 202 to 254/273/287)

- **What**: the parked executor run finished: its ten goals closed, `hG` split into three continuations: `GInv` at 287 (replay's skip), `QInv k q pp 0` at 254 (products' loop head) and `PeInv k q` at 273 (`poly_eval`). `PMem` is the memory part every products state keeps (`BaseM`, the frame words `[0x30]`, `[0x68]`, the challenges' `VecOk` read at `0x60`/`0x58`/`0x18`, `[0x8] = k << 4`, `Blk`/`ChOk` of the children). Helpers: `sh4` (`(k << 4).toNat = 16 k`, `k ≤ 3`), `k0_of`/`k0_of'` (the two impossible branch pairs), `rd_lo`/`hk_lo` (`HKeep` across frame stores), `chOk_slot`/`chOk_hk` (`Blk`, `ChOk` across a frame store or anything keeping the function's heap), `pmem_rs` (`PMem` after `reserve` from `RsPost`).
- **Why**: `GInv` is stated over the words the later part reads; the replay path stores `x21` at `sp + 0x58` so the challenges' pointer is read there in both paths. `k = 0` takes the `x24 = 0` path (no `alloc`, buffer `8`, capacity `0`), so `RsPre`'s capacity `ofNat k` is `0`: obtained by `k0_of` and `subst`.
- **Claims**: `alloc`'s size obligation `(k << 4).toNat < 2^63` is closed by the executor from `sh4` in context; `alloc`'s null and the capacity check go to `handle_error` (`Aborts`); `reserve`'s pre (`RsPre`) holds on both paths (header `(k, buffer, 0)` with `BufT`: capacity `0`, or the fresh block of `16 k` bytes from `AllocPost`).
- **Evidence**: `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Bus.GkrT.ProductsOk` -> `Build completed successfully (4773 jobs).` (module about 5 s).

## S2-D2. The products' loop and `poly_eval` (`GkrT/ProductsLoop.lean`, instructions 254 to 287)

- **What**: `st_ok` (247: the product's two stores at `pp + 16 c`, then 254 with `c + 1` or 273), `fold_loop` (266: `Total.loop`, measure `n - j`, invariant `FlInv`: `QInv`, cursor `b + 16 j + 8`, end `b + 16 n + 8`, the child's buffer in the heap window; `E::mul` by `EMulT.specT` directly, its frame through `pmem_none`), `pl_loop` (254: `Total.loop`, measure `k - c`; empty child to 490 then 494; otherwise the child's `VecOk` from `ChOk`: capacity `0` contradicts a nonzero length, so its buffer is `Live`), `pe_ok` (273: `poly_eval` by `PolyEvalSafeT.polySafe`, its `OwnSlice` closed by the executor from `PeInv`'s buffer facts; the two comparisons to `err_ok` 882; else `GInv`), `prod_ok` (202 to 287 assembled with `pr_ok`).
- **Why**: the loop states only carry what `GInv` and the stores need; `E::mul` writes nothing of the caller's (default `Out`), so `pmem_none` (via `base_none`, `kp_above`, `chOk_hk`) carries `PMem`.
- **Claims**: the products' stores stay in the block `[pp, pp + 16 k)` the function allocated after the children's block (`q + 96 ≤ pp`), so `ChOk` and the frame words are kept (`pmem_st`). Measures decrease: `fold_loop` continues only when the advanced cursor differs from the end (`cur_next`), giving `j + 1 < n`; `pl_loop` calls `ih` with `d - 1` after `c < k`.
- **Lesson**: `cur_lo` first proved by `omega` over `toNat_add` with the literal `2^64 - 8` made the elaborator spend minutes and the kernel hit "deep recursion"; rewritten by `BitVec.ofNat_add`, `add_assoc`, `reduceAdd` (instant). Same family as D4.
- **Evidence**: `campaign/scripts/lean-slot.sh --timeout 1200 lake build Rv64mc.Proof.Bus.GkrT.ProductsLoop` -> `Build completed successfully (4775 jobs).` (module about 4 s); no `sorry`, `maxHeartbeats` or axiom in the new modules.

## S2-D3. The values' part (`GkrT/Values.lean`, `ValuesOk.lean`, `ValuesLoop.lean`, instructions 287 to 378)

- **What**: sealed wrappers `sa_sealed` (`samples` into `sp + 0xe0`: `SaPre`/`SaPost`, the result's words `VecOk`, `FKeep` outside the slot, `HKeep`) and `se_sealed` (172 at a slot `S` and shunt `H` of the frame: `SePre` carries the cursor `q + 24 j`, the end `q + 24 k`, the samples' header and residual addresses, the samples' `VecOk`, the children's `Blk`/`ChOk`, `j ≤ k ≤ 3`, `BaseM`; `SePost` gives `BaseM`, `FKeepP` outside `SeOut` (slot, cursor word, residual), `HKeep`, `None` at `j = k`, the cursor `q + 24 (j + 1)` otherwise). `gch_sealed` adds `HKeep` to `gc_sealed` (needed because `ChOk` must survive `grind_check`). `va_ok` (287 to 351/378): `grinding_bits` direct (Pre `True`), `grind_check`, `samples`, the shunt set up and its first `next` (S `sp + 0x88`, H `sp + 0xb8`), no values to `TInv` (values `(0, 8, 0)`) or `alloc(64)` and the first value to `VInv 0`. `vl_loop` (351, `Total.loop`, measure `k - (t + 1)`; S `sp + 0x120`, H `sp + 0x88`; exits through 373 to `TInv` with values `(4, block, t + 1)` or `err_ok` 870/872; push at 345 into the block at `16 (t + 1)`; the `reserve` branch at 361 refuted since the length `t + 1 ≤ 3` differs from the capacity `4`). `val_ok` assembles 287 to 378.
- **Claims**: 172's obligation at steps 318 and 354 is discharged by `se_sealed` (struck in the ledger); its `PostT` bounds the loop. `TInv` holds what the tail needs: `BaseM`, `[0x30]`, `[0x68]` (the step), the challenges' and the samples' `VecOk`, the values' `VecOk`.
- **Evidence**: `lake build Rv64mc.Proof.Bus.GkrT.ValuesLoop` -> `Build completed successfully (4865 jobs).` (each module 5 to 9 s).

## S2-D4. The tail, the layer loop and `total` (`GkrT/Tail.lean`, `Total.lean`, `Table/BusT7c3.lean`)

- **What**: `cc_sealed` (`concat` (110) at `sret = sp + 0xb8`, headers `sp + 0x88`/`sp + 0xa0`, both `VecOk` via `vecT_of`), `tl_ok` (378 to 81 with `HInv (layer - (2 - layer % 2))`, the new point from `CcPost`, the values' `SlOk`; or 400/407 to `okr_ok`), `step_lt` (the measure decreases: step `2 - layer % 2` is at most `layer` for `layer ≠ 0`), `lp_loop` (`Total.loop` at 81 on `layer.toNat`, chaining `hd_ok`, `c1_ok`, `ch_loop`, `prod_ok`, `val_ok`, `tl_ok`), `total` (`rv_autoT ... stop [28]`, `Ctx` from the pre, `EInv`'s `BaseM` after the thirteen saved stores by `rv_closeT` and `TranscriptAtT.frameF`, `ent_ok` with `lp_loop` as the head's continuation, `fin_ok`). `BusT7c3.verifyGkrGrandProducts` instantiates it with the sixteen callees' `Table` theorems.
- **Claims**: no existing statement changed (`git diff 8da5f5e33 --stat` touches new modules, `Products.lean`'s docstring, `README.md`, `notes/total-status.md`, `campaign/wip/README.md` and the deleted wip file). Axioms of `GkrT.total` and `BusT7c3.verifyGkrGrandProducts`: `[propext, Classical.choice, Quot.sound]` (pinned by `#guard_msgs`).
- **Ledger**: row 152 `yes`; struck: 110's concat obligation (107 and 152 both proved), 172 at 152, 171 at 152; appended "proved for 152" to 141's (138 remains), 85's (other sites remain) and the transcript chain (other callers remain); new obligation: 152's `PreT` at its caller 48 (step 99).
- **Evidence**: `campaign/scripts/lean-slot.sh --timeout 3000 lake build Rv64mc.Table.BusT7c3` -> `Build completed successfully (5662 jobs).`, no warning from the new modules; `grep -rn "sorry\|admit\|native_decide\|bv_decide\|maxHeartbeats" Rv64mc/Proof/Bus/GkrT/ Rv64mc/Table/BusT7c3.lean` -> no hits.

## Post use and Pre sites (152)

- `PostT` at 48 (only caller, `cg.json`): the transcript conjuncts for 48's later transcript calls; `ResOk` for the slicing of `point` and the indexing of `tree_values` after the tag check (unchanged from Session 1's argument).
- `PreT` at 48 step 99: recorded as an obligation on 48 (argued, not proved; 48 is not total).

## Not done

- `verify_bus_balance` (48, 949 instructions): not attempted (budget). Its obligations are in `notes/total-status.md`, now including 152's `PreT` at step 99.
- No review round has run on Session 2.

## Where to look hardest (Session 2)

- `se_sealed`: the cursor disjunction (`j = k` gives the equal words; otherwise `Blk` makes the header an `Obj` with `SliceE`), and `SeOut` against the frame words later read (`fk_se` by `decide`).
- `pe_ok`: the executor closed `polySafe`'s `OwnSlice` itself from `PeInv`'s buffer facts; worth a look that `PeInv` is what made it go through.
- `step_lt` and the layer loop's measure.
