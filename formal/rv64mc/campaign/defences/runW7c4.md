# Defence: wave 7, track T3, batch 2 (run W7c4): `verify_bus_balance` (48), parts

Base: `3cb203a45`. Branch `formal/rv64mc-total-t3b-3`, worktree `/home/devops/leanEthereum/leanVM-t6`. Head: `0d4c98b58`.

## Commits

- `944ba9320` feat(formal): verify_bus_balance's contract, epilogue, error paths, bus layouts (BusBalT, part)
- `e8e0f8a29` feat(formal): verify_bus_balance's transcript wrappers and GKR part (BusBalT.Tr, BusBalT.Gk)
- `3041a04bf` feat(formal): verify_bus_balance's scalars part (BusBalT.Sc)
- `dba93568f` feat(formal): verify_bus_balance's first claims part (BusBalT.Cl1)
- `160f65fdc` docs(formal): verify_bus_balance's parts in the README and the ledger
- `8a466be67` feat(formal): verify_bus_balance's second claims part's wrappers (BusBalT.Cw)
- `d9acdd55e` feat(formal): verify_bus_balance's claims buffer allocated since the entry (BusBalT.Cl1)
- `0d4c98b58` docs(formal): strike verify_gkr_grand_products' obligation at verify_bus_balance's step 99

## Status

48 is not total yet: the proof is cut into parts at program counters (template label `k` is program counter `2k`, every instruction a label); the parts committed build with no `sorry`, raised `maxHeartbeats` or axiom. Row 48 stays `no`. 48 does not call `table_sumcheck` (54): `cg.json` lists 48's callees and 54 is not among them (54's only caller is `walk`, 42). So 48's `Table` instance does not wait on 54; the brief's "bus.forms in BusFormsT for 54" is a conjunct of 48's post (walk passes `bus.forms` to 54), not of its pre.

## The contract (`Proof/Bus/BusBalT/Base.lean`)

- **What**: `PreT = Ctx` at the entry's stack pointer `top`: the transcript (`a2`) `TranscriptAtT`, `OwnedT`, at or above `top`; the result (`a0`, 120 bytes) in a window, 8-byte aligned, at or above `top`, apart from the transcript, its proof and the `Layout`; the `Layout` (`a1`) `LayoutT` (192 bytes in a window, aligned, owned; `tables` a `VecT` of 80-byte tables each one's `padding` a `VecT` of `E`s; `push`, `pull`, `count` `VecT`s of 48-byte blocks each one's `coordinates` a `Vec<Form>` (`VecT 24` and `FormsT`, `BlocksF`); the bytecode pointer at `+ 0x90` 32 bytes in a window, aligned, owned, `VecT 24` and `BlocksReprT.BlocksT` of its blocks), apart from the transcript. `PostT`: the transcript `TranscriptAtT`, `OwnedT`, its proof's address kept, and `ResOk`: unless the result's first word is the niche `-1`, `ClaimsT` (the claims `VecT 48`, each claim's point `VecT 16`), the bytecode point (`+ 24`), the point (`+ 48`), the totals (`+ 96`) `VecT 16`, the forms (`+ 72`) `VecT 24` with `BusFormsT` (the body of `TableSumcheckT.BusFormsT` on branch `formal/rv64mc-total-t3-2`, word for word) of its buffer. `Out`: the result's 120 bytes, the sponge, the stream offset. `Stop := AbortStop`.
- **Why the result and the transcript at or above `top`**: then nothing 48 writes lies below `NEXT` at the entry (`keep_low`), so every heap object the `Layout` names is kept through the whole body without being tracked, and the `Layout`'s own 192 bytes are kept by `keep_lay` (owned, apart from `Out`). True at the one site (below). Rejected: `Owned` result and transcript (heap allowed), which would need every `Layout` object apart from them.
- **Why `LayoutT` states what it does**: each conjunct is a callee's pre at a call that reads the `Layout`: `bus_layout` (150) at steps 30, 39, 48 needs the blocks `BufT 48` (from the `VecT`s by `vecT_buf`); `add_scaled` (163) at step 725 needs each coordinate's terms `BufT 40` and `TermsT` (from `FormsT`); `Form::evaluate` (146) at step 770 needs the padding `TabW` (from its `VecT`); `Bytecode::evaluate` (161) at step 344 needs the bytecode's 32 bytes and `VecT 24` and `BlocksW` (from `BlocksT` by `BlocksReprT.blocksW_of`). `log_memory`, `log_bytecode`, the blocks' `log_rows`, `rows`, `owner` are any words: every use is bounds-checked (`slice_index_fail` at 905, 909, 913; `panic_bounds_check` at 917 to 943) or only shifts by `& 63`.
- **Pre at the one site** (`python3 campaign/scripts/sites2.py verifyBusBalance`: `Verifier/Walk 133`): `x10 = sp + 0x2c0`, `x11 = sp + 0x200`, `x12 = sp + 0x98`, all `walk`'s frame, so at or above 48's `top` (walk's `sp`): the transcript `[0x98, 0x200)`, the `Layout` `[0x200, 0x2c0)`, the result `[0x2c0, 0x338)` are pairwise apart. The transcript facts are walk's (the transcript chain, ledger "Obligations"); the `Layout`'s are `build_layout`'s (45) post and `Bytecode::new`'s (215), which walk must carry (recorded as obligations).
- **Post's use by walk (42)** (`crates/verifier/src/lib.rs` 309 to 398 and `Walk`'s template from label 134): the tag (`x23 = [sp + 0x2c0]` against the niche, label 137); `totals` into `dot(form_powers, &bus.totals)` (`VecT 16` gives `DotSafeT`'s slice); `forms` into `table_sumcheck` (54) as `bus_forms` (`TableSumcheckT.Ctx.forms : BusFormsT`); `point` into 54's `equality_point` (`Ctx.eq`: in a window, aligned, from `VecT`); `claims` extended (`Vec<ColumnClaim>` growth needs `VecT 48`) and then each claim's `on_stack` (130) and `extend_desugared` (64) need each claim's point `OwnSlice` (from its `VecT`); `bytecode_point` moved into the `Summary` (`VecT 16`). The transcript conjuncts for walk's later transcript calls.

## Decisions

### D1. The parts and their invariants

Cut points (program counters; label = pc / 2):

| part | module | from -> to |
|---|---|---|
| epilogue, errors | `Fin` | `fin_ok` 138 -> return; `err_ok` from 122, 130, 132, 298, 306, 316, 548, 704, 1796, 1800 -> 138 |
| bus layouts | `Bl` | `bl_ok` 28 -> 104 (`AInv`), 130 |
| grind, weights, GKR | `Gk` | `gk_ok` 104 -> 200 (`GInv`), 122 |
| GKR result, scalars | `Sc` | `sc_ok` 200 -> 328 (`SInv`), 306, 132, 298, 316, `slice_index_fail` at 905, 909 |
| claims 1 | `Cl1` | `cl1_ok` 328 -> 364 (`C1Inv`): `try_map`, `From` |
| claims 2 | wrappers in `Cw` (`cc_sealed`, `go_sealed`, `indexMleSafe`); part planned | 364 -> 532: `closure0` (claim 2), `grow_one` (if full), six stores at `ptr + 48 len`, `closure0` (claim 3), `grow_one`, stores, `index_mle` twice |
| bytecode share | planned | 532 -> 728 |
| framework, forms | planned | 728 -> 954 (side loop head) |
| side loop | planned | 954 -> 1684 / 954 (sub-parts at the three `eq_above` loops, the `xor` loop, the block loop at 1348 with the `add_scaled` loop at 1430, `E::sum`, the push) |
| `Ok` | planned | 1686 -> 138 |

### D2. Sealed callee contracts, one wrapper per callee

- **What**: as in `GkrT` (runW7c3 D1): each call through `xx_sealed`, pre and post `@[irreducible]`. New here: the wrapper's slot is read from the call's registers (`BlPre` asks `r .x10` a 56-byte frame slot below the saved slots; `BlPost` states `FKeep` outside `[r .x10, r .x10 + 56)` and `BlOk env m' (r .x10) (r .x12) (r .x14)`), so one wrapper serves the three `bus_layout` calls with different slots (the executor picks a callee's contract by its index, so three instances with fixed slots would not do).
- **Evidence**: `bl_ok` closes with one executor run over the three calls (module about 4 s).

### D3. `base_call` admits writes to what the function allocated

- **What**: `BusBalT.base_call`'s `hout` admits `[NEXT at entry, NEXT after)` besides the frame, the sponge and the stream offset (`GkrT.base_call` did not), because `add_scaled` writes `Form` headers and buffers 48 allocated. Its transcript side conditions then need the transcript and its proof below `NEXT` at the entry or at or above `top` (`tr_low` of the entry's `OwnedT`, a new argument `hO0`).

### D4. What the invariants carry, and how

- **What**: every invariant (`AInv`, `GInv`, `SInv`, `C1Inv`) is the registers the code reads later, `BaseM`, and facts about frame words: `BL3` (the three `bus_layout` results' `VecT`s and lengths at `sp + 0x120`, `0x158`, `0x190`), the weights' `VecT` at `sp + 0x1c8` (length 16), `PtOk` (the GKR point by its header words at `sp + 0xd8`, `0xf0`, `0xe8`, which the code stores apart: capacity, pointer, length; `VecOk`, length at least `log_memory` and `log_bytecode`, from the checks at 112 and 116), the values `SlOk` (pointer at `sp + 0xe0`, length at `sp + 0xa0`), `memory`'s `VecT` at `sp + 0x1e0`, the claims' `ClaimsT` at `sp + 0x1f8`. They are carried across calls and stores by `FR a b M X` (`Gk.lean`: the words in `[a, b)` agree), built from `FKeep` (a call's post: the frame but its slot) and `FR.set` (a store outside the range), and read back by `FR.vecT`, `FR.len`, `bl3_keep`.
- **Why**: the `Layout` and its heap objects need no tracking (`keep_low`, `keep_lay`), so only the function's own frame and allocations are tracked.
- **Claims**: `sc_mem` (`Sc.lean`) and `cl1_ok`'s last goal show the pattern; the claims' points after `From` come from the copied bytes by `copy_vecT` (`Transcript.Bytes.getMem_of_bytes` word by word).

## Lessons

- `simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega` on a goal with two frame offsets (`(top + 18446744073709550464#64).toNat ≤ (top + 18446744073709550752#64).toNat`) ran out of memory (24 GB) in about 55 s; `(repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega` closes it at once (`Bl.lean`'s `tn`).
- `lake build` under `ulimit -v 25165824` aborts with "failed to create thread" when it builds several modules in parallel; `LEAN_NUM_THREADS=4` avoids it. `lake env lean` likewise needs `--threads=4` for a file with many theorems.
- A load from the `Layout` (`x11 + 0x98`) made `rv_symT` time out until the `Layout`'s window and alignment were in context as plain hypotheses and `Ctx` was hidden in a `PLift`.

### D5. Ledger

- Row 48 stays `no`; its module column names the committed parts. New obligation on `walk` (42) for 48's `PreT` at label 133 (the site facts above). Struck: 152's `PreT` at 48's step 99 (`gk_ok` proves `GkPre` there and `gk_sealed` gives `GkrT.PreT` from it; conditional, like every part, on 48's own `PreT`). Not struck (48 is not total): 48's obligations on 153, 150, 158, 159, 160, 161, 163, 146, 85 at 288 and the transcript chain, though `bl_ok` already proves `BusLayoutT.PreT` at the three `bus_layout` calls (150's obligation) and `cl1_ok` `TryMapT.PreT` at 177 (153's).

## Evidence

- `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW7c4/bld.sh Rv64mc.Proof.Bus.BusBalT.Cl1` (the slot script under `ulimit -v 25165824`, `LEAN_NUM_THREADS=4`) -> `Build completed successfully (4863 jobs).` (it imports every other part), no warning from these modules (the build fails on an unused variable, which is how one was caught in `Bl.slot_al`).
- `grep -n "sorry\|admit\|native_decide\|bv_decide\|maxHeartbeats" Rv64mc/Proof/Bus/BusBalT/*.lean` -> no hits; no line over 120 characters (awk); no em-dash or en-dash.
- No `Table` theorem yet, so no axioms pin yet.

## Not done (Session 1; superseded by Session 2's below)

Parts left, in order (template label = pc / 2; each part a module importing the previous; iterate drafts outside `Rv64mc/` with `lake env lean --threads=4`, since a `sorry` may not sit under `Rv64mc/`):

1. **Claims 2** (364 -> 532). From `C1Inv` (which carries the claims' buffer at or above `NEXT` at the entry, for `base_fresh`). Wrappers committed in `Cw.lean`: `cc_sealed` (the claim closure: slot `sp + 0x2c8` 48 bytes, point `BufT` from `PtOk` with `log_memory` or `log_bytecode` by `BufT.of_le`), `go_sealed` (`grow_one`: `GoPre` asks the header a frame slot and `VecT 48`; `GoPost` gives `Grown`, whose copied bytes move the old claims' points by `copy_vecT` as after `From`), `indexMleSafe` (`OwnSlice` of the point's first `log_memory` / `log_bytecode` elements, `Live` since the GKR allocated it). Cut it in three: push 1 (364 -> 436, label 218), push 2 (436 -> 506), the two `index_mle`s (506 -> 532). At 436 the code reads the capacity and pointer it saved at `sp + 0xb0`, `sp + 0xa8` and the old length in `x9`, so the invariant states those words equal the header's. The six stores into `ptr + 48 len` go through `base_fresh` (the buffer is fresh); the pushed claim's point `VecT` by `GkrT.vecT_of` from the slot's words (`ClaimPostT`'s `VecT`). The first push always grows (`From`'s capacity is 2 = the length); the second may not; both paths must be proved. Invariant at 532 adds the claims of length 4 and `x9` the point's pointer.
2. **Bytecode share** (532 -> 728): `next_scalar` (269, `ns_sealed`), `sumcheck` (288: `SumcheckT`, `eq_factors` the static `d_c96_2ea9ab91` (96 zero bytes; `TranscriptT7b.eqFactorsStatic` checks such a site by `decide`), 4 rounds, degree 3; result at `sp + 0x2c8`: unless `Err` (`-1`) the challenges `VecT` of 4), `next_scalar` (301), `concat` (317, `ConcatSliceET`, two slices `(point, log_bytecode)` and `(slot_point, len)` stored at `sp + 0x2c8`..`0x2e0`, result `sp + 0x240`: the bytecode point), then if `checked`: `eq_kernel` (324, slot `sp + 0x2c8`, the slot point), `dot` (330, `DotSafeT`: the kernel and the weights), `E::mul`, `Bytecode::evaluate` (344, `EvaluateT.PreT` from `LayoutT`'s bytecode facts by `BlocksReprT.blocksW_of` (it needs `NEXT ≤ heapEnd`) and `BlocksT.keep`'s analogue across `keep_low`; the point `SliceT` from the bytecode point's `VecT`), the two comparisons (to 1796 / 1800 errors).
3. **Framework and forms** (728 -> 954): `gpow` twice, `closure2` twice (`FrameworkT`: captures at `sp + 0x258`, objects `0x1c8`, `0x210`, `0x1e0`, `0x220`, `0x230`; results `sp + 0x2d8`, `sp + 0x328`: `VecT` of three), the empty `Form` at `sp + 0x3d0`, `from_elem::<Form>` (159) into `sp + 0x2b0`, `from_elem::<Vec<Form>>` (160) into `sp + 0x298` with `n = tables.len` (`24 n < 2^63` from `LayoutT`'s tables `VecT`), the `sides` array at `sp + 0x2c8` (three 80-byte sides: blocks, layout pointer, framework vector, weights, beta), `totals` `(0, 8, 0)` at `sp + 0x280`.
4. **Side loop** (954 -> 1684, back edge at 842): `Total.loop` on `3 - side`. Body sub-parts: the two `eq_above` loops (535, 587; `eqAboveSafe`, the point `OwnSlice`; each preceded by `alloc` (or empty) and `reserve`), the `xor` loop (640), `dot` (653), the block loop (674..781; `Total.loop` on the blocks left) with `constant` (700, into `sp + 0x3d0`), the `add_scaled` loop (715..726; `other` a coordinate's terms from `LayoutT`'s `BlocksF`), `add_scaled` into `forms[owner][side]` (740: `self` a `Form` in `from_elem::<Vec<Form>>`'s result; carry `FromElemVecFormT.ElemsT` and each `Form`'s buffer apart from the others, `add_scaled`'s `KeptOrFresh` keeps it), `padding_weight` (756; write a safe wrapper as for `index_mle`), `E::mul`, `Form::evaluate` (770: terms from `FormT` of `sp + 0x3d0`, the padding `TabW` from `LayoutT`'s tables), `E::mul`; then `E::sum` over the chained selectors (811, `SumChainT`), `grow_one` of `totals` (824, `GrowOneSpecT 8 16`), the push. Calls here write heap objects 48 allocated (`add_scaled`), so `base_call`'s fresh `out` (D3) is what they need, and `HKeep` no longer holds for those calls: keep the claims' and the other forms' footprints by apartness instead.
5. **`Ok`** (1686 -> 138): the result's fifteen stores from the frame (`claims` `sp + 0x1f8`, `bytecode_point` `sp + 0x240`, `point` `(0xd8, 0xf0, 0xe8)`, `forms` `sp + 0x298`, `totals` `sp + 0x280`), `ResOk` from the invariants by `GkrT.vecT_of`, `BusFormsT` from `ElemsT`.
6. **Assembly**: the prologue (`rv_autoT ... stop [28]`, `EInv` by `rv_closeT`), `total` chaining `bl_ok`, `gk_ok`, `sc_ok`, `cl1_ok`, ... with `fin_ok`; `Table/BusT7c4.lean` with the callees' `Table` theorems (`BusT6c.busLayout`, `BusT.busGrindingBits`, `TranscriptT3.grindCheck`, `TranscriptT3.samples`, `TranscriptT3.sample`, `BusT7c3.verifyGkrGrandProducts`, `TranscriptT4.nextScalars`, `TranscriptT3.nextScalar`, `BuildT.tryMapClaims`, `VecT.claimsFrom`, `VecT.columnClaim`, `AllocT.growOneColumnClaim`, `MultilinearT6e.indexMleOwn`, `TranscriptT7b.sumcheck`, `VecT6c.concatSliceE`, `MultilinearT7c.eqKernel`, `DotT2.dotOwn`, `FieldT.eMul`, `BytecodeT7c.bytecodeEvaluate`, `LayoutT.gpow`, `BusT2.framework`, `FormT6a.fromElemForm`, `FormT6a.fromElemVecForm`, `RuntimeT.alloc`, `AllocT.reserveE`, `MultilinearT6e.eqAbove`, `LayoutT.constant`, `FormT6a.addScaled`, `MultilinearT6e.paddingWeightOwn`, `FormT7c.formEvaluate`, `FieldSumT.sumChainT`, `AllocT.growOneE`, `RuntimeT.handleError`, `RuntimeT.sliceIndexFail`, `RuntimeT.panicBoundsCheck`), the axioms pin, row 48 `yes`, obligations struck (48's on 153, 150, 158, 159, 160, 161, 163, 146, 152, 85 at 288, the transcript chain), README.

## Where to look hardest

- `LayoutT` and `Ctx` against what `walk` can give at its site (argued above, not proved: 42 is not total).
- `ResOk`'s conjuncts against `walk`'s uses.

# Session 2 (base `0d4c98b58`)

Same worktree and branch. Head: `d6f38c8a6`. Commits, oldest first:

- `deab1de32` feat(formal): verify_bus_balance's invariants at its remaining cut points (BusBalT.Cuts)
- `38e666357` feat(formal): verify_bus_balance's third claim and its room (BusBalT.Keep, BusBalT.Cl2a)
- `3978e89a8` feat(formal): verify_bus_balance's third claim's stores (BusBalT.Cl2b)
- `d8971dde8` feat(formal): verify_bus_balance's fourth claim and its room (BusBalT.Cl2c)
- `a2f03c571` feat(formal): verify_bus_balance's fourth claim's stores (BusBalT.Cl2d)
- `5d87e1e09` feat(formal): verify_bus_balance's index_mles and second claims part (BusBalT.Cl2e)
- `93f0a239b` feat(formal): verify_bus_balance's bytecode share and sumcheck (BusBalT.Bs1)
- `d6f38c8a6` docs(formal): verify_bus_balance's new parts in the README and the ledger

48 is still not total; row 48 stays `no` (module column updated). Parts now proved: program counters 28 to 596. No `sorry`, raised `maxHeartbeats`, axiom; `Base.lean` unchanged. One change to a Session 1 module: `Cw.GoPost`'s `FKeep` now spares the header's length word (`[S, S + 16)` instead of 24 bytes; `grow_one` writes only the capacity and pointer, `GrowOut`), which the second push needs (the length is read back after `grow_one`).

## S2-D1. The cut points' invariants (`Cuts.lean`)

- **What**: `C2Inv` (pc 532, step 266), `BInv` (728, step 364), `LInv k` (954, step 477, side `k`), `OInv` (1686, step 843); `C1Inv` (364) was Session 1's. Each states the registers the code reads later (from the disassembly, `runW7c4s2/t48.txt`) and facts about frame words.
- `C2Inv`: `C1Inv`'s registers but `x9`; `BaseM`, `BL3`, the weights (`VecT`, length 16), `PtOk`, the values `SlOk`, `memory` `VecT`, the four claims `ClaimsT` (length not stated: nothing reads it).
- `BInv`: as `C2Inv` without `x19`, plus the bytecode point at `sp + 0x240` `VecT`. The transcript register `x22` is kept (it is still the transcript at 364; overwritten at step 411).
- `LInv k`: `x2`, `x8`, `x9 = sp + 0x2d8` (the sides' array), `x23 = k`, `x24 = 2^63 - 8`, `k < 3`; `BaseM`, `BL3`, `PtOk`, values `SlOk`, the bytecode point, each side's record (`SideOk`: framework fingerprints `VecT`, blocks pointer/length equal to the `Layout`'s `push`/`pull`/`count` words, its bus layout `sp + 0x120 + 56 j`, weights pointer/length `inWindow`, aligned: side 2's is the static `[ONE]` at `d_c16_4cbbd8ca`, so a window fact rather than a `VecT`), the tables' pointer/length copies at `sp + 0xb8`/`0xc0`, the forms at `sp + 0x298` (`VecT 24`, length the tables' length, `BusFormsT`, pointer/length copies at `sp + 0xc8`/`0xd0`), and a snapshot `M0` with `Since env m M0 M` (heap allocated before `M0` kept since), `ClaimsT env M0` and `FR` over the claims' header; the forms' pieces (`FPiece`: buffer, element buffers, each `Form`'s terms buffer and monomial buffers) at or above `NEXT M0` and pairwise apart (`FSep`); the totals `TotOk` (length `k`, pointer copy at `sp + 0x68`, buffer none or above `NEXT M0` and apart from every piece).
- `OInv`: what `ResOk` reads after the result's fifteen stores: claims, bytecode point, point `VecOk` by its words (`0xd8`, `0xf0`, `0xe8`), forms (`VecT 24`, `BusFormsT`), totals.
- **Why only the claims are snapshotted**: every other fact in `LInv` reads frame words only (headers; `NEXT` via `Live`), which the loop's calls keep by their frames (`FKeep`); only the claims' points' headers sit in the heap (the claims' buffer), and `add_scaled` writes the function's own heap objects, so `HKeep` fails across it. `Since` is kept across `add_scaled` because every form piece is above `NEXT M0`.
- **Finding for the side loop (not yet a proof obligation, since the side loop is not written)**: `AddScaledT.PostT` gives `FormT self` and `KeptOrFresh` of `self`'s terms buffer, but nothing about the terms' monomial buffers after the call (they could, by the post alone, alias another form's buffers). `FSep`'s pairwise apartness of `FormFoot` (which includes monomial buffers) is then not re-establishable after an `add_scaled` from `AddScaledT` as it stands. The side-loop piece needs a second contract of `add_scaled` (each term's monomial buffer an entry term's, of `self` or of `other`, or fresh), beside `AddScaledT` (`AddScaledFreshT`), or a weaker `FSep` (apartness of only what `add_scaled` writes, the header and the terms buffer, from the other forms' whole footprint; but then the monomials of the form written can alias later writes, so the stronger post seems needed). If `LInv`'s `FSep` must change, record why.

## S2-D2. What the later parts keep (`Keep.lean`)

- `fr_kp`, `hp_kp`: an executor's keep fact (`keepK_2`: below `NEXT` or at or above `sp`, outside the callee's `Out`) as `FR` over a frame range or over the heap. `vecT_len` (a vector with a new length, capacity and pointer kept). `claimsT_keep` (the claims kept where their header's words and the heap below `NEXT` are). `claims_grown` (after `grow_one` on a full buffer: `ClaimsT` again, the points moved with the buffer's bytes by `copy_vecT`, capacity at least one more, the buffer above `NEXT` at the call). `CMem` (the frame-only facts of the invariants from 182 to 364: `BL3`, weights, `PtOk`, values, `memory`) and `cmem_keep` (by `FR` over its three ranges).

## S2-D3. The second claims part (`Cl2a` to `Cl2e`, `cl2_ok`: pc 364 to 532)

- `pa_ok` (182 to 197): claim closure through `cc_sealed` (point `BufT.of_le` from `PtOk`, `log_memory`), then `grow_one` through `go_sealed` if the buffer is full; both paths to `PAInv` (claims length 2, capacity at least 3, buffer above `NEXT m`, claim slot `VecT`). The no-grow path's capacity bound: length 2 at most the capacity and the branch's inequality.
- `pb_ok` (197 to 218): the claim's six words into the buffer at `ptr + 96`, the length 3 (`PSInv`, with the capacity and pointer saved at `sp + 0xb0`, `0xa8`). `BaseM` through `BQ` (`bq_fresh`, `bq_slot`, in store order, with explicit offsets: a `first | apply ...` loop over them timed out in `whnf` unifying `top + ?c` with `p + 136#64`). Reads through the stores by `simp (disch := nd)` with `getMem_setMem_eq`/`_ne`, `nd` proving apartness from the addresses' values (`eA*`, `e96`..`e136` in context).
- `pc_ok` (218 to 234): the fourth claim (`log_bytecode`), `grow_one` if the capacity is 3; `PCInv` (length 3, capacity at least 4, pointer in `x13`). `cc_keep` factors out what the claim closure keeps.
- `pd_ok` (234 to 253): stores at `ptr + 144`, length 4; ends in `C2Inv` already (the `index_mle`s' stores at `0x210`..`0x228` touch none of its words).
- `pe_ok` (253 to 266): the two `index_mle`s through `Cw.indexMleSafe` (point `OwnSlice.of_bufT` from `PtOk`), their results' frame stores; `BaseM` by `base_none` (their `Out` is empty) and `bs_slot`.
- **Claims**: 155's `ClaimPreT` at 48's two calls, `grow_one`'s `GrowPreT` at both, `index_mle`'s pre at both, all proved (conditional on 48's `PreT`).

## S2-D4. The bytecode's share, first part (`Bs1`: pc 532 to 596)

- `scb_sealed`: `sumcheck` (85) sealed in 48's frame (slot 40 bytes, `eq_factors` none or in a window and aligned), post via `tr_slot_post`. `bs1_ok`: `next_scalar` (error to 548), the share's stores, `sumcheck` (its `eq_factors` the static `d_c96_2ea9ab91`: `bs1_ok` takes `inWindow L.d_c96_2ea9ab91.addr (24 * 4) = true ∧ aligned` as a hypothesis, which the `Table` instance discharges by `TranscriptT7b.eqFactorsStatic.1` at `link`; the executor leaves `hi + lo`, rewritten by `hL.d_c96_2ea9ab91`), error to 704 (`x10 = -1`), the claim's stores; `BS1Inv` (`x19` the challenges' pointer, `x9 = 4`, `SlOk` of the challenges, `BaseM`, `CMem`, claims). `ns_not_out`: a transcript call's `Out` misses every word below `top` outside its slot (`Ctx.hT`: the transcript lies at or above `top`).
- **Ledger**: 85's obligation entry notes 48's step 288 proved (not struck: other sites remain, and 48 is not total).

## Lessons (Session 2)

- `omega` "maximum recursion depth" on `t - 992 ≤ x ⊢ t - 1152 ≤ x` again (the batch-2 lesson): avoid by stating keep facts over ranges `[a, b)` (`kF a b ...`) and proving `t - 1152 ≤ a` with `a` a literal offset.
- `(top + c).toNat` for `c = 2^64 - k`: compute `k` correctly (`sp + 0x2c8` is `top - 440`, not 456); `omega`'s counterexample with a `j ≤ 1` division atom was the symptom.
- `rw [h]; rfl` after `rw` into a `Tactic.rf` register file: `rw`'s own `rfl` does not close `rf ... x10 = v`; `rfl` does. Anonymous constructors against `XInv` with `R` still a metavariable fail (`True` expected): `refine herr pc _ _ h ?_` first.
- Simp in `SlPre`/`ScbPre` turns `r .x11 = regs .x12` into `True`: give `trivial`.

## Evidence (Session 2)

- `runW7c4s2/bld.sh Rv64mc.Proof.Bus.BusBalT.Bs1` (slot script, `ulimit -v 25165824`, `LEAN_NUM_THREADS=4`) -> `Build completed successfully (4957 jobs).` (it imports every part); each module built and was committed on its own (no warning; the build fails on linter warnings, which caught an unused `hL` and two needless `try`s).
- `grep -n "sorry\|admit\|native_decide\|bv_decide\|maxHeartbeats" Rv64mc/Proof/Bus/BusBalT/*.lean` -> no hits; no line over 120 characters (Python character count); no em-dash or en-dash.

## Not done (Session 2; in order)

Template label = pc / 2; the scratch disassembly is `runW7c4s2/t48.txt` (by label). Each part's interface is fixed by `Cuts.lean` (or the private invariants named).

1. **Bytecode share, second part** (596 -> 728, steps 298 to 364): from `BS1Inv`. `next_scalar` (301, `ns_sealed`; error to 298 = step 149), stores `sp + 0x90`/`0x98`, the two slices at `sp + 0x2c8`..`0x2e0` (`([sp + 0xf0], log_bytecode)`, `(x19, x9)`), `concat` (317: `ConcatSliceET.SpecT`; needs a sealed wrapper: `SretPre`, slices `SliceT` (heap, below `NEXT`, `OffStack`) from `PtOk` and `SlOk`; post `VecT` at `sp + 0x240` = `BInv`'s bytecode point, `SretVecOut`). Then the `checked` byte `[x22 + 0x160]` (a transcript field; `TranscriptAtT` should give its window): zero goes straight to 728; else `eq_kernel` (324: `EqKernelT.PreT`, slot `sp + 0x2c8`, point `(x19, 4)` `SliceT`; post `VecT` of length `1 << 4 = 16`), `dot` (330: `DotSafeT.dotSafe`, equal lengths 16 and the weights' 16), `E::mul` (334), the two comparisons with `sp + 0xb0`/`0xa8` (error 132 = step 66 with `x10 = 12`), `Bytecode::evaluate` (344: `EvaluateT.PreT`: slot `sp + 0x2c8`; the bytecode `[x23 + 0x90]` 32 bytes in a window, owned, `VecT 24` and `BlocksW` at the callee's stack pointer: from `LayoutT` at the entry by `BlocksReprT.blocksW_of` with stack top `0xc0000000` (so `Owned` means below `NEXT m`) and `EvaluateT.blocksW_keep` (every word below `NEXT m` kept: `keep_low`; at or above `0xc0000000` kept: nothing 48 writes lies there, from `out_ge`); the point `(*(sp + 0x248), *(sp + 0x250))` `EqKernelT.SliceT` from the bytecode point's `VecT`; post `True`), its `Err` (tag nonzero) to 1800 with `x11 = 16`, the value comparison to 1796; then 728 with `BInv`.
2. **Framework and forms** (728 -> 954): as Session 1's item 3; ends in `LInv 0` with `M0` the memory just before `from_elem::<Form>` (159), so that `ClaimsT env M0` holds and the forms (from 159 and 160, `Fresh`) lie above `NEXT M0`; `FSep` at the start from `FromElemVecFormT.ElemsT` with `EmptyFormsT` (every `Form` of capacity 0: no terms buffer, so `FormFoot` is empty) and the outer buffer `Fresh`; `TotOk` with `(0, 8, 0)`.
3. **Side loop** (954 -> 954 / 1686): Session 1's item 4, against `LInv k` -> `LInv (k + 1)` or `OInv` at `k = 2`; needs the stronger `add_scaled` post (S2-D1's finding) or a revised `FSep`.
4. **`Ok`** (1686 -> 138): from `OInv`, the fifteen stores, `FInv` (`ResOk` by `GkrT.vecT_of` from the words, `BusFormsT` kept: the result lies in the caller's frame, apart from the heap and the frame).
5. **Assembly, `Table`, ledger**: as Session 1's item 6, now also chaining `cl2_ok` and `bs1_ok` (whose `hst` comes from `TranscriptT7b.eqFactorsStatic.1`); the obligations to strike when 48 is total: 153 (step 177), 150 (three calls), 155, `grow_one`, `index_mle`, 85 at 288, 158, 159, 160, 161, 163, 146, 137, the transcript chain.

## Where to look hardest (Session 2)

- `LInv`'s `FSep`/`TotOk` against what the side loop can maintain (S2-D1's finding), and `SideOk` against side 2's static weights.
- `Cw.GoPost`'s narrowed `FKeep` (16 bytes): proved from `GrowOut` in `go_sealed`.

# Session 3a (base `d6f38c8a6`)

Same worktree and branch. Head: `5d76edef4`. Commits, oldest first:

- `0e8e900af` feat(formal): verify_bus_balance's bytecode point (BusBalT.Bs2a)
- `b95d717ef` feat(formal): verify_bus_balance's bytecode check (BusBalT.Bs2b)
- `7932d75b7` style(formal): BusBalT.Bs2b's lines within 120 columns
- `202549ff1` feat(formal): verify_bus_balance's result stores (BusBalT.Ok)
- `dd274ca2b` feat(formal): verify_bus_balance's total from its parts (BusBalT.Total) (also adds `SideStmt.lean`, copied verbatim from `formal/rv64mc-total-t3b-3s` at `4010f3935`)
- `5d76edef4` docs(formal): verify_bus_balance's new parts and total in the README and the ledger

No existing module edited; no `sorry`, raised `maxHeartbeats` or axiom. Row 48 stays `no` (two parts are hypotheses of `total`).

## S3-D1. The bytecode's share, second part (`Bs2a`: pc 596 to 636; `Bs2b`: 636 to 728)

- `Bs2a.bs2a_ok`: from `BS1Inv` (596) to `BS2Inv` (636, `BS1Inv` and the bytecode point `VecT` at `sp + 0x240`) or `err_ok` at 298. `next_scalar` through `ns_sealed`; `concat` through `cat_sealed` (`CatPre`: result slot and slices' array frame slots, `x12 = 2`, each slice `SlOk`; `sliceT_of_slOk` gives `ConcatSliceET.SliceT` from `SlOk` with `Windows.heapEnd_le`). Slice 0 is `(point, log_bytecode)`: `SlOk` from `PtOk` by `SlOk.le` (`log_bytecode ≤` the point's length); slice 1 is the challenges (`BS1Inv`'s `SlOk`). `heap_keep`: the heap below `NEXT` kept across a call from `BaseM` on both sides and `HKeep`.
- `Bs2b.bs2b_ok`: from `BS2Inv` (636) to `BInv` (728), or `err_ok` at 132 (claim mismatch), 1800 (evaluate's `Err`, after the store at `x8 + 8`, `bres`), 1796 (share mismatch). `ek_sealed` (`eq_kernel`, point `SlOk`), `dt_sealed` (`dot` via `DotSafeT.dotSafe`; `DtPre` fixes both lengths to `16`, so both buffers are live and `Owned`), `E::mul` unsealed (`base_none`), `ev_sealed`. `binv_mem`: `BInv`'s memory facts from `FR` over `[sp + 0xa0, sp + 0x258)` and the heap.
- **Finding (contract change): `Bytecode::evaluate` needs the bytecode's header (`[Layout + 0x90]`, 32 bytes) at the call, but `Ctx` gives it only owned at `top` at the entry**; owned means below `NEXT` (kept, `keep_low`) or at or above `top`, where the function writes its `Out` (the result, the sponge, the stream offset) and nothing in `Ctx` puts the bytecode apart from them. So `ev_sealed`, `bs2b_ok` and `total` take `BcApart regs m` (`Bs2b.lean`): the bytecode's 32 bytes `Apart` from the result (120 bytes) and from the transcript (`Layouts.Transcript.byteSize`). `keep_bc` then keeps them. `total` proves a second contract `specTB` (`Total.lean`: precondition `PreTB = Ctx ∧ BcApart`, post and `Out` as `specT`) beside `specT`, which stays unproved. At `walk`'s one call (label 133) the bytecode is `walk`'s argument `a1` (`walk` passes `x19 = a1` to `build_layout` at label 79), at or above `walk`'s top or on the heap, and the result (`sp + 0x2c0`) and the transcript (`sp + 0x98`) are in `walk`'s frame: so `BcApart` holds there, an obligation on `walk` (recorded in the ledger's `walk` entry). Rejected: tracking the result and the transcript unchanged from the entry (the transcript's sponge changes; every earlier invariant would change).
- `BlocksW` for `Bytecode::evaluate`: `blocksW_of` at stack top `0xc0000000` (owned there means below `NEXT m`), then `EvaluateT.blocksW_keep` (below `NEXT m` by `keep_low`, at or above `0xc0000000` by `keep_high` and `out_ge`); an empty blocks vector by `blocksW_zero` (a dangling pointer is not owned).

## S3-D2. The result's stores (`Ok.ok_ok`: pc 1686 to 138)

- From `OInv` to `FInv` (then `fin_ok`). One executor run (needs `h16` for the frame stores' alignment; without it the run times out). The 21 stores' memory is `OkMem top x M` (an `abbrev` matching the executor's term); `ok_fin` proves `BaseM` (an explicit chain of `bs_slot`, `bres`, `bres0`: a `repeat first | apply bres ...` loop hit maximum recursion unifying `x + ofNat ?k` with `x`) and `ResOk` through `ok_res` (each header copied: `vecT_copy`, `claims_copy`, `GkrT.vecT_of` for the point, `busForms_keep`), the memory below the stack kept (`low_set` chain), the reads by the `rdr` macro (`rd_r0`, `rd_0r`, `rd_rf`, `rd_rf0`).

## S3-D3. `total` (`Total.lean`)

- `total` proves `specTB env p i need` from: `hn : 1152 ≤ need`, the callees' contracts each with `1152 + needX ≤ need` (the same as the parts), `hst` (the static `eq_factors`' window, discharged by `TranscriptT7b.eqFactorsStatic.1` at `link`), and the two open parts:
  - `hfw : FwT env p i need` (defined in `Total.lean`): `∀ {Q ret top rest regs m}, (∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩) → env.stackLimit.toNat + need ≤ top.toNat → top.toNat % 16 = 0 → Windows env top m → Ctx env top regs m → (∀ R M, LInv env ret top regs m 0 R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 954, ret, top⟩ :: rest, R, M⟩) → ∀ R M, BInv env ret top regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 728, ret, top⟩ :: rest, R, M⟩`.
  - **the side loop's hypothesis, exactly** `hside : SideLoopT env p i need` (`SideStmt.lean`, verbatim from the side-loop worker's `4010f3935`): `∀ {Q ret top rest regs m}, (abort → Q) → env.stackLimit.toNat + need ≤ top.toNat → top.toNat % 16 = 0 → Windows env top m → Ctx env top regs m → (∀ R M, OInv env ret top regs m R M → rvIsa.Total … ⟨⟨i, 1686, ret, top⟩ :: rest, R, M⟩) → ∀ R M, LInv env ret top regs m 0 R M → rvIsa.Total … ⟨⟨i, 954, ret, top⟩ :: rest, R, M⟩`, with the same `need` as `total`.
- Chain: prologue (`rv_autoT stop [28]`, `EInv` as `GkrT.total`), `bl_ok`, `gk_ok`, `sc_ok`, `cl1_ok`, `cl2_ok`, `bs1_ok`, `bs2a_ok`, `bs2b_ok`, `hfw`, `hside`, `ok_ok`, `fin_ok`; every error start by `err_ok`. Axioms pinned (`#guard_msgs` on `BusBalT.total`: `[propext, Classical.choice, Quot.sound]`).

## Evidence (Session 3a)

- `runW7c4s3/bld.sh Rv64mc.Proof.Bus.BusBalT.Total` -> `Build completed successfully (5041 jobs).` (imports every part; the build fails on warnings, none). Each module built and committed on its own (`Bs2a` about 6 s, `Bs2b` 8 s, `Ok` 14 s).
- `runW7c4s3/lint.sh` on the new modules: no line over 120 characters, no `sorry`/`admit`/`native_decide`/`bv_decide`/`maxHeartbeats`, no em-dash or en-dash.

## Not done (Session 3a; current)

1. **Framework and forms (`FwT`, 728 -> 954)**: not written. Obstacle found: `LInv`'s `FSep` needs every piece of the forms at or above `NEXT M0` (the snapshot before `from_elem::<Form>`), including each element's buffer of `from_elem::<Vec<Form>>`'s result; `FromElemVecFormT.PostT` (`ElemsT`) states the elements' buffers apart from the result's block and from each other, but not where they lie, so nothing excludes an element's buffer aliasing the claims. The fix is a second contract of `from_elem::<Vec<Form>>` (index 160) beside `FromElemVecFormT.SpecT`, adding: each element's buffer, unless empty, at or above `NEXT` at the call or the argument's buffer (`vecPtr m (regs .x11)`, fresh since `M0` by `FromElemFormT.PostT`'s `Fresh`). Its proof is `FromElemVecFormT.total`'s with the extra conjunct carried through `Res`, `fin_mem`, `move_mem`, `step_mem` (the internal `DoneV`/`FootV` already place the clones between the result's block's end and `NEXT`). With it the part is: `gpow` twice (`GpowT`, pre `True`), `closure2` twice (`FrameworkT.PreT`: captures at `sp + 0x258..0x278`, the weights and `memory` buffers live from their `VecT`s; post `VecT` of 3 at `sp + 0x2d8`, `sp + 0x328`), the empty `Form` `(0, 8, 0)` at `sp + 0x3d0` and totals `(0, 8, 0)` at `sp + 0x280`, `from_elem::<Form>` into `sp + 0x2b0`, `from_elem::<Vec<Form>>` into `sp + 0x298` with `n = [Layout + 16]`, the sides' stores (side 2's weights the static `d_c16_4cbbd8ca`: `SideOk` needs `inWindow` and alignment of it, a static-data hypothesis like `hst`), then `LInv 0` with `M0` before `from_elem::<Form>`. Note: `closure2`'s second call reads `sp + 0xb8..0xd0` before they are set (any value: `FrameworkT` leaves `a4..a7` free). Cut it in two (calls, then stores) as the earlier parts.
2. **Side loop**: the other worker's (`SideLoopT`).
3. **`Table` instance** (coordinator): `total`'s arguments as listed in Session 1's item 6 for the callees used here, plus `TranscriptT7b.eqFactorsStatic.1` for `hst`, the framework part's and the side loop's theorems for `hfw`, `hside`. Row 48 `yes` and the obligations to strike (Session 2's list) once both parts are proved. `walk`'s proof must use `specTB` (and so discharge `BcApart`).

## Where to look hardest (Session 3a)

- `BcApart` and `specTB`: a precondition beyond `specT`'s; check the argument at `walk`'s site.
- `FwT`'s shape: no error exit (the framework part's calls only abort); it must match what the framework proof gives.

# Session 4a (base `5d76edef4`)

Same worktree and branch. Head: `761e5874a`. Commits, oldest first:

- `63f2e12b4` feat(formal): from_elem::<Vec<Form>>'s second contract, the elements' buffers above NEXT or the argument's (FromElemVecFormFreshT)
- `514d933f5` feat(formal): verify_bus_balance's framework part's sealed calls and forms facts (BusBalT.FwBase)
- `c273620dc` feat(formal): verify_bus_balance's framework closures (BusBalT.Fw1)
- `142e78106` style(formal): BusBalT.Fw1's lines within 120 columns
- `084c2480d` feat(formal): verify_bus_balance's forms (BusBalT.Fw2)
- `82cc7bb6f` feat(formal): verify_bus_balance's sides' records, to the side loop's head (BusBalT.Fw3)
- `5b62eb23c` feat(formal): verify_bus_balance's framework and forms part, FwT (BusBalT.Fw)
- `761e5874a` docs(formal): verify_bus_balance's framework part (FwT proved) in the README and the ledger

No pre-existing module edited (only modules added this session; `FwBase.FormsOk.keep` was widened to admit an empty buffer in the commit that first used it). No `sorry`, raised `maxHeartbeats` or axiom. Row 48 stays `no` (the side loop, `SideLoopT`, is still a hypothesis of `total`).

## S4-D1. `from_elem::<Vec<Form>>`'s second contract (`Proof/Layout/FromElemVecFormFreshT.lean`)

- **What**: `SpecT := HoldsT env p i need (FromElemVecFormT.PreT env) (PostT env) SretVecOut AbortStop`, `PostT := FromElemVecFormT.PostT ∧ LocT env m m' (vecPtr m' (regs .x10)) (regs .x12).toNat (vecPtr m (regs .x11))`, where `LocT env m M P n a := ∀ i < n, (vecLen M (P + 24 i)).toNat = 0 ∨ (env.next m).toNat ≤ (vecPtr M (P + 24 i)).toNat ∨ vecPtr M (P + 24 i) = a`. `SpecT.toSpecT` gives the first contract (`Isa.TContract.mono`, dropping `LocT`). `Table/LayoutT7c4f.fromElemVecFormFresh` instantiates it with the same arguments as `FormT6a.fromElemVecForm`.
- **Pre**: the first contract's `PreT` itself (the definition is reused, not restated), so every call site discharges it as before.
- **Proof**: not a rerun of the memory lemmas: `fin_mem`, `move_mem`, `step_mem`, `after`, `call_ok` are reused from `FromElemVecFormT`. The clones' places follow from `DoneV`'s `FootV` (each clone's buffer at or above the result's block's end) and `Blk` (the block at or above `NEXT` at the call): `move_loc`. The moved element's buffer is the argument's (its header copied, `r8`). `fin_post` carries `LocT` through the result's three stores (`LocT.keep_below`). Only the executor runs that end in the postcondition are restated (`exit`, `fin`, `move`, `loop`, `total`, the same scripts with `PostT` and `LocT` threaded).
- **Rejected**: carrying the fact through `Res`/`DoneV`/`step_mem` themselves (the brief's suggestion); unnecessary, since `DoneV` and `Blk` already imply it at the move.

## S4-D2. `fw_ok : FwT env p i need` (`Proof/Bus/BusBalT/Fw.lean`)

- **Exact statement**: `theorem fw_ok (env) (p) (i) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {need needG needF needE needV : Nat} (hn : 1152 ≤ need) (hnG : 1152 + needG ≤ need) (hnF : 1152 + needF ≤ need) (hnE : 1152 + needE ≤ need) (hnV : 1152 + needV ≤ need) (hgp : Layout.GpowT.specT env p L.gpow.idx needG) (hfc : FrameworkT.specT env p L.closure2.idx needF) (hfe : Layout.FromElemFormT.SpecT env p L.form_AsSpecFromElem_FromElemGlobal.idx needE) (hfv : Layout.FromElemVecFormFreshT.SpecT env p L.vecForm_AsSpecFromElem_FromElemGlobal.idx needV) (hst : inWindow L.d_c16_4cbbd8ca.addr 16 = true ∧ L.d_c16_4cbbd8ca.addr.toNat % 8 = 0) : FwT env p i need`. `FwT` is `Total.lean`'s, unchanged. Axioms pinned (`[propext, Classical.choice, Quot.sound]`).
- **`hst` at the image**: `inWindow Verifier.Bus.VerifyBusBalance.link.d_c16_4cbbd8ca.addr 16 = true ∧ ... % 8 = 0` holds by `decide` (checked in a scratch file under `namespace Rv64mc.Table.X` with `open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof`, importing `Rv64mc.Table.TranscriptT7b`; exit 0). Not committed: the coordinator's `Table` instance of 48 can state it beside `TranscriptT7b.eqFactorsStatic` (same `decide`).
- **Parts** (each its own module, each one executor run):
  - `Fw1.fw1_ok`: `BInv` (pc 728) to `F1Inv` (pc 818): the captures' five stores (`S5`), `gpow` twice (`gp_sealed`, post `DtPost`), `closure#2` into `sp + 0x2d8` (`fc_sealed`), the weights' copies to `sp + 0xb0`, `sp + 0xa8` (`S2`), `closure#2` into `sp + 0x328`. `F1Inv`: registers (`x9 = sp + 0x2d8`, the `Layout` words), `BaseM`, `CMem`, the claims, the bytecode point, both fingerprints `VecT`, the two copies equal to the weights' header words.
  - `Fw2.fw2_ok`: `F1Inv` to `F2Inv` (pc 856): totals `(0, 8, 0)` and the empty `Form` (`S6`), `from_elem::<Form>` (`fe_sealed`), the tables' length to `sp + 0xc0`, `from_elem::<Vec<Form>>` (`fv_sealed`, second contract). `F2Inv` adds `x18`, `x19`, `x22 = 8`, the totals' words, `sp + 0xc0`, the forms `VecT 24` with length `m.getMem (a + 16)`, and `∃ M0` (`M0 = S6 top M`, the memory at `from_elem::<Form>`'s call) with `Since`, `ClaimsT env M0`, `FR` over the claims' header, `FormsOk env (env.next M0) M P n`.
  - `Fw3.fw3_ok`: `F2Inv` to `LInv 0` (pc 954): the 31 frame stores, stated once as `FwMem` (`W23` then eight more; the executor's term unifies with it), and `fw3_inv` proves `LInv 0` at `FwMem` outside the executor context.
- **Invariants carried** (`Fw1.lean`): `KR top M X` (`FR` over `[top - 992, top - 984)` and `[top - 936, top - 552)`: the values' length, the point, `BL3`, weights, `memory`, claims, bytecode point; no store or call of the part writes there) and `HK env M X` (the heap below `NEXT` at `M`), with `KR.setT`, `KR.fk`, `HK.setT` and `kr_mem` (CMem, claims, bytecode point from them). Other frame words through `FR` ranges (`FR.setT`, `FR.fk`).
- **Forms** (`FwBase.lean`): `FormsOk env W M P n := ElemsT env True M P n ∧ (n = 0 ∨ W ≤ P) ∧ ∀ i < n, len_i = 0 ∨ W ≤ ptr_i`. From `fv_sealed`'s post: `ElemsT` with `EmptyFormsT` of the argument (its three `Form`s of capacity 0, from `FromElemFormT.PostT`'s caps; the third's is the empty element's, `0` by the stores), the buffer `Fresh` since the call (so above `NEXT M0`), `LocT` (a clone's above `NEXT` at the call, else `from_elem::<Form>`'s buffer, `Fresh` since `M0`). `fsep_of` gives `FSep env W M P n` (every `FormFoot` empty: capacity `0`, so length `0`) and `BusFormsT`. `FormsOk.keep` across the stores. `TotOk` with the totals `(0, 8, 0)` (capacity 0, left disjunct). Side 2's fingerprints `(0, 8, 0)` by `vecT_e`.
- **Which callee pre each call discharges, from what**: `gp_sealed`: `GpowT`'s pre is `True`. `fc_sealed`: `FrameworkT.PreT` from `FcPre` (slot `FSlot`, captures' five words read through the stores, the weights' and `memory`'s `VecT` from `CMem` through `KR`/`HK`; buffers by `bufw`). `fe_sealed`: `FromElemFormT.PreT` from `FePre` (both slots `FSlot`, the element's words `0` read through the stores; `vecT_e`). `fv_sealed`: `FromElemVecFormT.PreT` from `FvPre` (slots, `VecFormT` of `from_elem::<Form>`'s result through the `sp + 0xc0` store, `vecFormT_set`; `n * 24 < 2^63` from `LayoutT`'s tables `VecT 80`).

## Lessons (Session 4a)

- `omega` hits "maximum recursion depth" on the pure-`Nat` goal `x < t - 904 ⊢ x < t - 552` (reproduced in a two-line scratch file, with or without `1152 ≤ t`). `Nat.lt_of_lt_of_le h (Nat.sub_le_sub_left (by decide) t)` avoids it; goals without a free `x` (`t - 1152 ≤ t - 992`) are fine.
- A `repeat (first | exact KR.refl | refine KR.setT ...)` over a 31-store chain timed out in `whnf`: `exact KR.refl` first tries to unify the chain with `M`. Put the base case last: `(repeat (refine KR.setT ...)); exact KR.refl`.
- Large final memories: state them once as an `abbrev` (`FwMem`) from the executor's printed term and prove the invariant in a separate lemma against it; the `exact hnext _ (FwMem ...) (fw3_inv ...)` unifies by unfolding the `abbrev`.
- `lake env lean` on a module reads its imports' `.olean`s: after editing an imported module of this session (`FwBase`), rebuild it with `lake build` before checking its importers.

## Evidence (Session 4a)

- `runW7c4s4/bld.sh Rv64mc.Proof.Bus.BusBalT.Fw Rv64mc.Table.LayoutT7c4f Rv64mc.Proof.Layout.FromElemVecFormFreshT` -> `Build completed successfully (5638 jobs).` Each module built and was committed on its own. `runW7c4s4/chk.sh` on each `Fw*.lean`: 0 warnings. Module checks: `FromElemVecFormFreshT` about 8 s, `Fw1` 6 s, `Fw2` 6 s, `Fw3` 15 s.
- `grep -rn "sorry\|admit\|native_decide\|maxHeartbeats"` over the new modules: no hits; `runW7c4s4/lint.sh`: no line over 120 characters, no em-dash or en-dash.

## Not done (Session 4a; current)

1. **Side loop**: the other worker's (`SideStmt.SideLoopT`, from `LInv 0` to `OInv`).
2. **`Table` instance of 48** (coordinator): `total env p i L ... hfw hside` with `hfw := fw_ok env (liftProg fns) _ link tmpl_eq wf hn hnG hnF hnE hnV (gpow's Table theorem: LayoutT.gpow) (BusT2.framework) (FormT6a.fromElemForm env hnext hend hd) (LayoutT7c4f.fromElemVecFormFresh env hnext hend hd') hst` with `hst` by `decide` (see S4-D2), the stack bounds `1152 + needX ≤ need` by `decide` as for the other callees. Row 48 `yes` and the obligations to strike (Session 2's list, plus 157, 158 at both calls, 159, 160) once `SideLoopT` is proved.
3. `walk`'s proof must use `specTB` (and so discharge `BcApart`), as Session 3a says.

## Where to look hardest (Session 4a)

- `FromElemVecFormFreshT.LocT`'s third case (`= vecPtr m (regs .x11)`): read at the call's memory, which is what `fw2_ok` needs (`from_elem::<Form>`'s result's pointer, `Fresh` since `M0`).
- `fw3_inv`'s `SideOk` for side 2: the weights' pointer is the executor's `L.d_c16_4cbbd8ca.hi + L.d_c16_4cbbd8ca.lo`, rewritten to `.addr` by `hL.d_c16_4cbbd8ca` before `hst` applies.

# Session 5 (integration)

Base `761e5874a`. Same worktree and branch. Head: `c54a09f29`. Commits, oldest first:

- `3c1c46895` merge of `67cd90810` (`formal/rv64mc-total-t3b-3s`: the side loop's body, `bloop`, `AddScaledFreshT`, `CloneCap`, `SideDot`, the two `LInv` commits `d48b022ee`, `40bf7b17a`): clean.
- `d7e7e3e4f` merge of `156f7bee8` (`formal/rv64mc-total-t3b-3se`: `SideESum`, `SideE1` to `SideE6`, `SideOk`): clean (its `Cuts`/`SideD`/`SideInv`/`SideK` identical to the first's).
- `d57b57132` merge of `a20d827ad` (`formal/rv64mc-safety`): conflicts only in `README.md` and `notes/total-status.md`, resolved by `campaign/scripts/resolve.py` (225 rows `yes` after, as on the PR head; `merge3.py` not needed).
- `d97bb9213` feat: `fw_ok` gives the new `LInv 0`.
- `ce079a823` feat: `BusBalT.Full.total'`; the side loop's `CMem` (`SideB4`..`SideB9`) renamed `CnMem`.
- `523b16dee` feat: `Table/BusT7c4.lean`: `verifyBusBalance`, `busFormsT_eq`.
- `c54a09f29` docs: row 48 `yes`, obligations struck, README.

## S5-D1. `LInv 0` from the framework part (`Fw2`, `Fw3`)

- **What**: `F2Inv`'s `∃ M0` gains `(env.next m).toNat ≤ (env.next M0).toNat` (as `LInv`'s); `fw2_ok` gives it from `F1Inv`'s `BaseM` (`hB.1.1.1`, `NEXT m ≤ NEXT M`) and `NEXT (S6 top M) = NEXT M`. The widened `Since` (every word below `NEXT M0` kept) from `HK env M m2` (the heap below `NEXT M` kept to the call's end) and `HK env M (S6 top M)`: `m2 a = M a = M0 a`. `fw3_inv` takes the new conjunct and passes it; `Since`'s keep through the 31 stores by `HK` again; `0 ≤` the values' length by `Nat.zero_le`. `Fw2`'s `hHs` (the old `HKeep` across the length store) and `Fw3.hkeep_hk` became unused and were removed (`FwBase.hkeep_trans` is now unused too; left, harmless).
- **Evidence**: `lake build Rv64mc.Proof.Bus.BusBalT.Fw Rv64mc.Proof.Bus.BusBalT.SideOk Rv64mc.Proof.Bus.BusBalT.SideB12 Rv64mc.Proof.Bus.BusBalT.Total` -> `Build completed successfully (5251 jobs).`

## S5-D2. `total'` (`Proof/Bus/BusBalT/Full.lean`)

- **What**: `total'` proves `specTB env p i need` with no part hypothesis: `total … (fw_ok … hst2) (side_ok … (fun … => bloop …))`. Hypotheses: `hp`, `hL`, the stack bounds `1152 + needX ≤ need` (37 of them), the callee contracts (`total`'s, `fw_ok`'s four, `side_ok`'s eight, `bloop`'s five new ones: `ConstantAlT`, `AddScaledFreshT`, `PaddingWeightOwnT`, `FormEvaluateT`; `E::mul`, `panic_bounds_check`, `slice_index_fail` shared), and two static-data facts: `hst` (`eq_factors` at `d_c96_2ea9ab91`) and `hst2` (side 2's weights at `d_c16_4cbbd8ca`, in a window and aligned). `BLoopT` is a `def`, so `bloop` enters through a `fun` with its statement's binders. Axioms pinned.
- **Name clash found**: `SideB4.CMem` (the block loop's constant-form memory) and `Keep.CMem` (the claims part's frame facts) are both `Rv64mc.Proof.Bus.BusBalT.CMem`; nothing imported both chains before `Full`. Renamed the side loop's to `CnMem` (word-boundary `sed` over `SideB4` to `SideB9`; no statement of another module mentions it). No other duplicate top-level name in `BusBalT/` (checked by a grep over every `def`/`theorem`/`abbrev`).
- **Evidence**: `lake build Rv64mc.Proof.Bus.BusBalT.Full` -> `Build completed successfully (5253 jobs).`

## S5-D3. The `Table` theorem and `busFormsT_eq` (`Table/BusT7c4.lean`)

- `busFormsT_eq : BusBalT.BusFormsT = TableSumcheckT.BusFormsT := rfl`: drift between 48's post and 54's pre fails the build.
- `verifyBusBalance (env) (hnext) (hend) (hd : HashT.KeccakTables env) (hc : FieldT.ClmulTable env) (hdiv : Scaled::new's divisor InData) (hfd : spec_from_iter_nested's word InData) (hfe : from_elem::<Form>'s d_c8_51ab739d InData) (hfv : Vec<Form>::clone's two words InData) : BusBalT.specTB env (liftProg fns) Idx.Verifier.Bus.VerifyBusBalance Needs.Verifier.Bus.VerifyBusBalance`. Every hypothesis is an environment fact already in the legend (`env`, keccak tables, clmul table, the `InData` words of 152's, `FormT6a.fromElemForm`'s and `LayoutT7c4f.fromElemVecFormFresh`'s rows). Callees as listed in Session 1's item 6, with `LayoutT7c4f.fromElemVecFormFresh`, `LayoutT7c4s.addScaledFresh`, `FormT6e.constantAl`, `BusBalT.dotAny` at `dot`'s link (need `Needs.Verifier.Multilinear.Dot`), `BusBalT.sumChainAny` (need `0`), `TranscriptT7b.eqFactorsStatic.1` for `hst`, `by decide` for `hst2` and all 37 stack bounds. Axioms pinned: `[propext, Classical.choice, Quot.sound]`.
- **Evidence**: `lake build Rv64mc.Table.BusT7c4` -> `Build completed successfully (6064 jobs).` (no warning; the module elaborates in about 2 s).

## S5-D4. Ledger and README

- Row 48 `yes` (module column lists the parts, `Total`, `Full`, the second contracts used; `Table` theorem `BusT7c4.verifyBusBalance`; open hypotheses: env; keccak tables; clmul table; Scaled::new divisor, from_iter bound, from_elem::<Form> bound, Vec<Form> clone bounds (InData)). Second contracts recorded in their functions' rows: 163 (`AddScaledFreshT`, `LayoutT7c4s.addScaledFresh`), 165 (`CloneCap`, `LayoutT7c4s.cloneUsizeCap`), 28 (`SideDot.dotAny`), 34 (`SideESum.SumChainAnyT`). Summary counts left to the merge (row 48 adds one function, 949 instructions).
- Obligations struck (whole bullets): 153 at step 177, 158 at both calls, 150 at the three calls, 159, 160, 161 at step 344 (48's own `LayoutT` facts stay `walk`'s). Met-for-48 sentences added to the shared bullets: `Form::evaluate` (146) at 770, `sumcheck` (85) at 288, `add_scaled` (163) at 725 and 740, `eq_above` (101) at 540 and 592, `eq_kernel` (137) at 324, `dot` (28) at 330 and 653, `concat` (87) at 317, the transcript chain's 48 sites. `walk`'s obligation on 48 (label 133) now names `Table/BusT7c4.verifyBusBalance` of `specTB`.
- README: the `Proof/` bullet lists the side loop's modules, `Full`, `AddScaledFreshT`/`CloneCap`; `Table/` list adds `LayoutT7c4s`, `BusT7c4`.

## Not done (Session 5; current)

1. **`ClaimsFresh` (step 4 of the brief): not started; left for a separate session.** Why it is heavy: the fact must reach `OInv`, but `LInv` carries only `∃ M0` facts and nothing about the claims' buffer relative to `NEXT m`, so it cannot be derived after the side loop from `SideLoopT`'s conclusion; and the post needs a new `FInv`/`fin_ok` chain. Plan, in order:
   - `ClaimsFresh env m M a := vecCap M a = 0 ∨ ((env.next m).toNat ≤ (vecPtr M a).toNat ∧ ∀ b, FPiece M (vecPtr M (a + 72#64)) (vecLen M (a + 72#64)).toNat b → ¬ InRange (vecPtr M a) (48 * (vecCap M a).toNat) b)`; `specTC` beside `specTB` with post `PostT ∧ ClaimsFresh env m m' (regs .x10)` (no edit of `ResOk`).
   - Carry `(env.next m).toNat ≤ (vecPtr M (top - 648)).toNat` (the claims' header at `sp + 0x1f8`; `C1Inv` already has it): add it to `C2Inv` (`Cl2a`..`Cl2e`: `grow_one`'s new buffer is above `NEXT` at the call, `claims_grown`; the no-grow paths keep the pointer), `BS1Inv`, `BS2Inv`, `BInv` (`Cuts`), `F1Inv`, `F2Inv`, and `LInv` **as a top-level conjunct on `M`'s header** (not inside `∃ M0`): inside the side loop the header lies in `BKeep`'s third range `[top - 864, top - 512)`, so `lframe_keep` style keeps it; add it to `LFrame` (`SideInv`) to avoid touching each part's destructuring (`linv_lframe`, `linv_of`, `lframe_keep` change once).
   - `OInv` gains the pointer bound and the apartness; `SideE6.ee_ok`'s exit gives the apartness from `DMem`'s `M0`: the claims `Live` at `M0` (`ClaimsT M0`, header kept by `FR`), so below `NEXT M0`, while every piece is at or above `NEXT M0` (`FSep`'s first conjunct).
   - `Ok.ok_ok`: the fifteen stores copy the header (as `claims_copy`), so the pointer bound transfers; pieces at the result's `+ 72` are the frame forms' pieces (same words). New `FInvC`/`fin_okC`, `totalC`, `total'C`, `Table` theorem `verifyBusBalanceC`.
2. `walk`'s proof must use `specTB` (or `specTC`), discharging `BcApart` (unchanged from Session 3a).
3. Style debt inherited from the merged branches: `Cuts.lean:67` and `SideInv.lean:126` exceed 120 columns (left: fixing them rebuilds every `BusBalT` module).

## Where to look hardest (Session 5)

- `F2Inv`'s new conjunct and `Since` at `S6 top M`: `M0` is taken before `from_elem::<Form>`, after the claims are final, so the widened `Since` (every word below `NEXT M0` kept) holds because both calls and the length store write only fresh blocks and the frame (`HK`).
- The `CnMem` rename: a rename only (`git show ce079a823 -- formal/rv64mc/Rv64mc/Proof/Bus/BusBalT/SideB4.lean`).

## Close-out at the merge (by the coordinator)

Two reviewers (t48a: the main body and `Table`; t48b: the side loop). t48b clean. t48a's important finding R1-1 is the disclosed `ClaimsFresh` gap: `ResOk` does not say where the claims' buffer lies, which walk's later pushes need; `specTB` itself is sound and is what is merged. Disposition: deferred to the second contract `specTC` (ResOk ∧ ClaimsFresh), in progress on branch `formal/rv64mc-total-t3b-4`; the ledger's walk bullet is corrected in this merge. Nits recorded, not fixed: `Base.specT` documented but unproved (only `specTB` is), `Total.lean`'s docstring says its parts are unproved (`Full` proves them), `FwBase.hkeep_trans` unused, the `Since` `m` parameter unused, ledger row 163's wording weaker than `Ghost`, defence D1/D4 of the side loop superseded, four `48 cuts:` commit titles not conventional.
