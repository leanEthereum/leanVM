# Defence: wave 7, track T2, batch 3: `verify_stacked_opening` (66)

Base: `df6909353`. Branch `formal/rv64mc-total-t2-3`, worktree `/home/devops/leanEthereum/leanVM-t8`, not pushed. Commits: `705c39add` (contract, `BaseM`, the exit and the copy loop: `VerifyStackedOpeningT.Defs`, `Loop`), `cc7719d46` (`Mid`, `total`, `Table/WhirT7b3.verifyStackedOpening`), `6b0166dfc` (row 66, obligations, README). Head: `6b0166dfc`. **Function 66 is total.** No `sorry` under `Rv64mc/`; no statement of an earlier module changed (`git diff df6909353 --stat` touches only new files, `README.md`, `notes/total-status.md`). `campaign/scripts/lean-check.sh` is untracked as it was at the start.

Step numbers are `sites2.py`'s (step `k` is pc `2k`).

## Facts about the template that shaped the contract

- Arguments: `a0` transcript (`s3`), `a1` root (`s0`), `a2` `log_n` (`s2`), `a3` `log_inv_rate` (`s1`), `a4`/`a5` the claims' pointer and count (`s5`, `s4`). Frame 128 bytes, ten saved slots (`ra`, `s0`, `s1`, `s2` to `s8`) at `top - 8` .. `top - 80`; `s9` to `s11` untouched (carried as register equalities to the exit).
- Steps 17 to 45: `values = claims.map(|(_, v)| *v).collect()`: `alloc(16 n)` (null to `handle_error`), or the dangling `8` for none; the header at `sp + 0x18`; `reserve(n)` (keeps it, `hdr_reads`); the copy loop (steps 46 to 52) reads each claim's words at `c + 80 j + 64`, `+ 72` (the `E` after the 64-byte `StackWeight`) and stores them into the block. No `isize` check: `n` is bounded by the slice in a window.
- Steps 53 to 57: `n > 512` returns `a0 = 29` (to step 89, the exit). The block is leaked (bump allocator).
- Step 61 `sample(transcript)`, step 70 `powers(sp, gamma, n)` (the scales' vector at `sp`), steps 73 to 75 store the captures at `sp + 0x18` (`c`, `n`, `sp`), step 79 `dot(scales, values)`, step 88 `verify_whir` (74) with the target, the root `a1` and the captures `sp + 0x18`; its `a0` returned through the epilogue.

## D1. 66's contract (`VerifyStackedOpeningT/Defs.lean`)

- **What**: `PreT env regs m` = `TranscriptAtT m a0 ∧ OwnedT m sp a0 ∧ sp ≤ a0 ∧ OpeningsT m (m[a0 + 328]) ∧ InWin a1 32 ∧ a1 % 8 = 0 ∧ sp ≤ a1 ∧ Apart a1 32 a0 360 ∧ Apart a1 32 proof 48 ∧ SliceN env a4 a5 80 ∧ ∀ j < a5, WeightT m sp (a4 + 80 j) ∧ Apart (a4 + 80 j) 64 a0 360 ∧ Apart (a4 + 80 j) 64 a1 32`. `Out regs m b := InRange a0 360 b ∨ InRange a1 32 b` (74's `Out` at 66's registers). `PostT := TranscriptAtT m' a0 ∧ OwnedT m' sp a0 ∧ m'[a0 + 328] = m[a0 + 328]` (74's). `specT := HoldsT … PreT PostT Out (Stop := AbortStop)`.
- **Why**: 74's `PreT` minus what 66 builds itself (the captures and the scales' header, in its own frame), plus `SliceN` for the copy loop's loads (windows only: the values are not needed for safety). The claims' apartness is stated per claim (as 74's `CapAway`), so `walk` proves exactly what 74 asks. Per the coordinator's two points: the transcript facts, the root and the claims' `CapAway` all come from `walk` through `PreT`; 66's own-top `OwnedT` is never lowered-and-raised: `BaseM` carries `OwnedT M top a0` by `OwnedT.of_next` from the entry's (`base_call`, `base_store`), and `PostT`'s is `BaseM`'s at the exit.
- **Rejected**: the claims' slice apart from the transcript as a whole (`Apart a4 (80 n) …`): stronger than 74 needs, and 74's per-claim form is what 42 already owes.

## D2. Shared invariant and helpers (`Defs.lean`)

`Mem`/`BaseM` as 74's (ten slots, 128-byte frame, `Out` with the root in `a1`); `base_call`, `tr_frame`, `base_store`, `base_slot`, `base_fresh` ported from 74's `Defs` (704 to 128, 104 to 80, `x15` to `x11`); `base_weight` (`VerifyWhirT.weight_keep` through `BaseM`'s frame, the claim's 64 bytes outside `Out` by `PreT`'s apartness); `base_openings` (74's proof). The parts' states `MInv` (pc 118) and `LInv` (pc 92); `two_fresh` (the loop's two stores into the block); `base_of` (`BaseM` from a frame writing nothing: the entry, `TranscriptAtT.frameF`); `hdr`, `hdr_reads`, `grow_stack` (the header at `sp + 0x18` and `reserve`'s `out` in the frame below the slots).

## D3. Parts

- **`Loop.exit_ok`** (pc 178): from `BaseM` and `sp`, `s9` to `s11`, the return with `PostT` (as 74's `Exit`).
- **`Loop.loop`** (pc 92): `Total.loop` over `LInv k` (`k + 1` claims left; the measure `k` decreases: the back edge needs `k ≠ 0`, refuted from the `bne` by toNat). `BaseM` sealed in a `PLift` before the executor (unsealed, the executor took 35 s for one load: `rv_introT` exploded `BaseM` into forty hypotheses that every `omega` then searched). Exits: back edge (`ih (k - 1)`), `n ≤ 512` to `hmid` (`MInv`, the block an `OwnSlice` by `Fresh`), `n > 512` to `exit_ok`.
- **`Mid.midA`** (pc 118 to 142): `sample` (its `PreT` closed by the executor from `SpongeT` and the sponge owned, both from `BaseM`; the transcript after it by `tr_sample`, ported from 74's `tr_sample_m`), `powers` (its `PreT` closed by the executor: the frame slot `sp`), `BaseM` across both by `base_call`. `PInv`: the scales' vector `vecLen = n` and its buffer `OwnSlice` (`OwnSlice.of_bufT`).
- **`Mid.midB`** (pc 142 to 178): the three stores (`base_slot`), `dot` (`PreO` closed by the executor: `x13 = x11` from `vecLen`, both slices `OwnSlice`), `verify_whir` through `CallV`/`PostV` (74's `PreT`/`PostT` sealed: unsealed, the executor split `PreT` into thirty goals and unfolded `PostT` into the context), `callV_of` its precondition, `BaseM` after it by `base_call` (74's `Out` is the transcript or the root), then `exit_ok`.
- **`total`**: open the contract by hand, `PreT` in a `PLift`, `rv_symT` through the prologue, `alloc`, `handle_error`, `reserve` to pcs 92 and 118; the two contradictory paths (the second `n == 0` test against the first) refuted; `BaseM` by `base_of` (frame through the stores and the calls by `frame_call_own`, `frame_store`, `frame_call`; slots by `Saved.keep` and the stores' reads); `maxHeartbeats 300000` (fails at 200000, see the commit message).
- **Evidence**: `LEAN_ABORT_ON_PANIC=1 LEAN_NUM_THREADS=16 campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Table.WhirT7b3` -> `Built Rv64mc.Proof.Whir.VerifyStackedOpeningT.Mid (5.6s)`, `Built Rv64mc.Proof.Whir.VerifyStackedOpeningT (15s)`, `Built Rv64mc.Table.WhirT7b3 (1.4s)`, `Build completed successfully (5928 jobs).`, no warning from these modules; both `#guard_msgs in #print axioms` (`total`, `verifyStackedOpening`) pin `[propext, Classical.choice, Quot.sound]` in the build. `campaign/scripts/lean-check.sh Rv64mc/Proof/Whir/VerifyStackedOpeningT.lean 1200 24` -> `time 15.89 s, peak 3907460 KB`. `grep -rn "sorry\|admit\|native_decide" Rv64mc/Proof/Whir/VerifyStackedOpeningT* Rv64mc/Table/WhirT7b3.lean`: none. Lines at most 120 characters (Python, by characters).

## D4. `Table/WhirT7b3.verifyStackedOpening`

Hypotheses: exactly 74's (`hc`, `hk`, `hq`, `hmt`, `hst`, `hfe`, `hdiv`, `hnext`, `hend`), all in the legend. The seven `128 + Needs.callee ≤ Needs.66` bounds by `decide`. Callees: `RuntimeT.alloc`, `AllocT.reserveE`, `RuntimeT.handleError`, `TranscriptT3.sample`, `FieldT2.powers`, `WhirT7b.dotSlice`, `WhirT7b2.verifyWhir`.

## `PreT` at 66's one call site (42, step 697; `sites2.py verifyStackedOpening`, `cg.json`: 42 is the only caller)

`x10 = sp + 0x98`, `x11 = sp + 0x380`, `x12 = [sp + 0x2a8]`, `x13 = [sp + 0x68]`, `x14 = x21 = [sp + 0x460]` (the claims vector's buffer after the push), `x15 = x22` (its length after the push). Transcript conjuncts and `OpeningsT`: `walk`'s frame, the decoder's contract down the transcript chain. Root: `walk`'s frame slot, `0x98 + 360 = 0x200 ≤ 0x380`, apart from `main`'s proof. `SliceN` of 80-byte elements: the vector's `VecT` (heap buffer, aligned). Each claim's `WeightT` and apartness: 42's existing obligation for `extend_desugared` names the sources; the claims are on the heap, the transcript and root in `walk`'s frame. Recorded as a new obligation in `notes/total-status.md`.

## Which caller uses which conjunct of `PostT` and `Out`

`walk` (42) after step 697: `a0` compared with `-1` (a value); at step 702 `Transcript::finish(sp + 0x98)` needs `TranscriptAtT`, `OwnedT` (at `walk`'s stack pointer, which is 66's entry `sp`, as `PostT` states) and the proof's address (`PostT`'s third conjunct). `Out` (transcript and root only) keeps the claims for `drop_glue` at step 717 and every other word of `walk`'s frame.

## Ledger

Row 66 `yes`. Obligations: 66-calls-74 struck (met by `callV_of`); new: 42 calls 66 with `PreT`; `powers` (66's site by `midA`), the transcript chain (66's `sample` by `midA`), `evaluate_basis` (66's part by `callV_of`) annotated. README `Proof/` bullet and `WhirT7b3` in the `Table/` list. Summary counts left to the merge.

## Not done

Nothing of 66. The summary counts (the merge's).

## Where to look hardest

- `callV_of`'s `CapT`: the scales' header is `sp` itself (`m[sp + 0x28] = sp`), read through `dot`'s frame and the stores; `OwnSlice` of its buffer at 74's `sp` from `powers`' `VecT` via `own_next`.
- `PreT`'s `SliceN` is what 42 must prove from its claims vector's `VecT`; the copy loop reads `c + 80 j + 64`, `+ 72`, outside `WeightT`'s 64 bytes, hence the separate slice fact.
- The loop's measure: `LInv k` requires `k + 1 ≤ n`; the back edge refutes `k = 0` from `x10 + 16 ≠ x24` with `x10 = q + 16 (n - 1) + 8`, `x24 = q + 16 n + 8` (no wrap: `q + 16 n ≤ NEXT ≤ heapEnd`).
