# Review, round 1: `RingSwitchC` and `ring_switch`'s cut predicates (wave T5)

Worktree `leanVM-t7`, branch `formal/rv64mc-faithful-wt4`, commit `371b52ca76`. Read-only. Paths are relative to `formal/rv64mc/`.

**Verdict: one change required before the parts are handed out (M1, a cut too weak for part K). No false statement found. The contract `RingSwitchC` itself fits as frozen.**

## How it was checked

- The image's code, disassembled from `out/genF.elf` at `0x80014fe0` (2,481 instructions), read at every region boundary: 0 to 76, 173 to 420, 575 to 596, 1197 to 1236, 1316 to 1420, 2321 to 2480.
- My own backward liveness analysis over the disassembly (registers and `sp`-relative slots, calls clobbering the caller-saved registers), compared with each cut at labels 23, 77, 93, 190, 207, 287, 300, 412, 588, 1203, 1226, 1343, 1416, 2321, 2339, 2420. Every live register and slot is pinned by its cut; no cut misses one.
- Every loop edge walked by hand against the next cut's registers and slots: I (1203 to 588 or 1226), J (1321, 1325, 1329 to 1226, 1222, 412, 1343), K (1343 to 1416 or 2332), M (2321 to 1416, 1405, 2331), O (2420 to the exit), B (27 to 36, 2459 to 2478).
- `lake build --no-build Rv64mcFaithful.ProofF.RingSwitch2.Cuts`: up to date, 4467 jobs, rc 0.
- The Python (`contracts/t3rs.py`, `wt3_ringswitch.py`) read against the Lean conjunct by conjunct; the logs' last lines match the defence.

## Major

### M1. `Co`'s top bound is too weak: part K cannot prove its stop nor `Im`'s bound for a nonempty `s`

`Rv64mcFaithful/ProofF/RingSwitch2/Cuts.lean:127`, in `Co` (so in `CoefAt`, `MulAt`, `MulEnd`, `SqAt`, `CoefDone`): `Hp X M (pw :: kb :: cb :: X.live) (ringSwitchP X.s.length)`. That bound already includes the images' `allocP (16 n)`, which are not allocated yet. True at the label, but not strong enough.

Part K (`CoefDone` to `PsiAt 0 0`, `TgtAt 0` or the stop) frees `pw` and allocates the images at label 1368. From `hi ≤ τ + ringSwitchP n`, `alloc_site` gives `hi' ≤ τ + ringSwitchP n + alignSize (16 n)`, not `Im`'s `Hp … (ringSwitchP n)` (`Cuts.lean:221`). On failure `galloc_none_not_room` gives `¬ Room (τ + ringSwitchP n) (alignSize (16 n))`, which does not imply the contract's `¬ Room τ (ringSwitchP n)`. Nothing else in `CoefDone` recovers the bound: `kb`'s end is bounded by `ringSwitchD`, but `cb`'s end and the entry blocks' ends are not (`Fresh` only says `≤ alloc.top`, and `Fr` carries no entry `HeapPre`).

A state meeting `CoefDone` where K's conclusion fails: `n = 9` (144 bytes of images); `kb` low in the heap, `cb` ending exactly at `τ + ringSwitchP 9`, which is also `hi`; `alloc.top = τ + ringSwitchP 9 + minSize`, so `Room τ (ringSwitchP 9)` holds and the top hole has 16 bytes; `pw` between two blocks in use, so freeing it leaves a 128-byte hole; no other hole. Every conjunct of `CoefDone` can hold there (`Hp` asks only `hi ≤ τ + ringSwitchP 9`). The images' allocation fails, the code halts with `a0 = 2`, `Room` holds and `grindFail` does not. The state is unreachable, but it satisfies the cut, so part K's theorem is false as mapped.

**Fix.** In `Co`, `Hp X M (pw :: kb :: cb :: X.live) (ringSwitchP 0)` (`allocP 0 = 0`, the three buffers exactly). `Im` keeps `ringSwitchP X.s.length`. In `contracts/t3rs.py:356`, `rs_p(0)`. The stronger bound is true (three allocations from `hi ≤ τ`), so the capture should still pass; rerun the `rs-coef`, `rs-mul`, `rs-mulend`, `rs-sq`, `rs-coefdone` cuts. This changes frozen cut predicates, so a second round on `Co` only.

## Minor

### m1. No cut after `GrindAt` is visited outside the fixtures' one shape

Every visit of `SampAt` to `TgtDone` has `|s| = 64`, `|point| = 15`, a checked transcript and the slot on the stack; the unit driver hooks only label 23 (`wt3_ringswitch.py:247`). So these conjuncts have no state that reaches them, against WFcommon's K2 rule: `Im`'s empty disjunct (`X.s = [] ∧ ibs = []`), `Tgt`'s dangling `8` (`Cuts.lean:271`), `0xd0 = 0`, K's direct edge 1362 to 2332, and every `n`-dependent conjunct at `n ≠ 64`. The defence's "Not covered" lists the `Err`, panic and stop paths but not this one.

I checked the empty-`s` path by hand and found it true: 1352 sets `s0 = 8`, 1361 stores `0xd0 = 0`, 1362 branches to 2332 which stores `0xf0 = 8`; `s10` is still `cb` (`CoefDone`'s `x26`), so `x23 = cb + 0x78` at 2339; 2424 skips the images' free. **Fix:** run `t3rs.CUTS` in the unit driver's `ok` cases (a small shim for `cap.x`, `peek`, `live`, `hi`, `stack[-1]`), or add one empty-`s` and one short-`s` capture.

### m2. `cut_grind` accepts a return where the reference panics

`contracts/t3rs.py:388`: with `kind == 'panic'`, reaching label 23 with `x10 ≠ -1` passes, though `GrindAt`'s `none` arm asks `¬ grindFail`. The contract-level check catches it ("no stop where absorb panics"), so nothing is hidden today. **Fix:** fail when `d['kind'] == 'panic'`.

### m3. Call-constant facts have no frozen home

`Ctx` and `Fr` carry the entry `Pre` but not the facts every part needs that do not depend on the state: the stack room for `need`, `X.top`'s alignment and bound, `hD : L.d_ALLOCATOR.addr = 0xa0002008`, `Offs env.alloc`, `KeccakFData`. With 27 parts going to separate sub-agents, fix one hypothesis bundle (a `Ctx.Ok` or a named section variable list) before fan-out, so the composition does not have to reconcile 27 variants.

### m4. Docstring and filing

`Cuts.lean:15` cites `contracts/t5.py`; the file is `contracts/t3rs.py`. The slot is 64 bytes (`GenF.Layouts.ResultERingWeight.byteSize`), as the contract says; the review brief's "88-byte" is not in the tree.

## The seven questions

1. **The `none` case.** Correct and exact. Labels 27 to 36: the capacity is loaded, the error goes to `slot + 0` and the niche `-1` to `slot + 16` (`Err.tag`), then for a nonzero capacity `deallocate(HoleList, ptr, 8, 16 cap)` at 2460 and the epilogue; for capacity zero straight to 2464. Nothing is allocated before `grind_check`, so there is no `Err` after a partial allocation, and `live' ~ live.diff bp` is the whole truth (the unit driver compares the hole list exactly, 635 `Err` returns). `¬ grindFail 13 t` follows from `GrindCheckC`'s `none` arm; samples cannot fail, so the Model is `none` exactly when `grindCheck` is. `walk` can use it: the point was moved, `bp` is gone, `PostRel` holds. Nothing is said of the transcript, as T's other contracts.
2. **The `some` case.** Two-sided and correct. Labels 2433 to 2454 copy the header's three words to `slot + 16 .. 40`, `(64, kb, 64)` to `slot + 40 .. 64`, the target to `slot + 0, 8`. The tag word is the point's capacity, below `2^60` by `VecAtH`'s `ptr + 16 cap < 2^64`, so never the niche. `bc = [kb]`, size `alignSize 1024` recoverable from the pinned capacity. The point's capacity needs no pin: nobody grows it, and `RingWeightDropC` takes `RingWeightAtH`, whose `BufH` ties the block's size to the header's capacity.
3. **`P` and `D`.** Sound: 256, then 1024 (`kb` ends by `τ + 1280 = ringSwitchD`), then 128, the powers freed, then `16 n`; every stop is without `Room` for a prefix of `ringSwitchP n`. Charging the powers and the images together is an upper bound, not exact, which is what the contract needs. The only defect is M1, in the cut, not the contract. `room` mode: 128 stops, all without `Room`.
4. **`Pre`.** Sufficient. Every load has a window (`ReadOk` header, `DstOk` slot and transcript, `InputOk` `s`, heap blocks, the frame); typed reads are aligned (header, slot, transcript, nonempty `s`); `OffFree` (which excludes the allocator's static) covers the header, the slot, the transcript, the `Proof` and `s`; the slot is apart from the header, the point's blocks, the transcript, the `Proof` and its blocks; empty `s` and a capacity-zero point are unconstrained; `bp.Nodup`. The slot may overlap `s`, which is fine: `s` is last read at 1413, the slot first written at 2447 (or at 28 on `Err`, where `s` is never read), the post does not restate `s`, and the unit driver's overlap cases pass. The header or `s` inside `bp` is also harmless. `walk`'s call met it at all 13 captured calls.
5. **The cuts.** True at their labels on every path I walked, and strong enough for the next part by liveness, except M1. `GrindAt` covers both exits; part B has what it needs (`x10`, `x18`, `x20`, `Inp`, `Hp`). Leaving the H and L chunk predicates unfrozen is safe: 588 to 1202 and 1416 to 2320 contain no call and no store except to the frame, `MulAt`/`MulEnd` and `PsiAt`/`PsiEnd` pin everything else, and nothing outside the kernel consumes them. Condition: one owner per kernel, and each chunk predicate fuzzed at its label before use (WFcommon 5).
6. **Fuzz.** The Python covers every Lean conjunct I compared (`Static` on two words and `M.code` aside, as declared). Mutations touch a `Pre`, a stop and an error cut; the driver reaches `Err`, the panic and no-`Room`. The sampled images prefix in `PsiAt` is adequate: the only stores into the images' block are 2327 and 2328, and `TgtAt` compares all images at each of its eight visits. Gaps: m1, m2.
7. **`duplex` and the ground tag.** Yes. `DuplexC`'s post is `SpongeAt m' a r.duplex`; `SpongeRust.duplex` changes only `state` and `nPending` (`duplex_ground` is `rfl`), and `OptionEAt none` pins the tag word to `0` exactly, which is what both the `bne a4, 1` tests and label 295's `andi a3, 1` need. After any sample the Model's ground is `none`, so the hypothesis holds at every `sampLabel k`, `k ≥ 1`.

## To change

1. M1: `Co`'s `Hp` at `ringSwitchP 0` (Lean and Python), cuts rerun, second round on `Co`.
2. m1: cut checks in the unit driver (or two more captures) for an empty and a short `s`.
3. m2: `cut_grind` fails on `kind == 'panic'`.
4. m3: one frozen bundle of call-constant hypotheses before fan-out.
5. m4: `Cuts.lean:15`'s file name.

# Round 2: the fixes in `2289dd3ba6`

Worktree `leanVM-t7`, branch `formal/rv64mc-faithful-wt4`, commit `2289dd3ba6`. Read-only. Scope: `RingSwitch2/Cuts.lean`, `Defs.lean`, `contracts/t3rs.py`, `wt3_ringswitch.py`, the defence's "Round 1 review of the cuts: fixes".

**Verdict: accept. No critical, no major. Round 1's M1 and m1 to m4 are fixed. Rule 17 passes with the fixed tool. Four minor notes, none of which changes a frozen predicate; the parts can be handed out.**

## How it was checked

- `lake build --no-build Rv64mcFaithful.ProofF.RingSwitch2.Cuts`: up to date, 4479 jobs, rc 0.
- A scratch file (`lake env lean`, rc 0): `ringSwitchP 0 = alignSize 256 + alignSize 1024 + alignSize 128 = 1408` and `ringSwitchD = 1280` by `decide`; `ringSwitchP n = ringSwitchP 0 + alignSize (16 n)` for `n > 0`; `¬ Room ae (τ + ringSwitchP 0) (alignSize (16 n))` gives `¬ Room ae τ (ringSwitchP n)`; `LinkOk RingSwitch.link` by `⟨rfl, rfl, rfl⟩`; `Ctx.Ok.of_entry` depends on `propext` only.
- The fixed `liveness.py` (`git show a7f708e72e:…/liveness.py`) over the template at the 25 cut labels, in three modes (below).
- The template read at 0 to 95, 186 to 210, 284 to 420, 1326 to 1416, 2321 to 2480.
- The logs' last lines and failure counts against the defence.

## M1. `Co`'s top at `ringSwitchP 0`: fixed

- **Established from the previous cut.** `SampAt 15` has `Hp (cb :: live) (alignSize 256)`. Part F allocates 1024 then 128 (labels 312, 334); `alloc_site` adds `alignSize` of each, so the top is at most `τ + 256 + 1024 + 128 = τ + ringSwitchP 0`, with the list `pw :: kb :: cb :: live` in allocation order. `kb` is allocated from a top of at most `τ + alignSize 256`, so `kb.addr + kb.size ≤ τ + ringSwitchD`. Each failure is `¬ Room` at a prefix of `ringSwitchP n` (`not_room_mono`). Parts G to J allocate nothing (the `do_reserve` branch at 418 needs `64 - 8 p ≤ 7`, excluded by `p < 8`), so `Co` is kept along every edge of the coefficients' loops.
- **No pre-charge.** `allocP 0 = 0`: the bound is the three buffers exactly.
- **Usable by part K.** The free of `pw` (1354, constant size `0x80`, `Fresh X pw 128`) keeps the bound (`Canon.dealloc_hi`) and gives the list `kb :: cb :: live`. For an empty `s` that is `Im`'s `Hp` at `ringSwitchP 0`. Otherwise `alloc_site` at 1368 gives `τ + ringSwitchP 0 + alignSize (16 n) = τ + ringSwitchP n`, and a failure gives `¬ Room τ (ringSwitchP n)` (checked in the scratch file). Round 1's counterexample state no longer satisfies `CoefDone`.
- **Coverage of `rs-co-top`.** Acceptable. On the fixtures the buffers land in holes below the entry's top, so the conjunct is slack there whatever its constant (seed 963: 0 cut failures, as the defence says). The unit driver sets `τ` to the entry's top and has no hole below it, so the bound is tight: seed 972 fails in all 22 `Ok` cases (66 lines, three printed per case, all `cut rs-coef: Hp: the top above tau + 1376`). The two harnesses are complementary: the fixtures exercise reuse of holes, the driver the exact top.

## m1 to m4: fixed

- **m1.** `wt3_ringswitch.py` hooks every one of the 25 `t3rs.CUTS` wherever the `Pre` holds. Seeds 974 and 975: 0 failures, and all six shapes (empty, 1 to 9, 64; checked, unchecked) visit every cut, with `rs-psi`/`rs-psiend` at 0 for an empty `s` as they must be and `rs-tgt`, `rs-tgtdone` visited there (so `Im`'s empty disjunct, the dangling `8`, `0xd0 = 0` and the edge 1362 to 2332 are covered). `rs-cut-psi` (seed 973): 51 failures, three per nonempty `Ok` case (17).
- **m2.** `cut_grind` fails on `kind == 'panic'`.
- **m3.** `Ctx.Ok` (seven fields), `Ctx.Ok.offs`, `Ctx.Ok.of_entry` (its projections match `HoldsH.pre`'s conjunct order) and `LinkOk` (the template's only three data references; the addresses agree with `Link/Verifier/RingSwitch.lean` and with `AllocEnv.image.heap`). Leaving out `KeccakFData` and the stack limit's alignment is right: `DuplexC` and `GrindCheckC` do not mention them, only their image theorems take them, so they are hypotheses of `total_image`, not of a part. Nothing else call-constant is missing that I could find: the entry's heap bound is not needed after part A, because the post's drift is `PostRel` (new blocks end by `τ + D`), which `kb.addr + kb.size ≤ τ + ringSwitchD` in `Co` and `Im` gives directly; a new block's `Apart` facts follow from `OffFree env X.live` in `Fr`'s `Pre`.
- **m4.** Done.

## Rule 17, rerun with the fixed tool

Three runs of `a7f708e72e`'s `liveness.py` at the 25 labels:

1. Plain (every call reads `a0 .. a7`): **byte-identical** to the first run in T's `liveness_ringswitch.log`. The old tool's `sp` bug does not bite here: the only epilogue is at the end (2464 to 2478), followed only by `halt`.
2. `--cuts Cuts.lean --saved 0x228:0x290`: not in the cut are only argument registers, `0x210 .. 0x220`, and at 588 and 1203 the slots `0x68 .. 0x120`. The last is the tool's textual limit: `PiecesAt X M 0x120` pins `0x120 - 8 j` for `j < 24`, which is exactly `0x68 .. 0x120`.
3. Adding `--exact-args`, then `--sret allocateFirstFit:32`: no register missing at any label; no slot missing but the `PiecesAt` ones.

T did not use `--exact-args` (the mode with the second known bug) but a wrapper giving each call its callee's arity, which is the sounder choice: the fixed `--exact-args` still under-approximates (at 1354 `a1` is set before the block's head at 1343, so it is not counted). I therefore relied on run 1 and accounted for the argument registers by hand: the registers in run 1 but not run 3 are live only as call arguments; those among `a4 .. a7` are dead since no callee takes more than four; those among `a0 .. a3` are `a1 .. a3` at the sample labels (next call `duplex`, one argument) and `a3` at 2321 and 2339 (next call `frobenius_8`, three arguments set at 2341 to 2343; `a3` is set at 2353 before `poly_eval`).

Against the tool's limits:
- **Textual mention.** Checked per label that each mention is unconditional where the word is live: `x8` under `9 ≤ k` in `SampAt` matches liveness exactly (live from label 207, `k = 9`); `0xf0` sits in `Im`'s nonempty disjunct, and is covered at `PsiAt`/`PsiEnd` by `i < |s|` and at `TgtAt`/`TgtDone` for an empty `s` by `Tgt`'s `ibAddr = 8`.
- **Reads through pointers.** `grind_check`, `duplex` (the transcript: `Tr`); `memcpy` at 393 (`g` in `cb`: `Ch`); `poly_eval` at 2355 (the images through `0xf0`, length `0x48`: `Tgt`, `Fx`); `f[p]` through `x23` and `g` through `0xd8` (`Ch`); `s` through `0x20` (`Inp`); the header through `x20` at 27, 32 and through `0x0` at 2433 to 2436 (`Inp`, `Args`, `Fx`); the allocator's `used` word through `x9` or `0x10` (`AllocAt`). `frobenius_8` and `clmul` take values only.

**The dead-on-purpose list** in `Defs.lean` is correct against run 1, label by label (23: `a4 .. a7`; samples: `a1 .. a7`; 412, 1343, 2420: `a4 .. a7`; 2321: `a3 .. a6`, `a7` being `PsiEnd`'s `x17`; 2339: `a3 .. a7`). `0x210 .. 0x220`: every load (44, 48, 49; 313, 320, 321; 335, 374, 375; 1369, 1375, 1376) follows the call, and `0x210`, `0x220` are loaded only after the branch on `0x218 ≠ 0`, where `AffPost` gives all three. The `*` slots `0x1f8 .. 0x208` are pinned where reported (`Co`; `0x208` by `CoefAt`, `SqAt`, `CoefDone`), `0x228 .. 0x288` by `Fr`.

## The four lessons

- **Saved registers.** `Fr`'s thirteen words `0x288 .. 0x228` match the prologue's stores (labels 1 to 13) register for register.
- **`Err` exit's free.** Part B's free at 2460 takes its pointer and capacity from the header through `x20` (27, 32): `GrindAt` has `Args` (`x20`), `Inp` (`EVecAtH` at the current memory, owning `bp`), `Hp X.live 0` and `bp ⊆ live` from `Fr`. The header is loaded again at 32 after the slot's stores at 28, 29: `Pre`'s `Apart` header/slot. `x9` is set at 25 from the Link (`LinkOk`).
- **Constant-size frees.** `pw` (1350, `0x80`) and `cb` (2456, `0x100`) are freed with constants, and the cuts carry the blocks themselves (`Fresh X pw 128`, `Fresh X cb 256`, both in `Hp`'s list), so no capacity word is involved. `kb` survives with capacity `64` exactly (`0x1f8` in `Co`, `0x1b0` in `Im`, the post's word), matching `Fresh X kb 1024`. The images' free takes `0xd0 = 16 |s|` and `0xf0`, both in `Im`.
- **Budget prefixes.** The code allocates 256 (43), 1024 (312), 128 (334), then `16 n` (1368); `ringSwitchP` sums them in that order, and the cuts' bounds are its prefixes (`SampAt`: 256; `Co`: `ringSwitchP 0`; `Im`: `ringSwitchP n`). See note 4.

## Minor

1. **The committed `liveness.py` is the old copy.** `2289dd3ba6` adds `contract-fuzz/liveness.py` at 169 lines, without `--cuts` and with the two known bugs. Its output here is unaffected (run 1 is identical), but on merge take `a7f708e72e`'s file, and regenerate `liveness_ringswitch.log`'s header to name it.
2. **`halt` reads no argument.** `Defs.lean`'s dead list and the wrapper give it arity 1; `halt` sets `a0 = 2` itself. Harmless (`a0` was just loaded at each `goto 2479`).
3. **Stale defence text.** The section opens "Uncommitted in the tree for the lead"; it is committed. M1's evidence says 4469 jobs, m3's 4479.
4. **`ringSwitchP` over-charges by up to 128 bytes** (as round 1's point 3 said): `pw` is freed before the images are allocated, yet both are charged. With a ghost that only bounds the top from above this is forced, since `Canon.dealloc_hi` gives `≤` and `CoefDone` does not say where `pw` lies. The contract is frozen and true; the `room` fuzz cannot see an over-charge. Only a note for `walk`'s budget.
