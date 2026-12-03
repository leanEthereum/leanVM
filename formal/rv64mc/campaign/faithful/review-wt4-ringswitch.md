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
