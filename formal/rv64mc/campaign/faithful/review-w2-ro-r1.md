# W2 ReadOod (`read_ood`) review, round 1: the cuts, the part goals, the twin

Worktree `formal/rv64mc-faithful-ww2`, uncommitted files. I read:
- the defence `w2-readood-defence.md` (its two appendices are byte-identical to `Cuts.lean` and `Parts.lean` from `namespace` on: checked by script), the map `maps/read_ood.md`;
- `ReadOod/Cuts.lean`, `ReadOod/Parts.lean`;
- the frozen contract `ReadOodC`, `readOodFail`, `readOodP`, `ReadOodPost` (`Shared/Contracts/Whir.lean`); `Model.readOodRust` (`Model/Whir.lean:707`), `TM.nextScalar`, `TM.sample`, `TM.samples`, `TM.grindCheck` (`Model/Transcript.lean`), `SpongeRust.absorb`, `duplex`, `sample`, `absorbNonce`, `Inv` (`Model/Sponge.lean`);
- the callees' posts: `DuplexC`, `GrindCheckC`, `TranscPre`, `TranscSlotPre`, `nextScalarFail`, `grindFail` (`Shared/Contracts/Transcript.lean`), `DstOk`, `ReadOk`, `OffFree` (`Shared/Contracts/Mem.lean`), `AffPre`, `AffPost`, `AffSpecT` (`AllocateFirstFitDefs.lean`), `AffSpecT.site`, `AffNew`, `AffErr`, `AllocNew` (`Auto/Site.lean`), `AbortsH`, `HaltH`, `HeapW` (`CoreH/Contract.lean`), `HeapPre`, `HeapPost`, `PostRel`, `Room` (`Heap/Frame.lean`), `SpongeAt` (`Spec/Transcript/Repr.lean`), `BufH` (`Shared/Repr/Vec.lean`), `AllocEnv.image`;
- the listing `scratchpad/w2parts/readood.lst`, all 154 labels;
- the twin `contracts/readood_cuts.py`, `fuzz_ro.py`, `whir2.ReadOodC`, `liveness/read_ood.args`, every `run_w2ro_*.log`, the worker's `ro_runs.sh`, `ro_runs.out` and `ro_sanity.lean`.

My own checks:
- a hand pass over the listing for every cut: each register and slot read before written in the next part, against the cut. It agrees with `run_w2ro_live_1.log` (0 gaps; `s8` to `s11` are in `Fr` at both labels).
- `ro_sanity.lean` rerun: rc 0, no error.
- my scratch file `scratchpad/rorev/rev.lean` (imports `Parts`, rc 0, `lake env lean` under `lean-slot.sh`) proves three facts: capacity_overflow's stop `0x7ffffffffffffff8 < 16 vars → ¬ Room AllocEnv.image τ (readOodP vars)`; `(TM.grindCheck 15).run t = some ((), t₁) → t₁.sponge.nPending = 0`; and `r.nPending = 0 → r.sample.2.nPending = 0`.
- a larger fuzz with the current harness: `timeout 5400 python3 -I fuzz_ro.py 2000 211 --jobs 14 <six fixtures>` (log `scratchpad/rorev/fuzz_211.log`): `summary: 2000 cases, 0 failures, 0 lost`, cut visits R0 1916, R1 7918, R2 739, labels 20 518, 41 217, 123 129, 127 129, 135 108, 140 115, 148 173, and 59, 103, 149 never. Also `timeout 5400 python3 -I fuzz_ro.py 1000 212 --jobs 14 --bound <six fixtures>` (log `scratchpad/rorev/fuzz_bound_212.log`): `summary: 1000 cases, 0 failures, 0 lost`, bound checks `ro-r0>ro-r1 293, ro-r0>ro-r2 65, ro-r1>ro-r1 3511, ro-r1>ro-r2 293`. `Pre` was refused only for `slot hole` (84 and 42 cases).

## Tautology probe

```
$ timeout 2200 campaign/scripts/goal-taut-probe.sh --selftest
TAUT TautSelf.FlatGoal
TAUT TautSelf.LoopSameGoal
TAUT TautSelf.RunSameGoal
TAUT TautSelf.runSame
ok TautSelf.LoopNextGoal
ok TautSelf.RunNextGoal
ok TautSelf.SymmGoal
ok TautSelf.symm'
selftest: all 8 controls as expected
rc=0

$ timeout 2200 campaign/scripts/goal-taut-probe.sh Rv64mcFaithful/ProofF/Whir/ReadOod/Parts.lean
ok Rv64mc.ProofF.Whir.ReadOod.R0Goal
ok Rv64mc.ProofF.Whir.ReadOod.R1Goal
ok Rv64mc.ProofF.Whir.ReadOod.R2Goal
goals: 3, ok: 3, tautologies: 0, inconclusive: 0
rc=0
```

I ran both from `formal/rv64mc` without `LEAN_SLOT_DIR`. I also checked by hand. `R1Goal` binds `k` and `zs` outside and continues only at `k + 1` and `zs ++ [z]`, or at R2. No continuation is at its own goal's pc and cut. The pcs are twice the labels: 0, 144 (72), 170 (85).

## Verdict

**Another round, a narrow one.** I found no false or unprovable cut. Every conjunct about a callee's output follows from its frozen post. Every side condition is satisfiable as instantiated, no intermediate cut drops a register or slot that a later cut needs, and every stop's inequality is derivable from the cut's facts. The cuts could freeze as they are.

I still ask for one statement change before the freeze (RO1-1): add `t'.sponge.nPending = 0` to `R1At` and `R2At`. It is cheap and derivable (my scratch proves both steps). It turns 101 to 104 and 149 into contradictions at labels 100 and 105, which removes the only call segment of R2 that no fuzz case and no unit state can reach. Once the cut changes, the twin needs the matching conjunct and a mutation, and the main and bound runs need a rerun.

RO1-2 is closed by my runs above, which the worker may cite or reproduce. The low findings change no statement.

If the lead prefers to keep the statements, freeze them as they are, on two conditions: R2's part proves the 101 to 104 branch through `DuplexC` (see point 1 below), and the defence records that branch as unfuzzed.

## Findings

### RO1-1 (medium, cut design and twin coverage). R2 admits `n_pending = 4`, a branch that no state the twin can build ever reaches

`Cuts.lean:149` to `152` (`R2At`) constrains `t'.sponge` only through `Tr` (`SpongeAt`, so `nPending ≤ 4` by `SpongeAt.inv`). So a state with `nPending = 4` satisfies R2At, and R2's part must prove labels 101 to 104: a second `duplex` call segment, which needs the frame, `Buf`, `EListAtH` and `Hp` kept across `DuplexC`, plus `absorb`'s duplex arm against the Model. No real run reaches that branch, because a good grind and every sample leave the queue empty. The fuzz shows 0 visits of 103 and 149 in 3,000 more cases. WFcommon section 3 asks for a state that reaches every path, and there is none here: the twin cannot detect a missing conjunct that only this branch needs.

Failure scenario: a later edit drops a conjunct that only R2's duplex segment needs (say the sponge's `DstOk` at the callee's `sp`, which comes from `Entry` and is not restated). Every fuzz run stays green. The gap surfaces only when the R2 worker reaches label 103.

Fix: add `t'.sponge.nPending = 0` to `R1At` (at `Cuts.lean:144`, beside `Tr`) and to `R2At`. Both steps are derivable:
- R0's exit: from `GrindCheckC`'s `some` arm, `(grindCheck 15).run X.t = some ((), t₁)` gives `t₁.sponge.nPending = 0` (proved in `scratchpad/rorev/rev.lean`).
- R1's step: the ground arm keeps `nPending`, and the duplex arm sets it to `0` (`r.nPending = 0 → r.sample.2.nPending = 0`, proved there too).

R2's part then reads `n_pending = 0` at 98 from `SpongeAt.nPending`, takes 100's branch to 105, and 105's fall-through, with 101 to 104 and 149 closed by contradiction. The twin needs the conjunct (`cap.peek(a1 + 320) == 0` at R1 and R2) and a mutation (`nPending = 1`). Correct section 2.6, which gives the reason "only the Model's run implies it". That is no obstacle: `Rest` and `PRest` are Model facts too.

### RO1-2 (low, evidence). The fuzz is far below the wave's size

`w2-readood-defence.md:69` and `70`: 360 main cases and 180 bound cases. WFcommon section 5 asks for at least 2,000 cases for a leaf interface. This wave's other cut reviews accepted 2,000 to 5,000 main and 1,000 to 5,000 bound (`review-w2-ge-r1.md:83`, `review-w2-nv-r1.md:155`, `review-w2-c1-r1.md:92`). In run 105 the error paths had only 11 to 14 visits (123, 127, 135). My runs (2,000 main and 1,000 bound, 0 failures, 0 lost, in the setup above) raise those to 108 to 129, with 293 transitions from R0 to R1 and 65 from R0 to R2 under `--bound`. Fix: cite or reproduce them (as `run_w2ro_fuzz_<seed>.log`) and rerun them after RO1-1.

### RO1-3 (low, twin). `ROC`'s shortcut threshold and its claim "cannot return" are wrong between `2^20` and about `2^26.4`

`fuzz_ro.py:46` to `57`, and `w2-readood-defence.md:140`. The heap is `0x78000000 - 0x20000000` bytes, so a buffer of up to about 92 million `E`s can be allocated. For `2^20 < vars ≤ about 9.2e7`, the call passes the capacity check, may allocate, and can return `Ok`. With `snap` giving `('big', None, t)`, `whir2.ReadOodC.post` would then unpack `None` and raise. `one` reports that as a crash failure, so it can never pass silently. No generator produces such a count (`p_vars` stays at or below 40, `p_big` at or above `2^59`), so nothing is lost today. Failure scenario: someone widens `p_vars`, and the run reports crashes rather than checks. Fix: shortcut only for `vars >= 2^59` (exactly where `16 vars > 0x7ffffffffffffff8`, so capacity_overflow is certain), or where `align_size(16 vars) + 16 > TOP - BOT`. Correct the docstring and defence section 6 to match.

### RO1-4 (low, drift). Stale references

- `maps/read_ood.md:40` cites "section 10", but the map ends at section 9 (the finding is in 9).
- `fuzz_ro.py:2` and `3` say the fuzz perturbs `read_ood`'s first entry "from `verify_stacked_opening`". Defence 3.5 says the first call of every fixture is `walk`'s. Settle which caller it is and make the two agree.

## Points judged

1. **Unreachable labels.**
   - 59: dead. It is reached from 58 only with `x9 = 0`, but 58 is reached only past 42 with `x13 = 16 vars ≠ 0`, and `vars < 2^60` holds there by the capacity check, so `x9 ≠ 0`.
   - 63 from 62: dead as well (62 is reached only with `x13 = 0`, so `vars = 0`). The defence does not name it, and it needs no cut.
   - 103 and 149: unreachable on real runs, as claimed. A good grind ends with `absorbNonce`'s duplex (`nPending := 0`, then `ground := some`). A ground sample keeps `nPending`, and a duplex sample zeroes it.
   - Provable as stated? Yes. At 98 the word is `SpongeAt.nPending`. If it is 4, `DuplexC`'s pre holds (`SpongeAt` at `a1`; `DstOk` at the callee's `sp` from `Entry`'s `TranscPre` at `X.regs .x2`, monotone downward), its post gives `SpongeAt m' a1 r.duplex`, the reload at 104 reads 0, and `SpongeRust.absorb` takes the same duplex arm. If it is not 4, `SpongeAt.inv` gives `≤ 4`, so `< 4` and 105 falls through. 149 is excluded either way.
   - Should R2 state `nPending = 0`? I recommend it (RO1-1). If it does, R1 must state it too, because R1's ground arm passes `t'.sponge.nPending` through unchanged.
2. **Budget.**
   - `Hp X M bP (readOodP vars)` at R1 and R2 is right. The only allocation is at 49, before both cuts. `AffSpecT.site` from R0's `h.list.hi ≤ τ` gives `AllocNew.top : g'.list.hi ≤ τ + alignSize (16 vars)`, which is `readOodP vars` for `vars > 0`. `AllocNew.mem` and `fresh` give `lv ~ bP ++ live` and freshness, and `AllocNew.hi` gives `ptr + 16 vars < 2^64`. For `vars = 0`, `readOodP 0 = 0` and `bP = []` (proved).
   - Each stop:
     - the grind's stop: `GrindCheckC`'s `r' .x10 = 2 ∧ grindFail 15 X.t`, which is `readOodFail`'s first disjunct;
     - 41: `¬ Room τ (readOodP vars)` from `16 vars > 0x7ffffffffffffff8` (in Nat when `vars ≥ 2^60`, where `x13` wraps but `readOodP` does not), proved in my scratch;
     - 148: `AffErr`'s `galloc g s 8 = none` with `g.list.hi ≤ τ` gives `¬ Room` (the derivation `SiteGrow.lean` uses for the same allocator), and `HaltH` gives `a0 = 2` although `a0` holds 0 at the call;
     - 146: `PRest X (restFail 0) t'` with `restFail 0 ↔ nextScalarFail` (proved), where 88 not taken gives a scalar left and the tag word at 97 being nonzero gives `ground.isSome` (both from `TranscriptAtH`);
     - 153: excluded.
   - R1 has no stop (`DuplexC` never stops).
   - At the return, `PostRel`'s `b.stop ≤ τ + D` for the buffer's block follows from `Hp`'s top bound and the block in `lv`. After the free on the `Err` path, `live' ~ live`.
   - `AffPre`'s `16 vars + 8 ≤ 2^63` follows from the capacity check (`16 vars ≤ 2^63 - 8`).
3. **`vars > 2^20`.** Sound for every count the generators produce, but its threshold and claim are wrong in a range they never produce (RO1-3). It also makes the `big` stop check stricter (`¬ Room` only, never `readOodFail`), which is safe.
4. **Fuzz size.** 360 and 180 cases were too few (RO1-2). My 2,000 and 1,000 cases visit every reachable label without a cut at least 108 times. Labels 59, 63 (from 62), 103 and 149 stay at 0 visits, as they must. After RO1-1, 101 to 104 and 149 need no states. Without RO1-1 they need unit-constructed R2 states with `n_pending = 4`.
5. **The 4 lost cases.**
   - All four seeds (and 10600435 in the bound run) are `big+noroom`. The old `p_noroom` built a gap count from `need ≈ 16 vars ≥ 2^63`, and `fill_holes` exhausted memory.
   - The fix (`fuzz_ro.py:163`, the gaps' range bounded by the heap) changes behaviour only when `need` exceeds the heap, that is, only `big` cases. So the 356 cases that finished under the old code are unaffected.
   - Each rerun (`run_w2ro_fuzz_105_lost.log`, `..._bound_106_lost.log`) ran its seeds under the fixed code: `0 failures, 0 lost`, ending at capacity_overflow (label 41 visited 4 times and once), R0 checked, `Pre` held.
   - The summary's "360 cases" and "180 cases" are `N`, not the rerun's count, as the defence says. The timestamps (main 15:56:53, its rerun 16:03:49, bound 16:07:41 with its last progress about 600 s earlier, its rerun 16:07:58) fit runs 105 and 106 under the old `p_noroom` and both reruns under the fix.
   - My 3,000 cases under the fixed harness lost none.

## Not findings (checked)

- `Kp`: labels 10 to 12. `Buf`'s `x20 = vars` comes from 57 (or 60 with `vars = 0`), and the `x19` pointer from 54 (or `8` from 61). R1's `x21` comes from 64 (`k = 0`) and 70 (`+ 16`). `x22` comes from 65 and 67. `x10` comes from 63, 76 (after the store of 0 at 75) and 81.
- The `Ok` header (117 to 119: cap `s4`, ptr `s3`, len `x9`) matches `EVecAtH`'s cap, ptr and len with `|zs| = vars`. The slot, the transcript and the proof are apart from the fresh buffer (`OffFree X.live` from `Entry`, and the blocks of `lv` are pairwise disjoint).
- `GrindCheckC`, `DuplexC` and `AffSpecT` preconditions at the callee's `sp`: `DstOk` and `ReadOk` are monotone as `sp` decreases. `a1 = 15 < 2^32`.
- `Fr`'s saves sit above every callee's `sp`. `s8` to `s11` are written by no instruction and kept by `AbiRegs`.
- The twin covers each Lean conjunct as section 3.4 lists, `Rest` and `PRest` by construction. The 12 mutations are each caught (rc 1) except plain `ro-hp-delta`, which `--bound` catches (16 of 24), as the defence reports.
- The defence's figures for run 105 (199 returns, 145 stops, 12 refusals all `slot hole`) recompute from the log.
