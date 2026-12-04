# W2 NovelEval (`novel_eval`) review, round 1: the cuts, the part goals, the twin

Worktree `formal/rv64mc-faithful-ww2`, uncommitted files. I read:
- the defence `w2-novel_eval-defence.md` (its appendices are byte-identical to `Cuts.lean` and `Parts.lean`: checked with `diff`), the map `maps/novel_eval.md`;
- `NovelEval/Cuts.lean`, `NovelEval/Parts.lean`;
- the frozen contract `NovelEvalC`, `novelGrowP`, `novelP`, `NovelEvalPre`, `KListAtH`, `KSliceH` (`Whir/Callees.lean` 40 to 90); `Model.novelBasisLoop`, `novelBasisRust`, `novelEvalRust` (`Model/Whir.lean` 279 to 294), `Model.classMask`, `clmulLow`, `Model.clmul`;
- the callees' posts: `AffPre`, `AffPost` (`AllocateFirstFitDefs.lean`), `DeallocPre`, `DeallocPost`, `DeallocW`, `DeallocSpecTC`, `deallocPreC_of_allocAt`, `Copied`, `growStep`, `GrowArgs`, `HdrOk`, `GrowPost`, `GrowW`, `GrowStop`, `GrowSpecT`, `DoReserveSpecT`, `growStep_post`, `growStep_some` (`Alloc/Hyps.lean`), `growStop_heapStop` (`Auto/SiteGrow.lean`), `MemcpyGH`, `ReadOk`, `DstOk` (`Shared/Contracts/Mem.lean`), `ClmulC`, `hi128_clmul_shr63` (`Shared/Lemmas/FieldBlocks.lean`), `AbortsH`, `HaltH`;
- `HeapPre`, `HeapPost`, `PostRel`, `PostRel.hi_le`, `Room`, `ghost_alloc`, `ghost_dealloc` (`Heap/Frame.lean`), `BufH` (`Shared/Repr/Vec.lean`), `AllocAt.perm` (`BytecodeNew/Cut.lean`), `opWin`, `WinOk` (`Core/HoldsT.lean`);
- the listing `scratchpad/w2parts/nv/nv.lst` and `nvs.lst`, all 520 labels;
- the twin `contracts/novel_eval_cuts.py`, `fuzz_nv.py`, `capture_nv.py`, `common.bound_cut`, the liveness inputs, and every `run_nv_*.log` and the 20 `nvm_*.log`.

My own checks:
- a hand pass over the listing for every cut: each register and slot read before written in the next part, against the cut (agrees with `run_nv_liveness.log`, 0 gaps);
- N3's term table re-derived instruction by instruction from labels 176 to 252 (below);
- a stop-site census: `fuzz_nv.py 600 31 --bound` with `stop_inflight` patched to log the in-flight callee chain (`scratchpad/nvr1/haltsites.py`, log `scratchpad/nvr1/haltsites.log`): rc 0, 0 failures, 20924 segments; halts `NovelEval > PanicFmt > Halt` 135, `NovelEval > Halt` 41, `DoReserveAndHandleGlobal > FinishGrow > Halt` 28. So the reserve's stop (P5) is reached and its exact-stop check held.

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

$ timeout 2200 campaign/scripts/goal-taut-probe.sh Rv64mcFaithful/ProofF/Whir/NovelEval/Parts.lean
ok Rv64mc.ProofF.Whir.NovelEval.P1Goal
ok Rv64mc.ProofF.Whir.NovelEval.P2Goal
ok Rv64mc.ProofF.Whir.NovelEval.P3Goal
ok Rv64mc.ProofF.Whir.NovelEval.P4Goal
ok Rv64mc.ProofF.Whir.NovelEval.P5Goal
ok Rv64mc.ProofF.Whir.NovelEval.P6Goal
ok Rv64mc.ProofF.Whir.NovelEval.P7Goal
ok Rv64mc.ProofF.Whir.NovelEval.P8Goal
goals: 8, ok: 8, tautologies: 0, inconclusive: 0
rc=0
```

Both run from `formal/rv64mc` without `LEAN_SLOT_DIR`. By hand: every loop goal binds its index outside and continues at the next index only (`P4Goal` at `t + 1`, `P5Goal` at `k + 1`, `P7Goal` at `i' + 1`), and no continuation is at the goal's own pc and cut. `Cuts.lean` has no `sorry`, and its seven lemmas build (the probe rebuilt `Parts`).

## Verdict

**Freeze: `Cuts.lean` and `Parts.lean` as they are.** No finding blocks. I found no false or unprovable cut, no conjunct about a callee's output that its frozen post does not give, no side condition unsatisfiable as instantiated, no slot that a later cut needs and an intermediate cut drops, and no stop whose budget inequality cannot be derived from the cut's facts. The low findings are defence precision and evidence wording. None changes a statement.

## Findings

### NV1-1 (low, defence precision). AffPre's size bound at s1 is not in the side-condition sweep

`w2-novel_eval-defence.md:96` to `109` (section 4) lists the side conditions, but not `AffPre`'s `size + align ≤ 2^63` (`AllocateFirstFitDefs.lean:47`) at s1 (label 102, `a3 = 8 2^k`, `a2 = 8`). `KBuf`'s `ptr + 8 capK k < 2^64` gives only `8 2^k < 2^64`. So the P2 worker might try to prove `8 2^k + 8 ≤ 2^63` from `N1At`'s `KBuf` alone. That fails.

The bound is derivable another way. `Hp`'s `AllocAt` puts `bB`'s block inside the heap (`Canon`, block stop at most `ae.top`, and `top ≤ 0x78000000` for the image). With `2^k ≤ capK k` (`pow_le_capK`), that gives `8 2^k < 2^31`. The same route gives the windows for the basis loads (P3, P7) and `DstOk` and `ReadOk` for `memcpy` (P5). `KBuf` states no window either.

Fix: add one line to section 4. No statement changes.

### NV1-2 (low, defence precision). The `len == 0` refutation also needs `2^k < 2^64`

The defence (section 1.7, `w2-novel_eval-defence.md:20`) and the map (section 8) refute label 92 (`x19 == 0`) "by `2^k >= 1`". But `x19 = BitVec.ofNat 64 (2^k)`, and that is `0` for `k ≥ 64`. The refutation also needs `2^k < 2^64`. That comes from `BasAt`'s `KBuf`: `2^k ≤ capK k` and `ptr + 8 capK k < 2^64`, or from NV1-1's heap bound. The same bound reads the unsigned tests at 91 (`x19 ≥u x20`), 393 (`cap - len <u len`) and 431 as `Nat` comparisons. P8's `cap == 0` (483) likewise needs `capK k < 2^64` beside `capK k ≥ 1`. Section 4's sixth bullet states these bounds, so the facts are all stated. Only section 1.7's wording is short.

Failure scenario: none in the statements. A P2 worker following section 1.7 literally gets stuck on `BitVec.ofNat 64 (2^k) ≠ 0` without the bound.

### NV1-3 (info). The `hi >> 63` lemma already exists

The defence (`w2-novel_eval-defence.md:91`) and the map (section 8) present `hi >> 63 = 0` for `clmul`'s high word as a parts lemma "like GE's". It is already proved and shared: `hi128_clmul_shr63` in `Rv64mcFaithful/ProofF/Shared/Lemmas/FieldBlocks.lean:36` (axioms: `propext`, `Classical.choice`, `Quot.sound`), with `reduce_eq_reduce64`, as `PA9.lean:1860` uses it. It is true. `ClmulC`'s post is `Clmul.Post`, `Model.clmul`'s exact limbs, and a 64 by 64 carry-less product has degree at most 126, so bit 127 is zero. Together with `reduce_eq_reduce64`, it covers P7's reduction (labels 451 to 457 and 462 to 477: `t = hi ^ hi>>61 ^ hi>>60`, then `lo ^ t ^ t<<1 ^ t<<3 ^ t<<4`).

P4's in-loop reduction (labels 366 to 381) needs no such lemma. There the high word is `rev(...) >>> 1`, so the code's shifts by 62 and 61 are `hi >> 61` and `hi >> 60`, and `hi >> 63` is identically zero by the shift. So the two lemmas the worker expects (this one and NV1-2's refutation) are true and, with NV1-2's bound, enough.

### NV1-4 (info, evidence wording). The stop breakdown in section 2

Section 2 (`w2-novel_eval-defence.md:32`) counts "536 at the `assert!`: `short` 358, `w0` with `count > 1` 178". That is the kinds' halt totals. It is not the number of halts at the assert. A quarter of the heaps lack `Room`, so some `short` and `w0` halts are allocation failures. In my census, `short` and `w0` halted 156 times, and 135 of those halts were through `panic_fmt`. The checks behind the numbers held. Only the attribution is loose.

### NV1-5 (info, map drift). The label of `0x120`'s reuse

The map's frame table (section 2) says `0x120` is "reused for the basis' capacity from 432". The store is at 433 (432 is the load from `0x128`). The defence (section 1.8) says 433, which is correct.

## Points judged

**P5: the reserve while `bD` is live, the room fact at N4's bound, the words through `Copied` and `memcpy`.** Correct and derivable.
- The call (labels 423 to 428) passes `a0 = sp + 0x128`, `a1 = a2 = len = 2^k` (`x19`, from `0x48`), `a3 = 8`.
- `GrowArgs`: `8 ∣ 8`, `0 < 8`. `HdrOk`: `sp ≤ sp + 0x128`, `+ 16 ≤ 0xc0000000` by the window. The old block `⟨ptr, alignSize (8 capK k)⟩` is `bB`'s only block (`BufH`), and `bB` is in `lv` by `Hp`.
- `hdrCap = capK k`, read through `memNat` of `BitVec.ofNat 64 (capK k)`, needs `capK k < 2^64` (`KBuf`). Then `DoReserveSpecT`'s `nc = max (max (2 capK k) (2^k + 2^k)) 4 = stepCap (2^k) (capK k)` on the branch where 393's test holds (`capK k < 2 2^k`).
- The stop: `growStop_heapStop` (`Auto/SiteGrow.lean:34`) at `τ' = τ + spentP k + allocP (8 2^k)` (N4's `Hp`) gives `¬ Room τ' (alignSize (8 nc))`. With `allocP (8 nc) = alignSize (8 nc)` (`nc ≥ 4`), that is `¬ Room τ (spentP k + passP (2^k) (capK k)) = ¬ Room τ (spentP (k + 1))`. `novelP_split` at `k + 1` (its `Passed` from `LF` and `PS`'s `2^k < count`) gives `spentP (k + 1) ≤ novelP`, so `¬ Room τ novelP`. `GrowOvf` is covered inside `growStop_heapStop` (`not_room_of_ovf`, the image's top).
- The hand-over's bound: `growStep_post`'s `PostRel` at `alignSize (8 nc)` plus `bD`'s free (`ghost_dealloc`, `D = 0`) gives `hi ≤ τ + spentP (k + 1)`, which is N1's or N5's `Hp` at `k + 1`. On the branch without a reserve, `capK (k + 1) = capK k` (`stepCap`'s else), and `spentP (k + 1) = spentP k + allocP (8 2^k)`.
- Freshness of the new block: `growStep_post`'s third conjunct against `lv`, which contains `X.live`.
- The words. `Copied m m' oldPtr q (8 capK k)` moves the first `2^k` words (`2^k ≤ capK k`). `GrowW` writes only the header's two words (`0x128`, `0x130`; `0x138` kept), the static, the free heap and the old block, so `bD` (protected: in `lv`, not in `oldBlocks`) and the frame are kept. `memcpy` (`dst = q + 8 2^k`, `src = bD`, `n = 8 2^k`) writes `[dst, dst + n)`, inside the new block because `2^(k+1) ≤ capK (k + 1)`, and keeps every other byte outside its stack. Its `Pre` holds: `ReadOk` and `DstOk` from the heap bounds, and disjointness from `Canon` on distinct blocks in use. The result is `basW (k + 1) = basW k ++ dblW k` by `basK`'s definition.
- `deallocate(bD)`: `deallocPreC_of_allocAt` with `x10 = [0x20] = heap + 8` (`Sl0`), `x11 = bD`'s address, `x13 = [0x40] = 8 2^k` (`PS`), `x12 = 8`. `DeallocPost`'s `a1 = alignSize (8 2^k)` is what 414 subtracts from `used`, at `[0x28] = heap` (`Sl0`).
- The registers N1 needs at `k + 1`: `x9` (412), `x18` (406), `x8` (418), `x20` (416), `x21` (417 to 419), `x19 = 2^(k+1)` (403, callee-saved across `memcpy` and `deallocate`), `x25` (388), `x26` (394, reloaded after the reserve through 430 to 394), `x27` (from N4).

My census confirms that the reserve's stop is reached (28 of 600 cases) and that its exact stop held under `NovelEvalC`.

**N3's term table.** I re-derived it from the listing, so the agreement no longer rests on the twin alone. At 176 to 198 the operands are: `b = [x26]`; `x11..x14 = cls b 0..3` (masks `x9 = 0x1111…`, `x29 = 0x2222…`, `x27 = 0x4444…`, `x8 = 0x8888…`; `classMask i = 0x1111… <<< i`); `x15, x17, x7, x16 = cls v 0, 1, 2, 3` (`0x110`, `0x108`, `0x100`, `0x80`). From these:
- `0xd8` (213, 214) is `b0v0 ^ b1v3 ^ b2v2 ^ b3v1`, which is `zp b v 0 3`;
- `0xe0` (215, 216) is `b0v1 ^ b1v0 ^ b2v3 ^ b3v2`, which is `zp b v 1 3`;
- `x18 = b0v2` (230), `x19 = b1v1` (236), `x21 = b2v0` (243) and `x22 = b3v3` (250) are `tm b v 2 0..3`;
- `x20 = cls v 3` (251);
- `x6 = b.reverse` (199 to 252: a byte swap with `0xff0000`, `0xff000000`, `0xff00`, then 4, 2 and 1-bit swaps with `0x0f0f…`, `0x3333…`, `0x5555…`);
- `x1 = [0x90] = 0xff00`, `x9 = 0x1111…`, `x30 = [0x98]`, `x31 = [0x88]`;
- the slots `0xb0..0xc8 = cls b 3..0` (192 to 198).

The code associates the four-term XORs as `(t0 ^ t1) ^ (t2 ^ t3)`, where `zp` is a left fold. The values are equal by `xor_assoc` and `xor_comm`. Liveness: the 11 registers are exactly what 253 to 387 read before writing.

**Budget: `novelP` gives no credit for frees.** Acceptable. That is the frozen convention (`Callees.lean` header: "the sum of every allocation of the call"). It only weakens the contract's stop condition, which a caller discharges through `Room`. Every hand-over's `hi ≤ τ + spentP …` is derivable, because the cut charges what the proof spends (allocation by `PostRel`, free at `D = 0`). Every stop's `¬ Room τ novelP` follows from a smaller `¬ Room` by `novelP_split`, `novelP_done` and monotonicity. The stop sites and their chains:
- s0: `allocP 8 ≤ novelP`.
- s1: `spentP k + allocP (8 2^k) ≤ novelP` at `k + 1`.
- s4: as above.
- the `assert!`: `novelEvalRust_done`.
- `deallocate`: no stop, by `ghost_dealloc`.
- `clmul` and `memcpy`: none.

The bound-carrying twin (`run_nv_bound.log`, `run_nv_capture_bound.log`, and my 600-case run) agrees, and the mutations `nv-delta-pass` and `nv-grow-charge` are refuted.

**Pointer alignment.** Not needed in `KBuf`.
- `opWin` (`Core/HoldsT.lean:64`) asks only `inWindow`.
- No callee precondition here takes the basis' or the products' pointer aligned: `MemcpyGH` has no alignment, `DeallocPre`'s `x11 % 8 = 0` comes through `deallocPreC_of_allocAt` from `AllocAt`, and `GrowArgs` reads the header, not the buffer.
- Where alignment would help (`memcpy`'s rounded-down write set), it is derivable: `BufH` makes the pointer a block address in `lv`, and `Canon` aligns blocks.

**The two parts lemmas.** Both are true. With NV1-2's `2^k < 2^64`, they are enough for P2's label 92 and P7's reduction (NV1-3).

## Sweeps

**Callee-produced conjuncts (defence section 3).** Each row checked against the cited post:
- s0, s1: `AffPost`'s `some` arm. The pointer is at `sret = sp + 0x140`. The size word `alignSize` is at `+0x10`, which 31 and 106 add to `used`. The `none` arm writes `0` at `+8`, which 28 and 104 test.
- s2: `MemcpyGH`.
- s3, s7: `DeallocPost`; `a1` is the aligned size.
- s4: `GrowPost`, `GrowW`, `GrowStop`.
- s5, s6: `Clmul.Post`.
- s8, s9: `AbortsH` and `HaltH`.

No row claims more than its post gives.

**Side conditions (defence section 4).** All hold as instantiated. NV1-1 adds `AffPre`'s size bound, and NV1-1 and NV1-2 the two places where the heap bound, rather than `KBuf` alone, is the source. `Done` at N5 holds on all three entries (91, 42, 422). `SF`'s `count ≤ 2^k` holds after 431, and `N6`'s `i < count` from 436 and 481.

**Dropped slots.** None.
- N5 drops `Mks`, `k < |what|` and `PS`. P6 to P8 read only `0x8`, `0x20`, `0x28`, `0x128` (N5), `0x120`, `0xf8` (written at 433 and 434, stated in `SF`) and the saves.
- N4 keeps every slot P5 and N1 at `k + 1` read: `0x18`, `0x20`, `0x28`, `0x30`, `0x38`, `0x40`, `0x48`, `0x50`, `0x90`, `0x128` to `0x138`.
- N3 keeps everything P4 reads: the masks from `Mks` and `PS`, `0xb0` to `0xe0`, `0xd0`, `0xf8`, `0x58`.

**Stops and Model facts.** Each stop's disjunct comes from a named lemma: `novelP_split`, `novelP_done`, `novelEvalRust_done`, `growStop_heapStop`, and `galloc_some` by contraposition at s0 and s1. The return's Model value comes from `novelEvalRust_done` at `count ≤ 2^k`. `HeapPost`'s `live' = X.live` comes from `lv.Perm X.live` through `AllocAt.perm`.

**The twin.**
- It checks side conditions, not only values. `kbuf` checks `BufH` (block in use at `alignSize`), the end below `2^64` and `|ks| ≤ cap`. `hp` checks entry blocks kept with their sizes, own blocks fresh, distinct and exactly the new ones, the top, and `bound_cut`. It also checks `Passed`, `Done`, `k < |what|`, `2^k < count`, `t < 2^k` and `i < count`.
- The ghosts are pinned independently. `k` comes from the cursor, or is the unique `Done` index at N5 to N7. `t` comes from one cursor, and the other cursor and the `basK` terms are checked against it. `i` comes from `x25`, with `x23` and `dotK` checked against it.
- Not covered by the twin, and covered elsewhere: `FrameW` and `Static` (capture's continuous frame check), and `N0At`'s `NovelEvalPre` (capture's contract `Pre` check).
- `AffPre`'s size bound (NV1-1) is not twinned. It holds wherever `Hp` holds.

**Drift.** The appendices equal the files. The defence's claims match the code except NV1-2 (wording), NV1-3 (the lemma is not new), NV1-4 (the count's attribution) and the map's NV1-5.

## Evidence rechecked

- `run_nv_fuzz.log`: 2500 cases, 0 failures.
- `run_nv_bound.log`: 1500 cases, 53378 segments, 0 failures.
- `run_nv_capture.log` and `run_nv_capture_bound.log`: 976 calls, 937 of them `NovelEvalC`, 0 failures, 0 cut failures.
- `run_nv_mut.log`: 20 of 20 caught; the 20 `nvm_*.log` are present.
- `run_nv_liveness.log`: 0 gaps.
- `run_nv_frees.log`: none.
- My probe reruns: above.
- My census: `scratchpad/nvr1/haltsites.log`, rc 0.

Nothing of mine is left running.
