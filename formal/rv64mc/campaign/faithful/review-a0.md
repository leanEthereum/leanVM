# Review of batch A0 (allocator site contracts, loop combinators), round 1

- **Worktree / branch:** `leanVM-t1`, `formal/rv64mc-faithful-a0`; commits `8e08030df1`, `b2e27aa0a7`, `2b7b75d970` on base `9024c456e7`. Nothing in the worktree was edited or built; every check ran on copies taken with `git show` under `scratchpad/review/a0/`, compiled with `lean` against the worktree's existing `.lake` oleans (read only).
- **Verdict: A0 can merge into the faithful branch.** No critical finding. One major finding (R1-1) is about usability, not soundness, and should be fixed in the close-out pass or immediately after the merge, before the waves are told to use the site contracts everywhere. The rest are nits.

## What was checked, and how

| check | result |
| --- | --- |
| `Auto/Site.lean`, `Auto/Loop.lean` compile at head | rc 0, no warning, all 33 `#guard_msgs` axiom pins pass (24 + 9, every theorem of both files pinned, all within `[propext, Classical.choice, Quot.sound]`) |
| the four re-proved modules compile at head | rc 0, no warning |
| statements and `def`s of `RunOrder`, `RunDrop`, `RunStarts`, `RunCount` against base | identical (script over `git show`: every theorem's text up to `:= by`, every `def` whole; 11, 2, 4, 9 declarations, none added, removed or changed); the diffs are imports, `open`s, module docstrings and proof bodies |
| `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`, `maxHeartbeats` in the six files | none |
| lines over 120 characters, em or en dashes in the diff | none |
| heartbeats, all four declarations, before and after | see R1-4: before reproduces within 1%, after is 10 to 19% above the defence's figures on the three site runs |
| each site contract against the raw contract | read against `Alloc/Hyps.lean`, `Alloc/AllocateFirstFitDefs.lean`, `Alloc/DeallocateDefs.lean`, `Heap/Step.lean` (below) |
| the `used` update's shape at every call of `deallocate` and `allocate_first_fit` in `GenF` | scanned by script (R1-1) |

Not verified: a full `lake build Rv64mcFaithful` (it would write into the worktree; the six changed modules were compiled one by one instead, and their statements are unchanged, so dependants are unaffected); the uncommitted `fill_ok` trial; the claim that the `example` fails without `allocFacts`; `GrowSpecT.site` on a real site.

## The site contracts (check 1)

**No added assumption.** Each `site` is a kernel-checked consequence of the raw contract. Its hypotheses are what the raw contract needs and no more: `hae` is the raw contracts' own premise (and gives `Offs` for the inlined ones); `hτ` is used only for `AllocNew.top` and `growStep_post`; `hb`, `hr` name the freed block and the remaining live set; `hA` (`A.toNat = heap`) is `usedOff = 0` on the image. `hd` (the model's `deallocate` named in advance) is not strictly needed (the proof re-derives the step from `dealloc_site` and only rewrites with `hd`), but it is always dischargeable from `deallocate_canon` and is there so that `l'` can appear in the post; harmless.

**Posts.** `RustAllocSpecT.site`: `AllocNew` keeps everything `RustAllocPost` gives and adds the model half: the equation, the exact live set (`⟨q, alignSize s⟩ :: lv`), freshness, the heap bounds, 8-alignment, the top's bound. `DeallocSpecTC.site`: the size and alignment returned, the exact live set (`lv.erase b = rest`), the allocator `⟨l', used - b.size⟩`. `AffSpecT.site`: both branches, with the pointer, the tag and the size word. `GrowSpecT.site`: `GrowNew` plus the header words and `Copied`, as `GrowPost` has them. Provenance (`fresh`) and the exact live set are present in all four.

**Stops.** `RustAllocStop g` and `GrowStop … g` are the raw stops unchanged (`a0 = 2` with the model's `none`, or the overflow). The inlined allocation has no stop and returns `AffErr`, whose first conjunct is `galloc g s al = none`. The free's stop is `False`, discharged by `deallocStop_false`. All correct.

**Write sets.** `StepW env lv sp` is definitionally the raw `HeapW env lv [] (fun … => False)` for `__rust_alloc`; for the inlined calls it is a sound weakening of `AffW` / `DeallocW` (`deallocW_stepW`), with the slot's three words kept apart for `allocate_first_fit` since they lie above the callee's `sp`. The free's write set is over `rest`, so it correctly allows writes into the freed block.

**`8 % a = 0`.** Equivalent to `a ∣ 8` for every `a` (at `a = 0` both are false: `8 % 0 = 8`). Nothing is lost at any site. See R1-5 for where it is less convenient.

**`GrowSpecT.site` and the eight `grow_one` templates.** The statement is generic in `al`, `sz`, `nc`, so it applies to `GrowOneSpecT env al sz` for every `(al, sz)` and to `DoReserveSpecT`; `hG.site hae hτ` elaborates through both definitions (probe `P2.lean`, rc 0). Pre, write set and stop are the raw ones with `AllocAt` sealed; the post is the raw post read through `growStep_post` at `own := oldBlocks …`, which is what `GGrow.lean` line 200 does by hand today. It is right; it is thinner than `AllocNew` (R1-2).

## The loop combinators (check 2)

Sound, and not open to a vacuous use. `loopUp` is `Total.loop` at the measure `n - 1 - j` with the invariant `k < n ∧ Inv (n - 1 - k)`; the back edge can only be taken with `j + 1 < n`, so the measure strictly decreases, and a body cannot return to the head any other way. The result still demands `j < n` and `Inv j` (and, for `loopUpF` / `loopUpA`, the frame, the static data, the code map and `AllocAtS`) at entry, so an invariant that is never established yields a theorem that cannot be applied, not a false one. `next_lt` holds without a bound on `n`; `last_eq` correctly asks `n < 2^64`. Limits are in R1-6.

## Findings

### R1-1 (major, usability): the free's and the inlined allocation's posts name one exact memory term, which 17% of inlined allocation sites do not produce

- **Where:** `DeallocSpecTC.site` (post `AllocAtS env (m'.setMem A (m'.getMem A - r' .x11)) …`), `AffNew.done` (`AllocNew … (m.setMem A (m.getMem A + m.getMem w))`).
- **Issue:** both are true at every site (they are statements about a hypothetical store), but they are only *useful* where the code's `used` store is the first store after the return. Where the compiler puts a stack store between the return and the `used` store, the executor's memory is `(m'.setMem s v).setMem A (…)`, which is not the post's term, and the executor's closer does not bridge the two.
- **Evidence, the binary:** a scan of every `Lcall` of the two callees in `Rv64mc/GenF/Tmpl` (`scratchpad/review/a0/used2.py`):
  - `deallocate`, 354 call instructions: 351 have no store before the `used` store; **1** has one (`Verifier/Bytecode/Bytecode/New.lean`, instruction 569: `sd` to `sp + 0x20` between the `used` load and the `used` store); 2 jump to shared code first (`VerifyBusBalance` 2468, `VerifyStackedOpening` 59), not followed further.
  - `allocate_first_fit`, 176 call instructions: 147 clean; **29** (17%) have 1 to 6 stack stores before the `used` store, for example `Main.lean` 187, `Keccak/Open.lean` 52, `Layout/BuildLayout.lean` 909, `RingSwitch/RingSwitch.lean` 312 and 334, both `FromElemGlobal` templates.
- **Evidence, the executor:** probe `scratchpad/review/a0/probe/P1.lean`. With `allocFacts` destructured, `rv_closeTH` proves `AllocAtS` through stores *on top of* the hypothesis's memory (the shipped `example`, and `(M.setMem A v).setMem (sp + 32) w`), but leaves `AllocAtS env ((M.setMem (sp + 32#64) v).setMem A (M.getMem A - x)) g lv` unsolved from `AllocAtS env (M.setMem A (M.getMem A - x)) g lv`.
- **Why it matters:** the defence tells every wave to pass the site contract at every inlined site and says the next call's precondition then closes "with no line of proof". That was measured on three clean sites. At the others a worker will hit an unsolved `AllocAtS` (or an `AllocNew` at the wrong memory) with no lemma in `Auto/Site.lean` for it.
- **Suggested fix:** ship the bridge and document it. An 8-line lemma suffices for the free and compiles against head (`probe/P3.lean`, rc 0):

  ```lean
  theorem AllocAtS.under (h : AllocAtS env (M.setMem A v) g lv)
      (h1 : s.toNat < env.alloc.heap ∨ env.alloc.heap + env.alloc.statSize ≤ s.toNat)
      (h2 : s.toNat < env.alloc.bottom ∨ env.alloc.top ≤ s.toNat) :
      AllocAtS env ((M.setMem s w).setMem A v) g lv
  ```

  and the same for `AllocNew` (or, better, state `AffNew.done` and the free's post for any memory that agrees with `m'.setMem A …` on the static and the heap, so that no bridge is needed). Add a line to "What each wave should now do differently". Re-prove one of the 29 sites as the test.

### R1-2 (nit): `GrowNew` gives less than `AllocNew`, and less than the existing grow callers use

`GrowNew` has `eq`, `mem`, `fresh`, `rel`, `noOvf`. It has no `lo` / `hi` / `al8` of the new buffer, no `top : g'.list.hi ≤ τ + …`, and no membership of the new block in `growLive`. `GGrow.lean` derives exactly these after each grow today (lines 214 and 240: `qn % 8 = 0` and the heap bounds from `Canon.block`). They are recoverable from `GrowNew.mem` and `rel` (`Canon.block`, `Canon.hi_le`), so nothing is lost, but the module's purpose is to do that reading once. Since the grow site is unmeasured, the first wave that uses it should add the fields, as the defence already asks it to report the saving. The same remark, smaller, for the free: its post does not bound `l'.hi`, so a caller that needs the original `τ` afterwards still takes it from `deallocate_canon`.

### R1-3 (nit): `AffErr` drops the allocator

`AffPost`'s `none` branch also gives the hole list unchanged in memory; `AffErr` keeps only `galloc = none` and the tag word. Every `Err` path in the image halts, so no caller needs it today. Say so in the docstring.

### R1-4 (nit): the "after" heartbeats do not reproduce exactly; the conclusion stands

`#count_heartbeats in` under `Elab.async false`, each declaration in a copy of its own committed file (`scratchpad/review/a0/hb/`, deterministic over two runs):

| declaration | before: defence, measured | after: defence, measured |
| --- | --- | --- |
| `ord_run` | 20.4k, 20.3k | 7.3k, **8.7k** |
| `drop_run` | 122.2k, 122.1k | 26.5k, **29.2k** |
| `starts_run` | 78.2k, 77.8k | 45.5k, **50.2k** |
| `cnt2_ok` | 41.6k, 41.5k | 42.5k, 43.4k |
| three site runs | 220.8k, 220.2k | 79.3k, **88.1k** |

The site saving is -60%, not -64%. The defence measured old and new in one scratch file, which may account for it. Also `starts_run` is 70 proof lines at head, not 69 (total 139, not 138). Correct `pilot-costs.md` and the defence in the close-out pass; the re-projection does not change.

### R1-5 (nit): `8 % a = 0` only helps with a literal alignment, and `GrowArgs` still says `al ∣ 8`

With a symbolic alignment `omega` cannot prove `8 % a = 0`, so a caller must hold the fact in exactly that form. All measured sites pass a literal. `GrowSpecT.site`'s precondition keeps `GrowArgs`, a `def` the executor unfolds to `al ∣ 8 ∧ …`, the form the defence says the executor handles badly; this is the raw contract's behaviour, no worse than today, but the grow site does not get the benefit the other three do.

### R1-6 (nit): what `loopUp` does not cover

It fits bottom-tested loops with a unit counter, where the head is reached only with `j < n`. A head-tested loop (reached with `j = n`) or a pointer-stepped loop needs a re-indexed invariant; `loopUpA` fixes one allocator for the whole loop. The module docstring says the second; add the first. The defence is candid that the combinators save almost nothing, which the measurement confirms (`cnt2_ok` +4% heartbeats here).

## Claims in the defence

| claim | status |
| --- | --- |
| D1 (1) each site contract follows from the raw one with no new hypothesis beyond those listed | verified (compiles, pins pass, hypotheses read) |
| D1 (2) no existing contract or proof statement changed | verified by script and by reading the diff |
| D1 (3), D2 (2) the re-proofs keep their statements | verified |
| D2 (1) the combinators are proved from `Total.loop` | verified |
| 33 axiom pins | verified |
| lines 241 to 138, heartbeats 220.8k to 79.3k | lines 241 to 139; heartbeats 220.2k to 88.1k (R1-4) |
| `cnt2_ok` 57 to 52 lines, heartbeats flat | verified (41.5k to 43.4k) |
| "the second call's precondition closed with no line of proof" | true in `drop_run`; not general (R1-1) |
| `lake build Rv64mcFaithful` rc 0, 92 s | not rerun |
| `fill_ok` trial; "fails without `allocFacts`" | unverified |

## Scratch material

`/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/a0/`: `probe/P1.lean`, `P2.lean`, `P3.lean`; `hb/` (heartbeat copies); `log/`; `used2.py`, `show.py`, `stmts.py`. No process is left running.
