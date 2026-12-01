# Adversarial review, round 2: batch P1 (all tracks)

Reviewed: `leanVM-t11` at `20871cfcf`; the new diff `git diff 34be6473d..20871cfcf` (3da1926e9, a36135c70, 53d7aad4c, 20871cfcf) and `git diff 01b92355d..69dc5b280` (AB R1-1); the brief `taskP1.md`; round 1 (`runP1/review-AB-r1.md`, `runP1/review-C-r1.md`); the defence `campaign/faithful/p1-defence.md` (all of it, its "Amendments, round 1" in particular); `pilot-costs.md`'s new section "Batch P1"; `review-p0.md` R1-3. Nothing in the worktree was edited and its git state was not touched. Scratch: `runP1/r2_elf.py` (ELF word dump), `runP1/r2_nobuild.log`.

## Verdict

**Clean: no important finding.** Every disposition marked fixed is fixed in the code. `memcpyH_of_G` is sound and its premise is the right one; `envT` now holds TAG and `keccak_f`'s three tables, word for word as in `out/genF.elf`; `newContractTH_of_exact` proves what it says, with a drift (`env.alloc.top`) that makes the post's bound vacuous, and both the docstring and the defence say so. The deferrals are reasonable. The rebuttal of the Python line-length nit gives the wrong reason, though another reason supports the same outcome. Seven nits. The most useful is R2-1: the re-projection's low end (350 agent-hours) uses a loop count that is not calibrated against `Bytecode::new`. Applied to `Bytecode::new` itself, the class method under-predicts it by about 21%. The second most useful is R2-2: the defence says no round 2 was needed, but a36135c70 changed statements.

## 1. Dispositions checked

| round-1 finding | disposition | check | result |
| --- | --- | --- | --- |
| AB R1-1 (prove `HaltH`, `AbortsH` at `capacity_overflow`) | fixed, 69dc5b280 | read `Alloc/Halt.lean`, `Alloc/ImageM.lean` | `halt` is a step-by-step `Total` proof over the 3-instruction template; `panic_fmt`, `capacity_overflow` by `rv_autoTH … using [hH]`/`[hP]` at every `need`; `alloc_image_m env hM` instantiates `alloc_image` with them (`capacity_overflow_image env 0`, so the grows' `needC` bound is discharged by `omega`). Its only machine hypothesis is `MemcpyH`. Pins `[propext, Classical.choice, Quot.sound]`. **Fixed.** |
| AB R1-2 (call lemmas unused) | deferred | defence "Not done" | Reasonable: an exact proof needs `galloc`'s value, which `rustAlloc_call` hides. But this is P0's major R1-2 still not met at a call site, so it belongs in the merge commit's open list (R2-7). |
| AB R1-3 (`ContractH.call` pin) | fixed, 3da1926e9 | `CoreH/Contract.lean:267` | **Fixed.** |
| AB R1-4 (raises without reasons) | fixed / kept | `Empty.lean:25`, `DeallocateCex.lean:128` | Both now carry a reason. `emptyT`'s 173k is P0's figure, not re-measured after track A's re-pointing (`pilot-costs.md` item 5 says so; the amendment's "173k measured" leaves that out, see R2-5). `FinishGrow.total`'s 4.5M kept at 1.5 times the top of its bracket: acceptable. |
| AB R1-5 (`Fx`'s `hae`) | fixed in the defence | P1-B2 line 101 | **Fixed** ("`Fx` holds `DeallocSpecTC` and `hae`"). Line 107's claim still describes it as "a hypothesis replaced by the proved contract's statement" (cosmetic). |
| AB R1-6, R1-7 | deferred to golf | | Reasonable, but P1-B2's "Not done" still says `toNat_neg` "exists twice" (R2-3). |
| AB R1-8, C R1-7 (Python over 120) | rebutted | `taskP1.md` Rules | The stated ground is wrong. The outcome is defensible on another ground (R2-4). |
| AB R1-9 | noted | P1-A "Why" | Fine. |
| C R1-1 (defence missed 34be6473d) | fixed | P1-C3, header | P1-C3 covers `newContract_image`, its hypotheses, `needNew`, `envT`, build and axioms; the header's commit list matches `git log 8fcba8f75..20871cfcf` exactly. **Fixed.** |
| C R1-2 (`envT` without `keccak_f`'s tables) | fixed, a36135c70 | `Total.lean` `dataT`, `envT`; `runP1/r2_elf.py out/genF.elf` | `dataT` = TAG's two words plus `tblW` of `d_c192_f8e6964a_words` (24 words at `0xa00013d8`), `d_c200_f4afdee4_words` (25 at `0xa0000818`), `d_c100_179d68cc_words` (13 at `0xa00008e0`, the last padded with the image's zero bytes). I dumped all four ranges from the ELF's load segment: every word matches, the padding included. The link addresses (`Link/Verifier/Hash.lean:72-74`) are the ones claimed. `KeccakF`'s `Link` has exactly these three `DataRef`s. `KeccakHash`, `memcpy` (both templates) and `memset` have none, so "read no static data" holds. `envT_static` (`decide` over `memT`) shows `Static` is satisfiable, so the three tables do not clash. **Fixed.** |
| C R1-3 (room-surplus sentence) | fixed | `Cut.lean` docstring | It now says the fuzzer did not separate the two rooms. **Fixed**, honestly. |
| C R1-4 (fuzz totals) | fixed | P1-C0 | 12,624 + 930 + 997 + 3,690 = 18,241. The mutation log is still uncommitted, and the defence says so. **Fixed.** |
| C R1-5 (`MemcpyH` beside `MemcpyGH`) | fixed, `memcpyH_of_G` | read `MemcpyH` (`Defs.lean:57`), `MemcpyGH`, `ReadOk`, `DstOk` (`Cut.lean:358-380`), the proof | Sound (see below). `newContract_image` now takes only `MemcpyGH`. **Fixed.** |
| C R1-6 (`needM`) | fixed | `Total.lean` | `needF` is `grow_one (8, 32)`'s need, `needC` is `memcpy`'s in the heap (in `_total`), `needG` is `memcpy`'s (in `_image`). **Fixed.** |
| C R1-8 (`ContractTH` form) | fixed | `Cut.lean` `newContractTH_of_exact`, `Total.lean` `newContractTH_image` | Correct (see below). **Fixed.** |
| C R1-9 (measurements uncommitted) | fixed, 53d7aad4c | | Committed. Reviewed in section 3. |

**`memcpyH_of_G`.** `TContract.mono h pre post stop`, from `MemcpyGH` to `MemcpyH` at the same `need`:

- *Pre*: from `MemcpyH`'s two `InHeap`s (each 8-aligned, inside `[bottom, top]`) and apartness. `DstOk`'s heap arm needs `(dst + n + 7)/8*8 ≤ top`, which follows from `dst + n ≤ top` only when `top % 8 = 0`. That is why the premise `htop` is needed, and it is the minimal one. `newContractT_image` discharges it by `decide` from `hae`. `ReadOk` (window and below the stack) comes from `WindowsH`'s heap facts.
- *Post*: `MemcpyGH`'s first conjunct is exactly `MemcpyH`'s post.
- *Write set*: `[dst/8*8, dst + n)` equals `[dst, dst + n)` when `dst % 8 = 0`. The proof takes the stack arm unchanged and turns the heap arm into `blkW` using `hd8`.

The conclusion is a theorem with the clean axiom set, so it is sound. The premise is true at the image, and every allocator use goes through it at stack `needG`, which `needNew`'s `144 + needG` reflects. `needNew 0 16 1152 = 0x130 + 1152 = 1456`, matching `GenF/Needs.lean:188` (memset 0, memcpy 16, keccak_hash 1152).

**`newContractTH_of_exact`.** From `NewContractT`'s stop (`a0 = 2 ∧ ∀ h, AllocAt … → newFullT … = none`) and `HeapPre`'s ghost, under `Room τ (newP ws)`, `newFullT_some` gives `some`, a contradiction. So the stop is `HeapStop` at `newP`. The post is `NewContractT`'s unchanged, at drift `env.alloc.top`. Since `PostRel` bounds new blocks by `τ + D`, that bound is vacuous. The docstring ("new blocks bounded by the heap's end") and P1-C3 "Why" both say this and give the reason. `newP` is `0` on an invalid encoding, so there the stop needs `¬ Room τ 0`, which is the expected reading.

## 2. Defence claims checked

| claim | check | result |
| --- | --- | --- |
| `newContract_image`'s statement as quoted | `Total.lean` | identical (hypotheses `hae`, `htag0`, `htag1`, `hcpyG`, `hset`, `hkec`) |
| `alloc_image_m env (hM : MemcpyH …)` gives the listed contracts | `ImageM.lean` | as claimed |
| Build at `a36135c70` / head: 10,834 jobs | `lake build Rv64mc Rv64mcFaithful --no-build` at `20871cfcf` | `All targets up-to-date (10834 jobs)`, rc 0. Also `--no-build` of `Total`, `ImageM`, `Halt`, `Cut`, `Empty`, `DeallocateCex`, `CoreH.Contract`: up to date. Nothing Lean changed after a36135c70 (`git show --stat` of 53d7aad4c, 20871cfcf: Markdown only). |
| Axiom pins for the seven named declarations | `#guard_msgs` in `Total.lean`, `Block.lean:59`, `Cut.lean` | present, `[propext, Classical.choice, Quot.sound]`, checked by the build |
| Locked directories untouched | `git diff --stat 8fcba8f75..20871cfcf -- Rv64mc/{Core,Tactic,Proof,GenF,Model} lakefile.toml` | empty |
| Hygiene | added lines of the new diff; Lean files by characters | no `sorry`/`admit`/`axiom`/`native_decide`/`bv_decide`/`implemented_by`; no Lean line over 120 characters; no em or en dash in the diff, the defence, the map or `pilot-costs.md` |
| Fuzz logs cited in P1-C3 | `contract-fuzz/run_{memset_8801,memcpy_gen_601,memcpy_gen_611,keccak_501,keccak_511}.log` | memset 2,993 ok (3,000 drawn: 7 skipped by `t_mem`'s `src < BOT` guard, which does not concern memset); memcpy_gen 20,000 + 20,000; keccak 3,000 + 2,000. All ok, as claimed |
| Commit list | `git log --reverse 8fcba8f75..20871cfcf` | exact |
| `p1-bytecode-map.md` | `diff` against `runP1/C-map.md` | identical to the reviewed map. It cites `scratchpad/runP1/new.ann`, `ann.py`, `scratchpad/review/p0/genF.dis`, which are not committed (R2-6) |

## 3. `pilot-costs.md`, section "Batch P1"

**Arithmetic.** Checked:

- Lines: 2,040 (C-M) + 2,095 + 4,953 + 3,192 + 199 = 12,479, plus 2,090 gives 14,570. Divided by 951, that is 15.32 lines an instruction. The module `wc -l`s match (`Total.lean` was 144 at 34be6473d).
- Interface, model and composition: 668 + 359 + 1,013 + 338 + 59 + 144 = 2,581, or 2.71 an instruction.
- Agent time: 35 + 41 + 137 + 147 + 114 + 11 = 485. With 60 to 180 for the forks and 60 for the pilot, 605 to 725 minutes: 10.1 to 12.1 h, or 38.2 to 45.7 s an instruction.
- Densities: 22/951 = 2.31%, 598/44,997 = 1.33%, 25/951 = 2.63%, 587/44,997 = 1.30%.
- Uniform: 44,997 × 15.3 = 688k, and 688k / 23 / 60 = 499 h (= 44,997 × 40 s).
- Class: 157,490 + 89,700 + 54,000 + 121,492 = 422,682, or 306 h.
- Previous rate: 1,102k lines, 797 h.
- Fix rounds: class plus 10 to 25% is 336 to 382 h; uniform plus 10 to 25% is 549 to 624 h, rounded up to 650.

Off: "the cut invariants (668) and the composition (about 540) cost about 13% of the function". 1,208 / 14,570 is 8.3%, or 9.7% of the 12,480 new lines; no denominator I tried gives 13%. "About 23 lines an agent-minute" is the top of the measured range: 14,570 / (605 to 725) is 24.1 to 20.1, and 12,480 / (545 to 665) is 22.9 to 18.8.

**Against the measurements reported elsewhere.** `runP1/times.txt`:

- A 36, B1 40, B2 148, C0 34, C-M 41.5, P-B 146.5, P-C 114.7, C-Z 10, review AB 469 s, review C 607 s, fix C 568 s. All agree with the section and the defence to the minute.
- One exception: P-A ran from 1796154720 to 1796162638, which is 132 minutes. `times.txt` itself says "(131 min)", and the table says 137 (R2-5).

**Does the re-projection answer review-p0 R1-3 honestly?** Mostly. It replaces a projection with one measured function of 951 instructions that has functional posts, exact stops and a whole-function theorem. That is exactly what R1-3 asked for. It reports a rate (15.3 lines an instruction) and agent-hours (500 uniform) in line with R1-3's 300 to 700. It also lists what it leaves out: the allowance re-derivation, `ring_switch`'s field kernels, and the lead's orchestration (implicitly: only sub-agent runs are timed). Overstated or unsupported:

- The class estimate's loop count (180, from `verify_stacked_opening`'s 9 loops in 29 back-edges) is not calibrated on the function measured here (R2-1). That lowers the low end of the range.
- "earlier waves' fix rounds suggest 10 to 25% … (estimate from `REVIEW.md`'s record)": `REVIEW.md` records no time figures, only that a defect was found in most waves. The 10 to 25% is a guess and should say so.
- "Review … 5% … in this batch" does not count this round 2. With round 1 for track C not clean, `REVIEW.md` section 3 requires a round 2.
- The section's opening ("closed … end to end … every allocator contract proved") does not say that `memcpy`, `memset` and `keccak_hash` remain hypotheses. The defence says it. The cost of proving them (and `keccak_f`) is not in `Bytecode::new`'s figures. That is right for a per-function rate, but the reader should be told (R2-6).

## 4. Findings

### R2-1 (nit). The re-projection's low end rests on a loop count that under-predicts the function measured

- **Where:** `pilot-costs.md`, "Re-projection of the waves", the "by class" row and "Projection: 350 to 650".
- **Issue:** the class method takes "about 180 natural loops" for the image, from `verify_stacked_opening`'s ratio (9 loops in 29 back-edges, 0.31), and 300 lines a loop. `Bytecode::new` has 25 back-edges (`pilot-costs.md`) and, by the map's region table, about 15 natural loops: the validation loop and its inner skip, the outer loop, the collect, the passes with count, prefix and place, the grouping loop, and P-C's six. That is a ratio near 0.6. Applied to `Bytecode::new` with the same 0.31 ratio, the class method gives 951 × 3.5 + 22 × 150 + 7.8 × 300 + 951 × 2.7 ≈ 11,500 lines against the 14,570 measured, 21% under. With `Bytecode::new`'s own ratio it gives about 13,700 (6% under), and the image's loop term roughly doubles (about 350 loops, 105k lines). The class total then becomes about 470k lines, or 340 h at 23 lines a minute, and 375 to 425 h with fix rounds. At the measured middle throughput (about 21 lines a minute rather than 23) it is about 10% higher again. The allocator rate also takes the median (about 150) where the mean over the sites listed is about 190 (2,301 lines for 12 sites).
- **Evidence:** the arithmetic above; `p1-bytecode-map.md` lines 39 to 58 and 224 to 228 (loop heads and back-edges per region); `pilot-costs.md` line 45 (the 180 is "at `verify_stacked_opening`'s ratio").
- **Fix:** calibrate the class method on `Bytecode::new` (state the loop count used and check that the method reproduces 14,570 within a stated error), then restate the low end, probably at about 400. Or say plainly that the low end is uncalibrated and the uniform figure (500 plus fix rounds) is the better-supported one. The headline stays inside review-p0's 300 to 700 either way.

### R2-2 (nit). The defence says no round 2 was needed, but round 1 for track C was not clean and a36135c70 changed statements

- **Where:** `p1-defence.md`, last line: "No round 2 was run: round 1 of A and B was clean, and track C's one important finding was about the defence, not the Lean."
- **Issue:** `REVIEW.md` section 3 stops when a round is clean. Round 1 for track C had an important finding. a36135c70 also changed the deliverable's statement:
  - `newContract_image` lost `hcpy`;
  - `needNew` went from four arguments to three;
  - `envT`'s `Static`, `data` and `staticLo`/`staticHi` were redefined;
  - `envT_ok` gained a conjunct;
  - four new theorems were added.

  Those are exactly the changes a re-review exists for. The sentence is now also false: this is round 2.
- **Fix:** replace the sentence with "Amendments, round 2", citing this review.

### R2-3 (nit). P1-B2 still says `toNat_neg` exists twice

- **Where:** `p1-defence.md:111` ("`toNat_neg` exists twice") against `:177` ("three copies of `toNat_neg`") and AB R1-6's evidence (`RustAlloc.lean:51`, `GrowCommon.lean:263`, `Walk.lean:153` as `toNat_add_neg'`).
- **Issue:** the whole defence file is new in 20871cfcf, so this is not an earlier claim that had to be kept. It contradicts the file's own later count.
- **Fix:** "three times, under two names".

### R2-4 (nit). The line-length rebuttal cites a restriction the brief does not have

- **Where:** amendments, AB R1-8 and C R1-7: "the 120-character rule is for Lean (`taskP1.md`, Rules)".
- **Issue:** `taskP1.md` Rules says "lines at most 120 characters", with no restriction to Lean. A better ground supports the same outcome: the directory's committed pilot scripts never followed the rule. `fuzz.py` has lines up to 142 characters, `emu.py` 129 and `gen_cases.py` 141, and the new `emu_fast.py` and `bytecode_new.py` follow them.
- **Evidence:** a Python character count over `contract-fuzz/*.py`: 19 lines over 120, 13 of them in pilot files.
- **Fix:** restate the rebuttal on that ground, or wrap the four new files' lines.

### R2-5 (nit). Small mismatches between figures and their sources

- **Where:** `pilot-costs.md` P-A row ("137 min") and totals ("38 to 45 s"); the amendment to AB R1-4 ("`Empty.lean` (173k measured, 260k)").
- **Issue:**
  - `runP1/times.txt` has P-A at 131 to 132 minutes, not 137.
  - 725 minutes over 951 instructions is 45.7 s, so the upper end rounds to 46.
  - 173k is P0's measurement from before track A re-pointed the pilot. `pilot-costs.md` item 5 says "not re-measured", but the amendment omits that.
  - "13% of the function" for cut and composition computes to 8.3% (section 3).
- **Fix:** correct the four figures, or give the source of 137 if it is the harness's own duration.

### R2-6 (nit). `pilot-costs.md`'s "closed end to end" omits the three callee hypotheses; the committed map cites scratchpad files

- **Where:** `pilot-costs.md` "Batch P1", first paragraph; `p1-bytecode-map.md` lines 3 and 4 (`scratchpad/runP1/new.ann`, `ann.py`, `scratchpad/review/p0/genF.dis`).
- **Issue:** the cost note says the function is closed from its entry to `newContract_image` with every allocator contract proved, but not that `MemcpyGH`, `MemsetH` and `KeccakH` are still hypotheses. Their proofs, and `keccak_f`'s, are not in the figures. The map is a committed document that points at files outside the repository, which a reader cannot open.
- **Fix:** add one sentence on the three hypotheses to `pilot-costs.md`. Either commit the annotator script (`ann.py`, small) or drop those references from the map.

### R2-7 (nit). Open items to carry into the merge commit

- **Where:** amendments AB R1-2, R1-6, R1-7; P1 "Not done".
- **Issue:** none of these is wrong, but `REVIEW.md` section 3 asks for open findings to be listed in the merge commit (and in `notes/total-status.md` where they affect a contract). Three of them affect what the waves build on:
  - no machine proof yet goes through `ContractTH.call`/`ScopedTH.call`/`rustAlloc_call`/`grow_call`, which leaves P0's major R1-2 unmet at a call site for a third batch;
  - `HaltH`/`AbortsH` are two names for one contract;
  - the four declarations over 2M heartbeats should be cut before the waves copy their shape.
- **Fix:** list them in the merge message, with the golf targets.

## Reproduce

```
cd formal/rv64mc
timeout 900 lake build Rv64mc Rv64mcFaithful --no-build        # All targets up-to-date (10834 jobs), rc 0
python3 -I $S/r2_elf.py out/genF.elf                            # the four static ranges, as envT's dataT
git log --oneline --reverse 8fcba8f75..20871cfcf                # the defence's commit list
```
