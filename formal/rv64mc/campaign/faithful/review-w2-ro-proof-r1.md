# W2 ReadOod (`read_ood`) proof review, round 1

Worktree `formal/rv64mc` at `854b465a0b` (the ReadOod proofs in `6cd808ce34`, VSO's image edit in `854b465a0b`). I read every new file in `Rv64mcFaithful/ProofF/Whir/ReadOod/` (`Lemmas`, `Keep`, `P0`, `P1`, `P2Lemmas`, `P2Post`, `P2`, `ReadOod`, `Image`) and the edit to `Whir/StackedOpening/Image.lean`, against the frozen `Cuts.lean`, `Parts.lean` and `Shared/Contracts/Whir.lean`.

## Verdict

No blocking finding. One medium finding (RO-P1, `s2`'s heartbeats) should be fixed before merge. The rest are low: duplicated helpers inside `ReadOod/` (RO-P2, RO-P3) and docstrings (RO-P4).

## Checks that pass

- **Frozen files.** `git diff 5b808f7403 HEAD` is empty on `ReadOod/Cuts.lean`, `ReadOod/Parts.lean` and `Shared/Contracts/Whir.lean` (`ReadOodC`). The only changes under `Shared/` since the freeze are `5c6f7f2575`'s (`MaskData.lean`, `Layout.lean`), which do not touch `ReadOodC`.
- **Nothing assumed that should be proved.** `total` (`ReadOod.lean:52`) takes the three part goals and the callee contracts, which are exactly `Fx`'s fields. `total_image` (`Image.lean:30`) takes only `hae`, `hdata : KeccakFData env` and `hsl`. It discharges the goals with `r0_proof`, `r1_proof` and `r2_proof`. Every callee comes from a proved image: `Mem.Closure.alloc_image_c`, `Alloc.Deallocate.total_image`, `Transcript.Duplex.duplex_image`, `Transcript.GrindCheck.grindCheck_image`, `Alloc.Halt.capacity_overflow_image`, `Alloc.Halt.panic_fmt_image`, `Runtime.Panics.panicBoundsCheck_image` and `Alloc.Halt.halt_image`. The need is `n = 928 = 1024 - 0x60`. VSO's image drops `hOod` and uses `ReadOod.total_image hae hdata hsl (by decide)` (`StackedOpening/Image.lean:92`). Its docstring now names only `GluedEvalC` as open.
- **Loop measure.** `loop` (`ReadOod.lean:27`) uses strong induction on `d = X.vars - k`. R1At's `k < X.vars` (`h.2.2.1`) gives `X.vars - (k + 1) < d`.
- **Stops.**
  - `capacity_overflow` (P0:633): `ovf_yes`, then `cap_room` (`2^59 ≤ vars`, so `16 vars` exceeds the heap end by `heapEnd_le`), gives `¬ Room`.
  - The allocation's `halt` (P0:620): `alloc_room` (`galloc_none_not_room`) gives `¬ Room`.
  - `grind_check`'s stop (P0:258): `readOodFail`'s first disjunct.
  - `absorb`'s assertion (P2:83): `fail_of`, through `PRest`.
- **`nPending = 0` in R2.** `r2_run2` (P2:117) derives `hcnt : count = 0` from `hT.count` and `hnp`. The two branches at 100 (to 101-104, and to 149-153) close by `rw [hcnt] at hc; absurd` (P2:132, P2:150). `okMem_eq` and `ok_post` use the same count. `panicBoundsCheck` is never reached, so `Fx.hPB` is threaded through but unused. That is harmless, and `Fx` is frozen.
- **Compiles.** I compiled each of the 9 files once, synchronously, through `lean-slot.sh --timeout 1200` with `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DElab.async=false`. Every file gave rc 0 with no output. The slowest file was P0.
- **Text bans.** No file has `sorry`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`, `maxHeartbeats`, or an em or en dash. No line exceeds 120 characters, counted in characters with Python (`awk` counts bytes and flags 7 false positives with `₁`/`τ`). `bv_omega` appears at P0:285, 293, 295 and P2:218. The `#guard_msgs` pins on `r0_proof`, `r1_proof`, `r2_proof`, `total` and `total_image` all compile, at `[propext, Classical.choice, Quot.sound]`.
- **Tautology probe.** `goal-taut-probe.sh --selftest` reports "all 8 controls as expected", rc 0. On `ReadOod/Parts.lean` it reports goals 3, ok 3, tautologies 0, inconclusive 0, rc 0.
- **Dead declarations.** Every declaration in the nine files is used.

## Heartbeats

I measured with `#count_heartbeats in` on scratch copies of every theorem (`scratchpad/rorev2/hb_*.lean`). Declarations at 10k or more:

| file | declaration | heartbeats |
| --- | --- | --- |
| P0 | `s2` | 171,221 |
| P0 | `s1` | 79,717 |
| P2 | `r2_run2` | 66,195 |
| P2 | `r2_run1` | 56,890 |
| P2 | `r2_run3` | 45,133 |
| P2Lemmas | `nums_of` | 33,552 |
| P0 | `w0_tr` | 28,057 |
| P0 | `s3` | 22,927 |
| P1 | `r1_tail` | 22,016 |
| Lemmas | `epi` | 21,296 |
| P1 | `push_keep` | 17,074 |
| P1 | `r1_head` | 10,848 |

The profiler gives `rvSymTH` 5.4 s in `s2` and 2.0 s in `s1`.

## Findings

### RO-P1 (medium): `s2` runs at 171,221 heartbeats, 86% of the default, with no raise

`P0.lean:223`. Any change to the executor, the closers or `GrindCheckC`'s shape can push it over 200,000. Unlike `s3`, `r1_head` and `r2_run1` to `r2_run3`, `s2` runs `rv_symTH` with its whole context in scope: `hE`, `F`, `hS`, `hk`, `k64`, `hAt`, `hhi`, `hT0`, `hA0` and `N`.

Fix: stash what the run does not read with `StashR.mk` and clear it, as `s3` does at P0:587-589. Then take the facts back out in the four branches: the stop (`hS`), the `Ok` (`hE`, `F`, `k64`, `hAt`, `hhi`) and the `Err` (`hE`, `F`, `hS`, `hk`, `hAt`, `hhi`). Keep in scope the facts the closers use: `hpre`, `hSt`, `hWs`, `hrm`, `hsp16`, `ws0` and `ws8`. I tried this on a scratch copy and also cleared `N` and `hr`. That left an `inWindow (X.regs .x10) 8` side goal open, so derive the windows before the clear and keep them. If stashing is not enough, split the run at label 20 so that the `Err` store and `epi` run in a separate lemma. Re-measure with `#count_heartbeats`. The target is well under 150k.

### RO-P2 (low): duplicated helpers inside `ReadOod/`

Keep and P2Lemmas were written in parallel and restate each other:

- **Identical pairs.**
  - `StashR` (Keep:35-39) is the same as `R2Stash` (P2Lemmas:31-35).
  - `elist_keepT` (Keep:142) is the same as `elist_keep` (P2Lemmas:201), up to variable names.
- **Three `Fr`-kept lemmas.** `fr_keepS` (P0:392) assumes the weakest side condition: a write below `sp + 24` or at or above the entry's `sp`. It therefore subsumes `fr_keepT` (Keep:123), whose callers `tw_keep` and `push_keep` can pass `.inl (by omega)`. `fr_keep` over `Rg` (P2Lemmas:169) is `fr_keepS` plus `rg_wr` and `rg_num`.
- **The same fact twice.**
  - `off_own` (Keep:106) and `off_block` (P2Lemmas:135) both say that a block the function owns misses an `OffFree` region.
  - `tw_keep`'s third conjunct (Keep:313-326) re-proves `body_keep'` (P2Lemmas:213).
- **Facts restated from `Nums`.**
  - `sp8` (P0:362) is `at_toNat` (Keep:59) with `Ctx.at_` unfolded.
  - `tr_bs` (Keep:199) is `(N.bsa b hb).2.1`.
  - `sp_toNat` and `tr_place` restate `Nums.sp`, `Nums.room` and `Nums.aw`. `nums_of` uses only `F` and `hE` from `Hyp`.

Fix, cheap because P0 already imports both files:

1. Move `StashR` and one `elist_keep` (without the `T`) into `Lemmas.lean`, which both files import, and delete the copies.
2. Make `Keep.lean` import `P2Lemmas.lean`. P1 gets it through Keep.
3. Replace `off_own` by `off_block`, `fr_keepT` and `fr_keep` by one `fr_keep` with `fr_keepS`'s hypothesis, `sp8` by `at_toNat`, and `tr_bs` by `N.bsa`. Use `body_keep'` in `tw_keep`.
4. Optionally restate `nums_of` from `F` and `hE`, and let Keep's lemmas take `N`, so that `sp_toNat` and `tr_place` go.

Deferred to dedup pass 2 (do not move into Shared now):

- The stash predicate also exists in `RingWeight/Lemmas.lean:32`, `Closure1/P2k.lean:364`, `Closure1/P3.lean:86` and `StackedOpening/PA9`, `PA10`, `PA11`, `PA18`.
- `elist_keep` has copies in `RingWeight/Lemmas.lean:116`, `Closure1/P1.lean:154`, `Closure1/P2k.lean:73`, `GluedEval/Lemmas.lean:71`, `Multilinear/MultilinearEvalE/Tab.lean:90` and `Bus/Selectors/Step.lean:36`.
- `tr_take`, `tr_clear` and `tr_duplex` are twins of `StackedOpening/PA1.lean`'s, as Keep's section header says.

### RO-P3 (low): `g_err` re-derives `errMem_rg` and `errMem_words`

`P0.lean:195-214` builds the frame over the slot's two stores and reads the two words back by hand. `errMem_rg` and `errMem_words` (`P2Post.lean:211`, `216`) already do this, with the error word fixed at `2`.

Fix: give `errMem` the error word as a parameter (`errMem M s w`), and use it and its two lemmas in `g_err`. `err_post0`, `err_postF` and `r2_run3` pass `2#64`.

### RO-P4 (low): docstrings

- `Keep.lean:15-18`: the module's "Main results" omits `tr_win`, `tr_al` and `proofAddr_set`, and lists `TW`, a definition, among the results (line 18).
- `P2Post.lean:9-15`: "Main definitions" omits `errMem` and `SR`. "Main results" stops at `ok_post`, although the module text names `err_post0` and `err_postF`.
- `P0.lean:38`: `StkW` is "the frame's words, below the entry's `sp`". It is the whole stack from `stackLimit` to the entry's `sp`, not the frame (`[sp, sp + 0x60)`). Say "the stack below the entry's `sp`".
- `Keep.lean:273`: `TW` is "`duplex`'s write set ... (its stack and the sponge)", but its second disjunct is the whole 360-byte transcript, not the sponge. Say "its stack and the transcript". That is what `tw_keep` uses and what `arm_ground` writes (the tag).

No comment carries a measurement or history.

## Commands

- Compile: `LEAN_SLOT_MIN_FREE=40 LEAN_SLOTS=12 LEAN_SLOT_NOSCOPE=1 campaign/scripts/lean-slot.sh --timeout 1200 lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DElab.async=false Rv64mcFaithful/ProofF/Whir/ReadOod/<F>.lean`, for each of the 9 files: rc 0, no output.
- Heartbeats: the same command on `scratchpad/rorev2/hb_<F>.lean` (`#count_heartbeats in` before every theorem, with `import Mathlib.Util.CountHeartbeats`).
- Probe: `campaign/scripts/goal-taut-probe.sh --selftest`, then `campaign/scripts/goal-taut-probe.sh Rv64mcFaithful/ProofF/Whir/ReadOod/Parts.lean`.
- Nothing that imports `GluedEval` was built. `StackedOpening/Image.lean` was read, not built.
