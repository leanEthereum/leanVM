# W2 ReadOod (`read_ood`) review, round 2: the fixes for RO1-1 to RO1-5

Worktree `formal/rv64mc-faithful-ww2`, uncommitted files. I read the new `Cuts.lean`, the twin's diff (`readood_cuts.py`, `fuzz_ro.py`), the map, the defence's section 7 and its regenerated appendix, the worker's `scratchpad/w2parts/ro_npend.lean`, and the logs `run_w2ro_fuzz_301.log`, `run_w2ro_fuzz_bound_302.log` and every `run_w2ro_fuzz_*_303.log`. Against them I checked the frozen `DuplexC` and `GrindCheckC` (`Shared/Contracts/Transcript.lean`), `ReadOodC` (`Shared/Contracts/Whir.lean`) and `SpongeRust.duplex`, `sample`, `absorbNonce` (`Model/Sponge.lean`).

## Verdict

**Freeze `Cuts.lean` and `Parts.lean`.** RO1-1 to RO1-4 are fixed and RO1-5 is confirmed. The new conjunct is derivable (next section). I found no blocking finding. One low finding remains, a stale docstring (RO2-1).

## Derivation of `t'.sponge.nPending = 0` at R1 and R2

The conjunct is derivable from the posts on each path into the cuts, not merely true on real runs.

- **No Shared contract changed.** `git status` and `git diff` over `Rv64mcFaithful/ProofF/Shared` and `Rv64mc/Model` are empty. `DuplexC`, `GrindCheckC` and `ReadOodC` are as frozen.
- **R0 to R1 at `k = 0`, and R0 to R2 at `zs = []`.**
  - At label 16, `GrindCheckC` is used at `t = X.t` and `bs = X.bs`. Its pre `TranscPre` comes from `Entry`'s `TranscSlotPre`, and `a1 = 15` from label 13.
  - Its post is `match (Model.TM.grindCheck (regs .x11).toNat).run t with ...`, where `(regs .x11).toNat = 15`. Only the `some ((), t₁)` arm reaches label 32. The `none` arm's `Err` word differs from the niche (`GrindCheckC.err_ne_ok`), so 18 falls through to the return at 20.
  - In that arm, `grindCheck_nPending` (`Cuts.lean`, at `15`, which is `readOodBits` as an `abbrev`) gives `t₁.sponge.nPending = 0` from the Model's definition alone: `absorbNonce` duplexes, the duplex sets `nPending := 0`, and the `ground` update keeps it.
  - `t₁` is the state the cuts name, because `Rest` and `PRest` at `t₁` are derived from the same equation (`ro_sanity.lean`).
  - `ReadOodC`'s `Pre` is used only for `GrindCheckC`'s pre. The fact needs nothing from memory.
- **R1 to R1 at `k + 1`, and R1 to R2.**
  - The continuations quantify over the next state, and the part supplies `{t' with sponge := t'.sponge.sample.2}`, the state its `Rest` step uses. `sample_nPending` gives its queue empty from R1's `t'.sponge.nPending = 0`, by the Model alone.
  - On the ground arm, `sample` changes only `ground`. On the duplex arm, it is `r.duplex`, and `SpongeRust.duplex` is `{ r with state := ..., nPending := 0 }`, so its `nPending` is `0` for every `r`.
  - Memory meets this state through `Tr`, and only there. On the duplex arm, `DuplexC`'s frozen post is exactly `SpongeAt m' (regs .x10) r.duplex`, with `r` the sponge after the store of tag 0 at 75. On that arm the tag word was 0, so by `SpongeAt.ground` `r` equals `t'.sponge`, and `r.duplex = t'.sponge.sample.2`. The worker's claim checks out: the post names `r.duplex`, and `r.duplex.nPending = 0` holds for all `r` (also in `ro_npend.lean`).
- **Checks.** `ro_npend.lean` restates the three steps in the posts' shapes: the `GrindCheckC` arm at `readOodBits`, the `TM.sample.run` equation, and `r.duplex.nPending = 0`. My round-1 scratch (`scratchpad/rorev/rev.lean`) proved the first two independently, and the build below compiles the lemmas in `Cuts.lean`.

R2's part can now close labels 101 to 104 and 149 by contradiction at 100: `SpongeAt.nPending` gives the word 0, which is not 4, and 105 falls through since `0 < 4`.

## Build and tautology probe

- `LEAN_SLOT_MIN_FREE=40 LEAN_SLOTS=12 LEAN_SLOT_NOSCOPE=1 timeout 3600 campaign/scripts/lean-slot.sh --timeout 3500 lake build Rv64mcFaithful.ProofF.Whir.ReadOod.Cuts Rv64mcFaithful.ProofF.Whir.ReadOod.Parts`: "Build completed successfully", rc 0. The only warnings are the existing module-system notes on `Rv64mc/Heap/*`; none comes from the ReadOod modules.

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

Both were run from `formal/rv64mc` without `LEAN_SLOT_DIR`.

## Round-1 findings

- **RO1-1: fixed.** `R1At` and `R2At` state the conjunct beside `Tr`, and the derivation is above. In the twin, `readood_cuts.npend` checks the cut's Model state (`rec['t']['sponge']['n'] == 0`) after `Tr`, whose `tr_eq` ties it to the word at `a1 + 320`. The mutation `ro-npend` is caught in 22 of 24 cases. Defence sections 2.6 and 3.5 and the map's sections 5 and 9 are corrected.
- **RO1-2: fixed.**
  - `run_w2ro_fuzz_301.log`: `2000 cases, 0 failures, 0 lost`. Visits: R0 1914, R1 7762, R2 753; labels 123 and 127 124, 135 106, 140 134, 148 176; 59, 103 and 149 never, as they must.
  - `run_w2ro_fuzz_bound_302.log`: `1000 cases, 0 failures, 0 lost`. Bound checks: r0>r1 299, r0>r2 71, r1>r1 3602, r1>r2 299.
  - Seed 303, 13 mutations: each caught in 22 of 24 cases, except plain `ro-hp-delta` (0 of 24), which `--bound` catches in 22 of 24 (`run_w2ro_fuzz_bound_mut_ro-hp-delta_303.log`).
- **RO1-3: fixed.** `ROC` shortcuts only for `vars >= 2^59`, and its docstring and defence section 6 say so.
- **RO1-4: fixed.**
  - The map cites section 9.
  - `fuzz_ro.py`'s header says "walk's first call".
  - The dead fall-through from 62 to 63 is recorded.
- **RO1-5: confirmed** by my own build and probe runs above.

## Findings

### RO2-1 (low, stale docstring). `R2Goal` still describes the full-queue `duplex`

`Parts.lean:115` and `116`: "the stream's next scalar absorbed, a `duplex` for a full queue" and "labels 85 to 146, 149 to 153". Under the new `R2At`, the full-queue arm (101 to 104) and 149 are contradictions, not runs. A worker reading the docstring might plan a `DuplexC` segment that is no longer needed. Fix: say that 101 to 104 and 149 close by `nPending = 0` at 100. This is a comment, and the statement is unchanged.
