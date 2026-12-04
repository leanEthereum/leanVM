# W2 GluedEval (`GluedWeight::evaluate`) cut review, round 2

I reviewed:
- `Parts.lean`'s `B2Goal`;
- defence section 7;
- the twin changes in `gluedeval_cuts.py`: `stop_s0_s1`, `stop_s4`, the visit counters, and the `ge-stop-s4` and `ge-cnt-j` mutations;
- the per-case bound reset in `fuzz_ge.py`;
- the round-2 logs;
- `campaign/scripts/goal-taut-probe.sh` (97098cc89a), which I ran myself.

## Verdict

**Frozen.** Nothing blocks.

## Checks

1. **GE1-1 is fixed.**
   - `B2Goal` now quantifies `i'` outside, takes a continuation for `G2At … (i' + 1)` only, and takes G3's continuation for the exit. This is the `I10Goal`/`B6Goal` pattern.
   - My round-1 probe term no longer applies: the defence reports its `Type mismatch`.
2. **The tautology probe works, and I reran it.**
   - I set up a clean scratch worktree at 97098cc89a, copied in the untracked `GluedEval/`, and built through lean-slot with `--timeout`.
   - On the current `Parts.lean` it reports `goals: 18, ok: 18, tautologies: 0`.
   - Positive control: I made a copy, `PartsOld.lean`, with round 1's circular `B2Goal` restored. The probe reports `TAUT Rv64mc.ProofF.Whir.GluedEval.B2Goal: closed by one of its own hypotheses` and `tautologies: 1`. So it catches the defect class it was written for.
   - It only finds one-step closures: a hypothesis whose conclusion unifies with the target at reducible transparency, with each premise closed by a hypothesis. It is a guard against this defect class, not a proof that a goal has content. That is adequate as a mechanical gate.
   - Addendum: the script at 97098cc89a, the one I ran, missed tautologies whose continuation concludes in a definition over binders (`Run ..`). The fix is at 92ec92cd39, with `--selftest` controls. af889af7c0782cfb0 reran it and reports 0 tautologies in 18 goals. I did not rerun it myself. The freeze stands on that rerun. Later reviews use the fixed script and `--selftest`.
   - Caveat on my run: `Closure1/Parts` did not build in my scratch tree, because `RingWeight/` is untracked and I did not copy it. Its probe line (3 of 3 ok) therefore read a stale olean, so I do not count it. Its current `B2Goal` text does have the `(k + 1)` form.
3. **GE1-2 is accepted, and the slack at s0 and s1 is acceptable.**
   - `stop_s0_s1` at G0 and `stop_s4` at G4 check the inequalities from the cut's ghosts alone.
   - The equality parts (`rootsP + allocP (8 n) = qδ 0`, `qδ k + atP = qδ (k + 1)`) restate the twin's own definitions. Only the `≤ gluedP` parts have content.
   - A few-byte shift at s0 or s1 cannot fail an inequality that holds with the slack of later terms. A mutation test can only catch shifts larger than the slack, and the Lean obligation is the inequality itself, which holds. So the slack is not a gap.
   - `ge-stop-s4` is caught at G4 (32 failures). `ge-delta-q` is now also caught without `--bound`, through the same check.
4. **GE1-3 is accepted.**
   - Per-call counters, reset at G0, fix `i` = the G2 visit number, `k` = the G4 visit number (checked at G4, G5, I1 to I9, G7 and G8), and `j` = the cut's visit number since the last G4.
   - The counters are keyed by `id(frame)`. That is safe because every call resets them at its own G0 visit.
   - `ge-cnt-j` is caught at G5 and every inner cut.
5. **The evidence holds.**
   - Main fuzz, 5121 to 5124: 2,400 cases, 0 failures.
   - `--bound` runs 5221 and 5222, with the per-case reset (`fuzz_ge.py:109`): 1,000 cases, 0 failures.
   - The r2 mutations: 16 of 16 caught.
   - Guest-input capture 5421, on the updated twin: rc 0, 976 calls, 0 failures, 0 cut failures, and 18 `GluedEvalC` calls with no `Pre` or other failures.
   - The verdict does not depend on anything still pending.
6. **The rest of round 1 stands.** Section 7 changes no cut, and `Cuts.lean` is unchanged.
   - The callee posts, the side conditions, the slots, the stop-site budgets and the QF0/QF split are as reviewed in `review-w2-ge-r1.md`.
   - The scratch worktree is removed.

## Non-blocking

- **GE2-1.** In the twin's stop checks, the equalities are tautological in Python. Either drop them, or compute `atP` from the `at` call's observed `atP` charge (the bound-carrying mode's contract `D`), so that the equality compares two independent sources.
