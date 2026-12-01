# Completeness, batch C2: tracks A to D in parallel

Read `W8common.md`, `PROVING.md`, `campaign/plan-completeness.md` (whole: the frozen C1 section, the steps table, the tracks), `Rv64mc/Model/Complete/Invariant.lean` and `Goals.lean`. Every goal is a `def …Goal : Prop` in `Goals.lean`; a track proves `theorem …  : …Goal` for each of its goals, in new modules `Rv64mc/Model/Complete/<Track><Step>.lean`. Never change `Invariant.lean`, `Goals.lean`, any existing `Model/*.lean`, nor `EndStatement.lean`: if a goal is false or unusable as stated, stop that goal and report to the coordinator with a witness or the reason; do not restate it yourself.

| track | worktree | branch | goals to prove |
| --- | --- | --- | --- |
| A, steps 2 to 5 | `leanVM-t4` | `formal/rv64mc-complete-c2a` | `CommitGoal`, `BusCompGoal`, `BusReturnsGoal`, `TablePhaseCompGoal`, `TableReturnsGoal`, `TableClaimsSizedGoal`, `PublicInputCompGoal`, `PublicReturnsGoal` |
| B, Keccak and ring switch | `leanVM-t7` | `formal/rv64mc-complete-c2b` | `KeccakPhaseCompGoal`, `KeccakReturnsGoal`, `RingSwitchCompGoal` (first check `Model/KeccakGkr.lean` for a `getD` on an `Option` helper: `scope-completeness.md`, risk 4) |
| C, stacked opening | `leanVM-t9` | `formal/rv64mc-complete-c2c` | `StackClaimCompEqGoal`, `StackClaimCompOodGoal`, `StackClaimCompRingGoal`, `GluedCompOodGoal`, `GluedCompQueriesGoal` (scratch proofs in `scratchpad/runC1/DEFENCE.md` and `runC1/scratch/`), the final-level `decide`, then `StackedOpeningCompGoal` |
| D, assembly | `leanVM-t10` | `formal/rv64mc-complete-c2d` | `theorem assembly : AssemblyGoal`, starting from the reviewer's compiled walk body `scratchpad/review/c1/D.lean` (`compWalkBody`; needs `attribute [local irreducible] NoCommit`); what is left is the top: `finish`, the converse of `runProof_of_simRoots`. Then `modelComplete_of : TrackGoals → ModelComplete` in a `Final/` file, and `rv64_completeVerdict_of_goals : TrackGoals → CompleteVerdict image` |

The scratchpad is `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/`. Defence: `runC2<track>/DEFENCE.md` there.

## Rules

- All four worktrees are at `6695aa1bf`. Before the first build, copy the main checkout's fresh build: `rsync -a /home/devops/leanEthereum/leanVM/formal/rv64mc/.lake/build/ <worktree>/formal/rv64mc/.lake/build/` (same commit, so nothing rebuilds), then `lake build --no-build <a module you import>` to confirm.
- Four tracks share the host: build only your new modules, `timeout 3600`, log, check rc; check `free -g` first and wait if under 40 GB available; wait on PIDs, never `pgrep -f`; leave no background monitor running when you finish.
- No `sorry`, axioms, `native_decide`; `#guard_msgs in #print axioms` on each goal theorem. Heartbeat raises per declaration, about 1.5x the measured use (`#count_heartbeats` under `Elab.async false`); profile before raising.
- Commit once per finished goal group (amend your fix-ups), ending with `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`; if git lacks an identity pass `-c user.name=scaraven -c user.email=sc4raven@gmail.com`, never change config. Never push.
- No em or en dashes; no measurements in comments; lines at most 120 characters.
