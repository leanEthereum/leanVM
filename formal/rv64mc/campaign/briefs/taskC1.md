# Completeness, batch C1: what the tracks share, frozen first

Worktree `/home/devops/leanEthereum/leanVM-t4`, branch `formal/rv64mc-complete-c1` (from `formal/rv64mc-safety` at `8a46e1b97`). Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runC1/DEFENCE.md`. Read `W8common.md`, `PROVING.md`, and `campaign/plan-completeness.md` (whole; this batch is its section "Batch C1", items 1 to 8).

## List

Do the plan's C1 items 1 to 8, in one module `Model/Complete/Invariant.lean` (split into a few if it grows past about 400 lines), importing `Model.Walk` and C0's `Model/Complete.lean` where needed:

* Definitions: `ClaimSized`, `EvalShaped`, `RingSized`, `StackClaimComp`, `GluedComp`, `CompRoots`.
* Proved here: `stackOffsets_size_le`, `placements_le_stackLog`, `logBytecode_le_pushDepth`, `logMemory_le_pushDepth`, the `CompRoots` combinators (`CompRoots.bind`, `CompRoots.bindR`, `Comp.toRoots`), and the out-of-domain point's length if it is not already exported.
* Stated, not proved (they are the tracks' goals): the four `Returns` of item 6 and the three `StackClaimComp` constructors and `GluedComp`'s of item 7. State each as a `def …Goal : Prop := <statement>` (not a `theorem` with `sorry`, which is forbidden), so that a track proves `theorem … : …Goal` and track D can take the goals as hypotheses. Check that each goal is plausibly true (the plan and C0's survey argue each); if one is false as stated, fix its statement and say so.
* Also state track D's top-level target in the same style: `ModelComplete` from the goals (a `def AssemblyGoal`), so D can be written against it.

Then update `campaign/plan-completeness.md` with the exact names, and say per track which goals it proves and which it consumes.

## Rules

- New modules only; never edit existing `Model/*.lean` files (they rebuild every mirror's dependents), nor `EndStatement.lean`.
- Builds: the new modules only, `timeout 3600`, log, check rc; check `free -g` first; wait on PIDs, never `pgrep -f`; leave no background monitor running when you finish. No `sorry`, axioms, `native_decide`.
- `#guard_msgs in #print axioms` on each proved theorem.
- Commit once when done (amend fix-ups), ending with `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`; if git lacks an identity pass `-c user.name=scaraven -c user.email=sc4raven@gmail.com`, never change config. Never push.
- No em or en dashes; no measurements in comments; lines at most 120 characters.
