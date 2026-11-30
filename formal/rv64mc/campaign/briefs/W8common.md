# Wave 8: what every worker's brief shares (the verdict campaigns)

The total campaign is finished: all 229 functions have total contracts, `MainSpecT` and `HaltsSafely image` hold with no hypothesis (`Final/MainSpecTProof.lean`, `Final/HaltsSafelyImage.lean`). Wave 8 starts the two campaigns the headline theorems `rv64_safeVerdict` and `rv64_boolVerdict` (`Final/Headline.lean`) still need: `MainSpec` (`Final/MainSpec.lean`: a return with `a0 = 0` read an input that decodes to an accepted proof; partial functional correctness against the Model) and `MainSpecB` (`Final/MainSpecB.lean`: on an input that decodes, `main` never aborts). Their scoping reports are `campaign/scope-mainspec.md` and `campaign/scope-mainspecB.md`: read the one for your track in full.

## Decisions taken by the coordinator

- **Hybrid route for `MainSpec`** (`scope-mainspec.md` 2.4): partial contracts may add `Windows env (regs .x2) m` to their precondition, so a partial proof uses its callees' total contracts (through `HoldsT.holds` and the bridge lemmas track P0 writes) and the total campaign's vocabulary (`VecT`, `FormT`, `FlushesFormT`, `TranscriptAtT`, the footprint and keep lemmas). The end theorem is reached through new theorems beside the old ones (`MainSpecW`, `rv64_sound_w`, headline theorems over it), concluding the same `SafeVerdict image` and `BoolVerdict image`. Existing windows-free contracts imply the windowed ones, so every class-A theorem and class-C spec still serves.
- **No statement changes**, the trusted ones above all: `MainSpec`, `MainSpecB`, `MainSpecT`, `Holds`, `HoldsT`, `EndStatement.lean`, the existing `Final/*`, existing specs and proofs. A wrong or too narrow spec gets a corrected second contract beside it, with the call sites that need it moved to the new one. `MainSpecB` keeps its "no out-of-heap" promise.

## Your environment

- Your worktree and branch are in your track brief, branched from `95018714d` (`formal/rv64mc-safety`). Its `.lake` holds an older full build; the first `lake build` rebuilds what changed since (minutes, not hours).
- **Every Lean command goes through the slot script**, from `formal/rv64mc` of your worktree:

```bash
export LEAN_SLOTS=16 LEAN_SLOT_NOSCOPE=1 LEAN_SLOT_MIN_FREE=24 LEAN_SLOT_DIR=/tmp/rv64mc-lean-slots
campaign/scripts/lean-check.sh Rv64mc/Proof/<path>.lean            # check one file, 24 GB resident cap
campaign/scripts/lean-slot.sh --timeout 3600 lake build <Module> ...  # before each commit
```

- One `lake build` of your own at a time. Never `lake clean`, never delete `.lake`, `Rv64mc/Gen` or `out/`, never run `scripts/regen.sh`. Never edit `Rv64mc/Tactic/` or `Rv64mc/Core/` existing files (they rebuild everything); new files in `Core/` are fine if you need them. A background wait waits on a PID, never `until ! pgrep -f ...`. No Lean language server: iterate with `lean-check.sh`, split long proofs into modules Lake caches.

## Read first

`campaign/README.md`, `PROVING.md`, `REVIEW.md` (sections 1 and 3: you are the implementer), `briefs/W7batch2.md` (toolchain pitfalls: `omega` recursion depth, kernel blow-ups from `simp`/`rfl` on `getMem`), your scoping report, `notes/status.md` (the partial ledger) and `notes/total-status.md`'s legend.

## Deliverables

- Work your list in order; one commit per function or per coherent piece. A function proved partially at the image gets its `Table` theorem (new file `Rv64mc/Table/<Family>P8<track letter>.lean`; check free names with `git ls-files`), its row in `notes/status.md` (class, module, theorem, remaining hypotheses) and `formal/rv64mc/README.md`'s `Proof/` bullet and `Table/` list. Leave summary counts to the merge.
- Stalled past about 45 minutes on one item: record it as not done with its obstacle and go on. A spec you find false of the binary is a finding: show it (a concrete run, `Table/CopyScratch.lean`-style, or a call-site argument) and write the corrected second contract.
- **Defence** in your run directory, in `REVIEW.md`'s format: header with base, head, commits; per decision What, Why, Claims, Evidence (exact commands and output); for each new contract, which call-site fact discharges each `Pre` conjunct (`python3 campaign/scripts/sites2.py <name>`) and which caller uses each `Post` conjunct; Not done; Where to look hardest.
- Rules (`campaign/README.md`): no `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`; `#guard_msgs in #print axioms` pinning `[propext, Classical.choice, Quot.sound]` (or fewer) on every `Table` theorem and end theorem; no raised `maxHeartbeats` without a reason and a measurement; module docstrings; no em-dashes or en-dashes; Lean lines at most 120 columns; comments only where necessary, no measurements in them.
- Commits: conventional (`feat(formal): ...`), identity `git -c user.name=scaraven -c user.email=sc4raven@gmail.com`, ending with `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`. Never push, merge or rebase.
- Before you finish: `lake build` of every module you added passes with no warning from your modules; `git status` clean. Final message: head commit, what is done (with theorems), not done (with obstacles), the defence's path.
- **Heartbeats are measured, never copied.** For each raise, replace it by `#count_heartbeats in` in a scratch copy, run it, and set the limit at about 1.5x the use (put the use in the commit message). A limit copied from a T proof, or "measured" only by failing one step lower, has been found at 3% margin.
- **Ledger rows go in the right table.** A no-abort row (`…B` proof, `BoolB…` theorems) is added as the last row of the "No-abort contracts" table in `notes/total-status.md` (before the notes that follow the table), never beside the function's total row in "By function"; notes owed by callers go after the table, never between rows.
- **A no-abort contract must be shown satisfiable.** A budget that compounds (a callee's charge bounded by the heap used so far, then counted as used) can exceed `2^64`, and the contract is then vacuous (`FlushesKeccakB.preB_false`, track B1e batch 12). With every new no-abort `Table` theorem, prove its budget at the image below the heap (`heapEnd - heapStart`, `Final/MainSpec.heapStart = 0x20000000`, where `NEXT` starts; not `heapEnd - staticLo`, which is 0 at `Rv64mc.env`), or a round bound such as `2^30`, mind the closed-`Nat`-sum pitfall, and say in the defence which caller's `Fits` it is part of. Reviewers check this.
- **Commit at a coarse granularity.** One commit per finished function (or one per batch when its items are small), never one per part, helper file or fix-up; amend or squash your own unmerged fix-ups into the commit they fix. Build and check rc before each commit as before.
