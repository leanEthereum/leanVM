# Wave 7: what every worker's brief shares

The campaign moved to a new host on 2026-11-27: 48 cores, 377 GB, no other users. Paths in older briefs and defences (`leanVM-t-symt`, `leanVM-t-comb`, `systemd-run`, `MemoryMax=16G`) are the old host's: ignore them.

## Your environment

- Your worktree and branch are in your track brief. Its `formal/rv64mc/.lake`, `Rv64mc/Gen/`, `out/gen.elf` and `../Statement/.lake` were copied from a full build at the base commit `1aee1aa35b` (`Build completed successfully (6245 jobs)`), so a `lake build` of an existing module rebuilds nothing.
- **Every Lean command goes through the slot script**, from `formal/rv64mc` of your worktree, with these variables exported first (systemd user scopes do not work on this host, hence `NOSCOPE`):

```bash
export LEAN_SLOTS=16 LEAN_SLOT_NOSCOPE=1 LEAN_SLOT_MIN_FREE=24 LEAN_SLOT_DIR=/tmp/rv64mc-lean-slots
campaign/scripts/lean-slot.sh --timeout 1800 lake env lean Rv64mc/Proof/<path>.lean   # check one file
campaign/scripts/lean-slot.sh --timeout 3600 lake build <Module> ...                   # before each commit
```

- One `lake build` of your own at a time. Never `lake clean`, never delete `.lake`, `Rv64mc/Gen` or `out/`, never run `scripts/regen.sh`. Never edit `Rv64mc/Tactic/` (it rebuilds everything); report an executor problem in the defence. A background wait waits on a PID, never `until ! pgrep -f ...`.
- No Lean language server is available (the MCP server failed to start): iterate with `lake env lean` on the file, and split a long proof so finished parts sit in their own module that Lake caches (`PROVING.md`, "Iterating").

## Read first

`formal/rv64mc/campaign/README.md`, `PROVING.md`, `REVIEW.md` (sections 1 and 3: you are the implementer), `PARALLEL.md` (your track), then `notes/total-correctness.md`, `notes/how-to-prove-a-function.md`, `Rv64mc/Tactic/SymT.lean`'s header, `notes/total-status.md`'s legend, "Obligations" and "Owed" sections, and the defences your track brief names. `briefs/taskW6f.md` and `briefs/taskW6g.md` are the previous briefs: their "Lessons", "What the end needs" and "Constraints" sections still bind, with the build commands above in place of theirs.

## Deliverables (every track)

- Work your list **in order**, skipping a function whose callees are not yet total (say so). **One commit per function**: its proof module(s), its `Table` instance (new file `Rv64mc/Table/<Family>T7<track letter>.lean`, check `git ls-files formal/rv64mc/Rv64mc/Table` for free names), its row in `notes/total-status.md` (`yes`, module, `Table` theorem, open hypotheses; obligations struck only when your proof discharges them, new ones added with callers checked against `campaign/cg.json`; a new environment fact in the legend), and `formal/rv64mc/README.md`'s `Proof/` bullet and `Table/` list. Leave the summary counts to the merge.
- When one function stalls past about 45 minutes of effort, record it as not done with its obstacle and go on.
- **Defence**: write it as you go in your run directory (track brief), in `REVIEW.md`'s format: header with base, head and commits; per decision What, Why, Claims, Evidence (exact commands and output); which caller uses which conjunct of each new `Post`; which call-site fact discharges each conjunct of each new `Pre` (`python3 campaign/scripts/sites2.py <name>` from `formal/rv64mc`); Not done; Where to look hardest.
- Rules (`campaign/README.md`, "Rules"): no `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by` under `Rv64mc/`; no existing statement changes (a second contract sits beside the first, with a proof relating them where one follows); a `#guard_msgs in #print axioms` pinning `[propext, Classical.choice, Quot.sound]` (or fewer) on every `Table` theorem and main `total`; no raised `maxHeartbeats` without a reason and a measurement; module docstrings; no em-dashes or en-dashes; Lean lines at most 120 columns; comments only where necessary, no measurements in them.
- Commits: conventional (`feat(formal): ...`, `docs(formal): ...`), ending with `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`. Never push, never merge other branches unless your brief says so, never rebase.
- Before you finish: `campaign/scripts/lean-slot.sh --timeout 3600 lake build <every module you added>` passes with no warning from your modules; `git status` clean. Your final message: the head commit, the functions done (with `Table` theorems), not done (with obstacles), and the defence's path.
