# Wave 7, track T1 (layout), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t1`, branch `formal/rv64mc-total-t1-1`, base `1aee1aa35b`. Run directory (defence): `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW7a/DEFENCE.md`. Read `W7common.md` (this folder, in the coordinator's checkout `/home/devops/leanEthereum/leanVM/formal/rv64mc/campaign/briefs/`) first.

Defences to read in full: `defences/runW6g.md` (above all D1 and D4), `defences/runW6e.md` (`FlushesFormT`, `HeldT`, `TermsApart`, `FormAl`, the sealed-part pattern), `defences/runW6c.md` (`ExtendTrustedT.InFoot`, what `build_layout` needs), `defences/runW6a.md` (`FormReprT`). Also read `f5d82eb2c` (`Flushes::memory_cols`, merged after 6g's defence was written).

## List, in order

1. **The contract gap first** (`defences/runW6g.md` D4, `PARALLEL.md` track T1): `tables` (175) allocates its `Vec<Table>` buffer between builder calls and copies every `Flushes` into it, so each `Flushes` builder's post must say the result's footprint (`FlushesMoveT.FFoot`) lies at or above `NEXT` at entry (or within what it held at entry). Prove second contracts with that post, beside the existing ones, for `pair` (200), `state_derived` (194), `state_step`, `counted`, `memory` (197), `memory_if` (210), `memory_cols` (196): re-prove only the last parts (`fin`, `total`) where the old post dropped a needed freshness fact (`NewV`, `held3`), reusing the existing parts (`mid` takes its continuation as a hypothesis). Instantiate each at the image. Before you state the new post, read `tables`' template (`Rv64mc/Gen/Tmpl/Verifier/Layout/Tables.lean`) and each `flushes_*` builder's (187 to 191) and say in the defence how the post is used there (D1's `move`'s hypotheses).
2. `Flushes::bytecode` (195), against the stronger posts: resume `campaign/wip/Rv64mc/Proof/Layout/BytecodeT.lean` (`wip/README.md`), moving it into `Rv64mc/` and deleting it from `wip/` in the same commit.
3. The `Form::sum` family: 207, 211, 203; then `layout_limb` (209).
4. If budget remains: `flushes_set` (189), `flushes_jump` (191; discharges 6e's argued `TermsApart` from the empty `Flushes`).

Not yours: anything outside T1 (`PARALLEL.md`'s table). Wave 6g's modules are being reviewed by another agent at the same time; do not edit them, add beside them. The coordinator will send you the review's findings to fix later.
