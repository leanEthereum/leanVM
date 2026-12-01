# Wave 7, track T2 (transcript, WHIR, opening), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t2`, branch `formal/rv64mc-total-t2-1`, base `1aee1aa35b`. Run directory (defence): `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW7b/DEFENCE.md`. Read `W7common.md` (this folder, in the coordinator's checkout `/home/devops/leanEthereum/leanVM/formal/rv64mc/campaign/briefs/`) first.

Defences to read: `defences/runW6f.md` (in full: `RingSwitchT`'s parts with `BaseM` and `base_call` are the pattern for a transcript threaded through many calls), `defences/runW5b.md`, `runW6b.md`, `runW6d.md` (`TranscriptAtT`, `OwnedT`, `NextScalarsT`, `SavedT`).

## List, in order

1. **`Transcript::sumcheck_round_poly` (107)**: resume `campaign/wip/Rv64mc/Proof/Transcript/SumcheckRoundPolyT.lean` (`wip/README.md`: 817 lines, stops at the main theorem `kept`, two `sorry`s; unreviewed), moving it into `Rv64mc/` and deleting it from `wip/` in the same commit. It imports `Proof/Field/ESumCopiedSafeT` (wave 6f's last commit, unreviewed). **Highest priority of the whole wave: seven functions in T3 and T4 wait on `sumcheck`.** Commit it as soon as it builds.
2. **`sumcheck` (85)**. Its post must give what `table_sumcheck` (54), `verify_gkr_grand_products` (152), `verify_bus_balance` (48), `verify_layer` (138), `open` (139), `verify_keccak` (60) and `verify_whir`'s closure (74) need after it: read their templates around the call and say in the defence which conjunct each uses (`PROVING.md`, "Choosing the contract", item 6).
3. `StackWeight::evaluate` (99, class A: keep the partial postcondition), `GluedWeight::evaluate` (89, class A; see 6f's "Not done (pass 2)": its partial post rests on `induced_weight`'s partial spec, so give a safety contract as `Scaler::new` did and say what is owed), `verify_stacked_opening`'s closure (88).

Not yours: anything outside T2. Wave 6f's modules are being reviewed by another agent at the same time: do not edit them, add beside them; the coordinator will send you the findings.
