# Wave 8, track P3h (ring switch and WHIR closures), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t9`, branch `formal/rv64mc-partial-p3h`, base `3e65b372d`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p3h/DEFENCE.md`. Read `W8common.md` first, then `defences/runW8p3g.md`, `runW8p3d.md`, P4's `defences/runW8p4.md` (`RingSwitchR`'s `coefficientsSpecR`, `targetSpecR`, `switchSpecR`, and `StackedOpeningR`/`StackedOpeningAl`), `scope-mainspec.md` (Appendix A). Probes go under the scratchpad, not inside the worktree.

## List, in order

1. `ring_coefficients` 133 and `ring_target` 134 against P4's corrected contracts, then `ring_switch` 61 against `switchSpecR`.
2. `verify_whir`'s closure 86 (over `ext_row` 82).
3. A plan in the defence for `verify_whir`'s main closure 74 (928 instructions, 15 loops) against `whirSpecAl`: its cut points, which callee contracts exist now and which are missing, and a split into batches.
