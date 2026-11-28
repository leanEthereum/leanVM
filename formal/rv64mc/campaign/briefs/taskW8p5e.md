# Wave 8, track P5 (layout), batch 5

Worktree `/home/devops/leanEthereum/leanVM-t4`, branch `formal/rv64mc-partial-p5e`, base `1e562c579`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p5e/DEFENCE.md`. Read `W8common.md` and `taskW8p5.md` first, then `defences/runW8p5d.md` (its "Not done": a register version of `SelfV`, `FormIn` across `memcpy` of `Option<Form>`), `runW8p5c.md`, the review `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8p5d-R1.md`, and the `rv_autoT … using` pitfall at the end of `notes/total-correctness.md`.

## List, in order

1. The shared piece: a register form of `SelfV` (the running sum in `FormRegT.FormR`'s registers), and `FormIn` carried across a `memcpy` of `Option<Form>` elements with an alive range.
2. `Form::sum`s 211 and 203, then `layout_limb` 209.
3. `Flushes::state_derived` 194, `state_step` 205, `counted` 198, `memory` 197, as budget allows.
