# Wave 8, track P3b (WHIR leaves with in-place buffers), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t9`, branch `formal/rv64mc-partial-p3b`, base `9b77fa97d`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p3b/DEFENCE.md`. Read `W8common.md` first, then P0's defence `defences/runW8p0.md` (the recipe), P3's `defences/runW8p3.md` (`F`/`W` pairs; its "Not done" says why these were left: an in-place buffer whose list of values evolves through stores and through `E::mul`/`base_mul` frames), P4's `defences/runW8p4.md` (`FoldRow.specR`), `scope-mainspec.md` (Appendix A).

## List, in order

1. A small reusable piece first: how an owned buffer's value list is carried through stores of one element and through callee frames that keep everything outside their own stack (state it once, in its own module, for the functions below and later tracks).
2. `fold_row` 83 against `FoldRow.specR` (windowed: `FoldRowT.PreT ∧ PreR`).
3. `ring_weight` 103, then `StackWeight::evaluate` 99 and `RingWeight::evaluate` 100 with no hypothesis left.
4. `Subspace::at` 79, `derive_config` 75.
