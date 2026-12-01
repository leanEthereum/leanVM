# Wave 8, track P3e (WHIR subspaces), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t9`, branch `formal/rv64mc-partial-p3e`, base `3f7fd4fc4`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p3e/DEFENCE.md`. Read `W8common.md` first, then `defences/runW8p3d.md` (its "Not done": each item below needs a callee's functional contract first), `runW8p3c.md`, `runW8p3b.md` (`EBufW`, `WBufW`), P1's `defences/runW8p1.md` (`memmove` proved: `RuntimeP8P1.builtinMemmove`, `memmove`).

## List, in order

1. `novel_basis` 116 functional (`Model.novelBasisRust`: the basis through the products loop, `reserve`, the `memcpy` of the products and the truncation), as an `F`/`W` pair over `NovelBasisT`'s parts.
2. `novel_eval` 80 (over 116 and `E::sum` 18).
3. `subspace_roots` 126 (its `memmove` call over P1's proved `MemmoveSpec`), then `Subspace::new` 76.
4. `induced_weight` 97 (over 79 and 76), then `GluedWeight::evaluate` 89 with no hypothesis left.
