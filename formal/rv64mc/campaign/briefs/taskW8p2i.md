# Wave 8, track P2i (Keccak GKR leaves), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t5`, branch `formal/rv64mc-partial-p2i`, base `ccfe355ab`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p2i/DEFENCE.md`. Read `W8common.md` first, then `scope-mainspec.md` (Appendix A rows 60, 136 to 143), P4's `defences/runW8p4.md`, `defences/runW8p2h.md`, `runW8p3g.md` (the `F`/`W` pattern). Build before each commit and check its exit status. Track P3i is proving `concat` 87 at the same time; `sumcheck` 85 and `sumcheck_round_poly` 107 come after it.

## List, in order

1. `instance_weights` 140 (`Spec/Keccak/InstanceWeights`, over P3's `eSumEmbedBitsW` 30 and `reserve`).
2. `try_from_fn` 142 and the `Vec<E>`/`Vec<Option<E>>` `from_iter`s 143, 141 (specs against the Model, checked at `verify_layer`'s call sites).
3. A plan in the defence for `verify_layer` 138, `Keccak::open` 139 and `verify_keccak` 60: their cut points, callee contracts present and missing, a batch split.
