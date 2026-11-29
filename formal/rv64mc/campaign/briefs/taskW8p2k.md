# Wave 8, track P2k (Keccak GKR), batch 3

Worktree `/home/devops/leanEthereum/leanVM-t5`, branch `formal/rv64mc-partial-p2k`, base `a96782b85`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p2k/DEFENCE.md`. Read `W8common.md` first, then `defences/runW8p2j.md` (with its coordinator note; the `VerifyLayer` spec; Iota needs `eq_kernel`), `runW8p2i.md` (plan D3), the review `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8p2j-R1.md`, and the `rv_closeT` pitfall in `campaign/PROVING.md`. Build before each commit and check its exit status.

## List, in order

1. `eq_kernel` 137 functionally (`Spec/Multilinear/EqKernel`, P4's corrected `EqKernelR`), over `Scaled::new` and `Scaler::mul`'s functional contracts.
2. `verify_layer` 138's `Head` (with `NextScalars.spec` combined with `NextScalarsT` by `HoldsT.of_holds_out`) and `Iota` parts, then as much of 138 as its callees allow.
