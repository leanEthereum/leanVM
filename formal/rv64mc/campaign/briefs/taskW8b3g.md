# Wave 8, track B3g: two callees at a lowered heap end, for walk's heap use

Worktree `/home/devops/leanEthereum/leanVM-t9`, branch `formal/rv64mc-boolb-b3g`, base `52c768585` on `formal/rv64mc-safety`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b3g/DEFENCE.md`. Read `W8common.md` (all of it, with its rules at the end), the B3d defence `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b3d/DEFENCE.md` ("Not done": `walk`'s heap-use form needs `walkB` at every `env.lowerHeap hE`), `notes/total-correctness.md` (the lowered-environment convention, `HoldsT.of_holds_lower`, `Env.raise`), and precedents such as `BoolB1e18.tablesBF` and `deriveConfigBFW`. Build before each commit and check its exit status.

## List

1. `LayoutP8P5oE.buildLayoutW` (used in `walk`'s P45) and `BusT7c4.verifyBusBalanceC` (`specTC`, used in P48) restated at every `e₀.lowerHeap h` (second theorems beside them, by `HoldsT.of_holds_lower` or the existing lowering lemmas), so that `walk`'s `Lower.within` can be instantiated at the image.
