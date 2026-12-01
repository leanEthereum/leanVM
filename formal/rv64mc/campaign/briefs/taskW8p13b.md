# Wave 8, track P13b: verify_keccak's openings fresh

Worktree `/home/devops/leanEthereum/leanVM-t10`, branch `formal/rv64mc-partial-p13b`, base `be814aea5` on `formal/rv64mc-safety`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p13b/DEFENCE.md`. Read `W8common.md` (all of it, with its rules at the end), the P11 defence `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p11/DEFENCE.md` (finding F4; `walk`'s S7 from label 559), `campaign/defences/runW8p2o.md` (`verify_keccak`'s functional proof, `Proof/Keccak/VerifyKeccakW*`, `Table/KeccakP8P2p`), `runW8b2b5.md` (its no-abort proof), and the pitfalls in `campaign/PROVING.md`. Build before each commit and check its exit status.

## List

1. A second contract of `verify_keccak` (60) whose post adds that the returned openings' buffers (the inputs' point, the slices, the outputs' point when `Some`) are freshly allocated (`Env.Fresh`, between the entry's and the return's `NEXT`), combined with its functional (and if needed its no-abort) contract, as `walk`'s S7 needs to separate them from the column claims' buffer. Derive from the existing posts plus allocation freshness where possible, else re-run the parts that allocate them. `Table` theorems; record in `notes/walk-obligations.md`.
