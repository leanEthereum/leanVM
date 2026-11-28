# Wave 8, track P2d (Merkle), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t5`, branch `formal/rv64mc-partial-p2d`, base `543569aa1`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p2d/DEFENCE.md`. Read `W8common.md` first, then `defences/runW8p2c.md` (with its coordinator note) and its review `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8p2c-R1.md`, `defences/runW8p2b.md`, P4's `defences/runW8p4.md` (`Merkle.specR`).

## List, in order

1. `hash_pair` 121 against `HashPair.specS` (an `asm8`-style packing lemma for the compiler's shift/or order of the left digest's 32 bytes; then `memcpy_keepsNext` with `keccakHashS`).
2. `hash_leaf` 120 against `HashLeaf.specA` (`alloc`, `reserve`, `memcpy` into the leaf's byte vector, then `keccakHashS`).
3. `MerklePath::root` 119 against `Root.specA`.
4. `Transcript::merkle` 78 against `Merkle.specR`, as budget allows.
