# Wave 8, track P2c (hashing), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t5`, branch `formal/rv64mc-partial-p2c`, base `894409882`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p2c/DEFENCE.md`. Read `W8common.md` first, then `defences/runW8p2b.md` (with its coordinator note) and its review `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8p2b-R1.md` (above all R1-1, R1-2 and the recommendation on (5)), P4's `defences/runW8p4.md` (`KeccakHash.specS`, the Merkle `specS`, `InputDigestSpecS`).

`DigestPostS` keeps every byte outside the digest and off the stack, `NEXT`'s own included, so the callees must keep `NEXT`. The coordinator chose fix (b): NEXT-keeping second contracts, windows-free, so that the existing corrected contracts are proved exactly as written.

## List, in order

1. A lemma that `memcpy`'s and `memset`'s existing partial posts keep `NEXT` (under their owned destinations); NEXT-keeping second contracts of `xor_block` 123 and `keccak_f` 114 (add `env.next M = env.next m` to `KeccakFP.MemInvP`, in new modules beside `KeccakFP/`, as a second contract, not an edit of the merged files unless that is clearly simpler: say which) and of `Input::word` 4; their `Table` theorems.
2. `keccak_hash` 122 against `KeccakHash.specS`, including `XorBlock.PreR` at its two `xor_block` calls.
3. `Input::digest` 5 against `InputDigestSpecS`.
4. The Merkle functions against their `specS`: `hash_leaf` 120, `hash_pair` 121, `MerklePath::root` 119.
