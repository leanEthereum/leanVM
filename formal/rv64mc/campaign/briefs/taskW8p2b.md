# Wave 8, track P2b (Keccak and the sponge), batch 2

Worktree `/home/devops/leanEthereum/leanVM-t5`, branch `formal/rv64mc-partial-p2b`, base `a21fadc5d`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p2b/DEFENCE.md`. Read `W8common.md` first, then P2's defence `defences/runW8p2.md` and its review `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8p2-R1.md` (above all its answer to (4)), P1's `defences/runW8p1.md` (the windows-free `memcpy`, `MemsetSpecO`, the sponge chain `Table/TranscriptP8P1` over a `keccak_f` hypothesis), `campaign/wip/README.md` (`SpongeNewF`).

## List, in order

1. **The windows-free `Spec.Hash.KeccakF.spec`** at the image (`Table/HashP8P2b.keccakF`), over P1's `RuntimeP8P1.memcpy` and `memset` (`MemsetSpecO`): re-run `keccak_f`'s five executor segments with `rv_sym` in the partial judgement, reusing `KeccakF/`'s `Round`, `Tables`, `stAt`, `Lanes`, `rcAt_of_copy` and the lane-matching blocks (the review estimates about 700 lines). Then instantiate P1's sponge chain (`duplex` 113, `absorb` 112, `sample` 52, `absorb_nonce` 149, `next_scalar` 109, `grind_check` 51, `samples` 132) with it, so they rest on environment facts only. Keep heartbeat margins at about 1.5x the measured need (`#count_heartbeats`).
2. `Sponge::new` 213: finish `wip/.../SpongeNewF.lean` (move it into `Rv64mc/`, delete it from `wip/` in the same commit), then `Transcript::new` 43.
3. `keccak_hash` 122 against `KeccakHash.specS` (`XorBlock.PreR` at its two `xor_block` calls is owed here), then `Input::digest` 5 against `InputDigestSpecS`.
