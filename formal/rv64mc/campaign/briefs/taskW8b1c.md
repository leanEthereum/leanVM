# Wave 8, track B1c (MainSpecB: transcript and Merkle), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t8`, branch `formal/rv64mc-boolb-b1c`, base `4542d129d`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b1c/DEFENCE.md`. Read `W8common.md` first, then `scope-mainspecB.md` (row "T3 transcript and Merkle" and the B1 wave table), B0's, B1a's and B1b's defences (`defences/runW8b0.md`, `runW8b1a.md`, `runW8b1b.md`), the recipe and pitfalls in `notes/total-correctness.md`, `notes/total-status.md`'s "No-abort contracts" table and its legend.

Same deliverables as `taskW8b1a.md`: per function a no-abort second contract (no stop, `Fits` where it allocates, `Placed` heap inputs, `preB_lower`), a `Table` theorem in `Table/BoolB1c*.lean`, a `within` corollary, a row in the "No-abort contracts" table. Take callees' no-abort contracts from the merged tracks (`BoolB1a*`, `BoolB1b*`, `BoolB1bI`); where one is missing, state it once in a small module and say so. The transcript's `ground` state (`TranscriptOk`) is the new vocabulary here: define it once, against the protocol, in its own module.

## List, in order

`Sponge::absorb` 112, `duplex` 113, `sample` 52, `absorb_nonce` 149, `next_scalar` 109, `grind_check` 51, `samples` 132, `next_scalars` 44, `hash_leaf` 120, `root` 119, `sumcheck_round_poly` 107, `merkle` 78, `sumcheck` 85.
