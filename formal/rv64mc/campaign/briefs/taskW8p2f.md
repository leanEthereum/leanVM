# Wave 8, track P2f (the transcript's merkle), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t5`, branch `formal/rv64mc-partial-p2f`, base `e8bea2384`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p2f/DEFENCE.md`. Read `W8common.md` first, then `defences/runW8p2e.md` (with its coordinator note; its "Not done" on `Transcript::merkle`), `runW8p2d.md`, the review `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8p2e-R1.md`, `Proof/Transcript/MerkleT.lean` (the safety proof whose cuts you follow), and B1c's `Proof/Transcript/MerkleB` (its `Shaped` invariant: the leaf lengths after the shape check).

## List, in order

1. `Transcript::merkle` 78 against `Merkle.specAl`: each of its four loops (shape check, position check, root check over `rootAl` and `memcmp`, the copy of the leaves into a fresh vector) with a functional invariant against `Model.TM.merkle`, every failure exit tied to the Model's `none` and the `Err` tag. First: `root`'s byte-level `DigestPostA` into word-level keeps of the transcript's and the proof's headers.
2. If budget remains: `read_ood` 47.
