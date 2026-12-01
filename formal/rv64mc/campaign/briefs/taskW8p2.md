# Wave 8, track P2 (Keccak and the sponge), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t5`, branch `formal/rv64mc-partial-p2`, base `bff4ac1c6` (track P0's head; under review, so build on it but do not edit its files). Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p2/DEFENCE.md`. Read `W8common.md` first, then P0's defence `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p0/DEFENCE.md` (its recipe), `scope-mainspec.md`, `notes/status.md`'s Hash and Transcript families, `notes/proof-cost.md` ("Memory": the executor and byte stores).

Track P4 is deciding at the same time whether `DigestPost`'s frame (`Spec/Hash/Keccak.lean`) is true of the templates. Do not prove anything whose contract uses that frame until the coordinator tells you P4's verdict; start with the functions that do not.

## List, in order

1. `xor_block` 123 and `keccak_f` 114 (`Spec/Hash/KeccakF`, `Spec/Hash/Keccak`): functional contracts against the Model's permutation, proved at the image (their total proofs `XorBlockT`, `KeccakFT` give the skeleton). `keccak_f` is 391 instructions of straight-line rounds: plan the executor cost first (`notes/proof-cost.md`), split by rounds into cached modules.
2. `Sponge::new` 213, then `Transcript::new` 43 hypothesis-free.
3. After P4's verdict: `keccak_hash` 122, `Input::digest` 5, `Digest::words` 144 under its corrected precondition.
