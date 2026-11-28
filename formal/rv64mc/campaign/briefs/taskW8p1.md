# Wave 8, track P1 (copies and allocation), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t4`, branch `formal/rv64mc-partial-p1`, base `bff4ac1c6` (track P0's head: the hybrid route's bridge lemmas, `HoldsW`, `MainSpecW`; under review, so build on it but do not edit its files). Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p1/DEFENCE.md`. Read `W8common.md` first, then P0's defence `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p0/DEFENCE.md` (its recipe for a windowed partial contract from a total one), `scope-mainspec.md` 1.3 and Appendix A, `notes/status.md`'s copy notes, `defences/runFixCopy.md`, `Table/CopyScratch.lean`.

These functions are hypotheses of most class-A theorems (`memcpy` 223 alone of 19), so closing them turns many A theorems hypothesis-free.

## List, in order

1. `memcpy` 223: the corrected `MemcpySpec` (bytes apart from the entry's stack, `CopyApart`), or a windowed second contract if it is simpler, proved from the total `Proof/Runtime/MemcpyT` (P0's `holds_and*`) where the total proof already tracks the copied bytes, otherwise ported. Then re-instantiate the 19 A theorems resting on it hypothesis-free, as new `Table` theorems beside the old ones, and `memcpy` 227.
2. `memset` 224 and `memmove` 225, likewise (`memset` 229, `memmove` 228, `linear_transpose` 36).
3. `try_allocate_in` 3 and 37, the generic `reserve` (38, 115, 117, 124, 169, 173, 178), then the A theorems resting on `reserve` (`linear_transpose`, `selector_point`, `samples`).
4. The drops 69, 72, then 71 and `drop Layout` 70 hypothesis-free.
