# Wave 8, track P13a: second contracts of clone::<E> and extend_desugared for walk

Worktree `/home/devops/leanEthereum/leanVM-t9`, branch `formal/rv64mc-partial-p13a`, base `be814aea5` on `formal/rv64mc-safety`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p13a/DEFENCE.md`. Read `W8common.md` (all of it, with its rules at the end), the P11 defence `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p11/DEFENCE.md` (findings F6 and F8; `Proof/WalkC/*` on branch `formal/rv64mc-partial-p11`, readable by `git show`), `Proof/Runtime/CloneEF.lean` (P3p's `Vec<E>::clone`), `Proof/Runtime/ExtendDesugaredF*` (P9), and the pitfalls in `campaign/PROVING.md`. Build before each commit and check its exit status.

## List

1. F6: a second functional contract of `Vec<E>::clone` (55) whose post also states the result's pointer when the source is empty (the dangling `8`, below `NEXT`, so `Live`), as `walk`'s S5 inner loop needs for a table of height 0.
2. F8: a second functional contract of `extend_desugared` (64) keeping each pushed point's `ApartB` against the returned buffer (`ExtendDesugaredF.postV_of` drops it), as `walk`'s S8 needs.
Both beside the existing contracts (no statement change), with `Table` theorems; record in `notes/walk-obligations.md`.
