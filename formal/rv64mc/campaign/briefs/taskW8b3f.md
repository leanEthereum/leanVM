# Wave 8, track B3f: the layout's placements for the bus columns

Worktree `/home/devops/leanEthereum/leanVM-t9`, branch `formal/rv64mc-boolb-b3f`, base `e7fd8af4c` on `formal/rv64mc-safety`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b3f/DEFENCE.md`. Read `W8common.md` (all of it, with its rules at the end), `Model/Layout*.lean` (`buildLayoutRust`, `LayoutOk`, `LayoutOkI`, `buildLayoutRust_ok`/`_okI`), `crates/verifier/src/layout.rs` (`build_layout`, the placements), the B2c8 defence `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b2c8/DEFENCE.md` (`PlFit` in `Proof/Bus/BusBalBC/Defs.lean` on branch `formal/rv64mc-boolb-b2c8`, readable by `git show`), and `notes/walk-obligations.md`. Build before each commit and check its exit status.

## List

1. A Model lemma: every layout `l` that `buildLayoutRust` returns places columns 0 to 3 with `variables` equal to `l.logMemory` (columns 0 to 2) and `l.logBytecode` (column 3), each at most `l.stackLog`, and has more than 3 placements; stated so that, with `BuiltLayoutAt` / `LayoutAt` of `walk`'s memory, it gives B2c8's `PlFit` at 48's call. Prefer adding it as a field of `LayoutOkI` (a second structure beside it if the existing statement must not change) proved in `buildLayoutRust_okI`'s style.
2. The memory bridge: from `walk`'s `LayoutAt`/`BuiltLayoutAt` and the lemma, `PlFit m m' la` at 48's entry and return memories.
