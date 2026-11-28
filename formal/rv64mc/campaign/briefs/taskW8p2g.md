# Wave 8, track P2g (transcript leaves of WHIR), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t5`, branch `formal/rv64mc-partial-p2g`, base `5a5ec92f1`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p2g/DEFENCE.md`. Read `W8common.md` first, then `defences/runW8p2f.md` (with its coordinator note; its plan for `read_ood`), `runW8p2b.md` (the windows-free sponge chain at the image), P4's `defences/runW8p4.md`.

## List, in order

1. `read_ood` 47 (over `TranscriptP8P2b.grindCheck`, `samples`, `nextScalar`).
2. `sample_queries` 77 (its spec `sampleQueriesSpec`, audited `ok` by P4; over `samples` and the log2 tables).
3. `next_scalars` 44 functionally and its iterator 212 (`Spec/Transcript/NextScalars`, `ScalarsIter`), if budget remains.
