# Wave 8, track B1d (MainSpecB: bytecode), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t10`, branch `formal/rv64mc-boolb-b1d`, base `4542d129d`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b1d/DEFENCE.md`. Read `W8common.md` first, then `scope-mainspecB.md` (row "T4 bytecode"), B0's, B1a's and B1b's defences (`defences/runW8b0.md`, `runW8b1a.md`, `runW8b1b.md`), the recipe and pitfalls in `notes/total-correctness.md`, `notes/total-status.md`'s "No-abort contracts" table.

Same deliverables as `taskW8b1a.md`, `Table` theorems in `Table/BoolB1d*.lean`. The new vocabulary is `BytecodeOk` (`len = 16n`, `n` a power of two at most `2^15`, blocks and positions in range): define it once, against `decodeInput`'s and `Bytecode::new`'s checks, in its own module, so that `main`'s decoder invariant can produce it later.

## List, in order

`is_valid_encoding` 216, `counting_sort::<(u64, u16)>` 220, `counting_sort::<usize>` 219, `group_by_word` 218, `block_members` 217, `Bytecode::new` 215, `Bytecode::evaluate` 161 (over B1b's `eq_kernel`).
