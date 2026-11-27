# Wave 7, track T5 (bytecode), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t5`, branch `formal/rv64mc-total-t5-1`, base `1aee1aa35b`. Run directory (defence): `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW7e/DEFENCE.md`. Read `W7common.md` (this folder, in the coordinator's checkout `/home/devops/leanEthereum/leanVM/formal/rv64mc/campaign/briefs/`) first.

Defences to read: `defences/runW6c.md` (`group_by_word`'s obstacle: a `Vec<(u64, Vec<u16>)>` representation, 32-byte elements each holding a `Vec<u16>` header; `CountingSortUsizeT`, `CountingSortPairsT`), `defences/runW6f.md` ("Known risks", first item: `ESumU16T`'s unconditional `ptr % 2 = 0`, which an empty `Vec<u16>` header in your representation must satisfy or be corrected for), `defences/runW6d.md` (`SavedT`), `backlog.md` (`RawVecT` for a header that lives in the heap).

## List, in order

1. `is_valid_encoding_of_a_leanisa_program` (216, class A: keep its partial postcondition, by a port or by a safety contract combined with the partial proof through `HoldsT.of_holds_post`, as `Proof/Field/KInvT.lean` does).
2. `group_by_word` (218): state the `Vec<(u64, Vec<u16>)>` representation once, in its own module, in terms of `VecReprT`'s predicates, so that `block_members`, `Bytecode::new` and `Bytecode::evaluate` (161, track T3, through 23 and 24's `ESumBlockT.U16sW`) can use it: say in the defence what 161 will need from it.
3. `block_members` (217), then `Bytecode::new` (215).

Independent of the other tracks. Not yours: anything outside T5.
