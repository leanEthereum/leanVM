# Wave 8, track B1b (MainSpecB: field and multilinear), batch 2

Worktree `/home/devops/leanEthereum/leanVM-t7`, branch `formal/rv64mc-boolb-b1b2`, base `4861555ab`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b1b2/DEFENCE.md`. Read `W8common.md`, `taskW8b1a.md` and `taskW8b1b.md` first (same rules and deliverables), then batch 1's defence `defences/runW8b1b.md`, review `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8b1b-R1.md`, B1a's `defences/runW8b1a.md` and `runW8b1a2.md` (the `grow_one`, `spec_extend`, `concat` analysis and `CapB`).

## List, in order

1. `powers` 53 (over B1a's `grow_one`; the loop carries the heap bound through the doubling).
2. The two `concat`s, 110 and 87 (B1a batch 2's "Not done": heap accounting in their cut invariants via `allocW`, `SpecExtendB.within` and `CapB`), then `stack_point` 131 over 87.
3. `E::sum` 32 (over 29; `product.len ≥ 47`, `mu.len ≥ 16`, the inner iterator `Placed`), and 27 if its chunk-size fact is cheap.
4. `multilinear_eval`'s GenericShunt adapter 172 and 64 (over `on_stack` only if it has a no-abort contract by then; otherwise say so).
