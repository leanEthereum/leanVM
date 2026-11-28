# Wave 8, track B2b (MainSpecB: Keccak), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t10`, branch `formal/rv64mc-boolb-b2b`, base `ccfe355ab`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b2b/DEFENCE.md`. Read `W8common.md` and `taskW8b1a.md` first (same deliverables, `Table/BoolB2b*.lean`), then `scope-mainspecB.md` (row "T7 Keccak": `claim.point` length `log_steps - 4 + 1`, `mu` 16, weights 1600, `KECCAK_RC` range), the B tracks' defences (`defences/runW8b0.md`, `runW8b1a*.md`, `runW8b1b*.md` (`eq_kernel`, the sums), `runW8b1c*.md` (`sumcheck`, the transcript's ground state), `runW8b1e*.md`). Build before each commit and check its exit status.

## List, in order

`linear_transpose` 36, `instance_weights` 140, `try_from_fn` 142 (B1a's analysis: track `x21 = x22`), then a plan in the defence for `verify_layer` 138, `Keccak::open` 139 and `verify_keccak` 60 (the shape facts they need and from where).
