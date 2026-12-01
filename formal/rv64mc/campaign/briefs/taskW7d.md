# Wave 7, track T4 (multilinear, Keccak), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t4`, branch `formal/rv64mc-total-t4-1`, base `1aee1aa35b`. Run directory (defence): `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW7d/DEFENCE.md`. Read `W7common.md` (this folder, in the coordinator's checkout `/home/devops/leanEthereum/leanVM/formal/rv64mc/campaign/briefs/`) first.

Defences to read: `defences/runW6f.md` (D1, D5, `ESumProjectT` which your 32 calls), `defences/runW6e.md` (the multilinear leaves' `OwnSliceT` contracts), `defences/runW6d.md` (`SavedT`), `defences/runW4b.md`.

## List, in order

1. `E::sum` (32, over `verify_layer`'s outer range; calls 29's closure, `ESumProjectT`).
2. `multilinear_eval::<E>` (90) then `::<K>` (59). Both call `Scaler::mul` on `Scaler::new`'s result, whose total `ScalerMulT.MulPreT` asks a model value only `Scaled::new`'s owed functional contract gives. Track T3 (worktree `/home/devops/leanEthereum/leanVM-t3`, branch `formal/rv64mc-total-t3-1`) is writing a safety-only second contract `Proof/Multilinear/ScalerMulSafeT.lean` as its first commit: when you reach 90, look for it with `git log --oneline formal/rv64mc-total-t3-1` and `git cherry-pick <that commit>` into your branch (only that commit). If it is not there yet, do 172's or 59's other parts first, or wait in short intervals; do not write your own copy. 90 is wanted early: T2's `verify_whir` closure (74) and T3's 152 (through 172) wait on it.
3. `GenericShunt` (172).

Not yours: `verify_layer` (138), `open` (139), `verify_keccak` (60) wait on T3's `eq_kernel` and T2's `sumcheck` and come in a later batch. Wave 6f's modules are being reviewed by another agent: do not edit them.
