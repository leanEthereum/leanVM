# Wave 7, track T3 (bus), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t3`, branch `formal/rv64mc-total-t3-1`, base `1aee1aa35b`. Run directory (defence): `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW7c/DEFENCE.md`. Read `W7common.md` (this folder, in the coordinator's checkout `/home/devops/leanEthereum/leanVM/formal/rv64mc/campaign/briefs/`) first.

Defences to read: `defences/runW6f.md` (D1, D5 and the `E::sum` closures `ESumFormT`, `ESumBlockT` your functions call; "Known risks", first item, on `ESumU16T`'s alignment), `defences/runW6d.md` (`SavedT`), `defences/runW3c.md`, `defences/runW4b.md`.

## List, in order

1. **A safety-only second contract of `Scaler::mul` (94)**, `Proof/Multilinear/ScalerMulSafeT.lean`, with its `Table` instance. Why: `eq_kernel` (137) and `multilinear_eval` (59, 90) call `Scaler::mul` on `Scaler::new`'s result, and `ScalerMulT.MulPreT` asks `ScalerAt` of a model value, which only `Scaled::new`'s functional contract (owed) gives. `notes/total-status.md` line 72 says the way: `ScaledMulT.mulSpecT` holds for every `tabs`, so take `tabs` as memory's contents (`ReadSliceT.rdList`), and `ScalerNewT.safeT`'s post (the slot's `Plain` words, or `ScaledNewT.PostT`'s `VecT` of 1408 elements) gives `MulPre` of them. The pre must be exactly what `ScalerNewT.safeT`'s post gives (plus the operand's facts), so that 137, 59, 90 chain them with environment facts only. **Commit it first and on its own**: track T4 cherry-picks that commit for 90 and 59.
2. `eq_kernel` (137): five functions wait on it. Its post must give what `verify_layer` (138, `try_from_fn`'s `SliceT` from the vector at `sp + 0x88`: `notes/total-status.md`, "Obligations"), `open` (139), `verify_keccak` (60), `Bytecode::evaluate` (161) and `verify_bus_balance` (48) need: read their templates around the call.
3. `Form::evaluate` (146), `E::sum` (23), `GenericShunt` (171), `ColumnClaim::on_stack` (130, class A: keep the partial postcondition), `Bytecode::evaluate` (161), `Vec::extend_desugared` (64).

Not yours: anything outside T3 (`sumcheck` (85) is T2's: 54, 152, 48 wait on it, so they are not in this batch). Wave 6f's modules are being reviewed by another agent: do not edit them, add beside them.
