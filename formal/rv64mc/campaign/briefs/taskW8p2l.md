# Wave 8, track P2l (Keccak GKR), batch 4

Worktree `/home/devops/leanEthereum/leanVM-t5`, branch `formal/rv64mc-partial-p2l`, base the P2k merge on `formal/rv64mc-safety`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p2l/DEFENCE.md`. Read `W8common.md` first, then `defences/runW8p2k.md` (its "Not done"), the review `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/review-w8p2k-R1.md` (R1-1), and the `rv_closeT` pitfall and the closed-`Nat`-sum pitfall in `campaign/PROVING.md`. Build before each commit and check its exit status.

## List, in order

1. **`eqKernelF` unconditional (R1-1).** In a new file beside `Table/MultilinearP8P2k` (no merged file changes), give `eq_kernel` 137's functional and windowed contracts over P3k's `Table/MultilinearP8P3k.scalerNewF` (a drop-in for `MultilinearT6f.scalerNew`, dropping `hsn`) and `Table/FieldP8P3k.fromElemEF`, with an adapter from `FromElemEW.FnT` to what `EqKernelW` reads (only the pointer and the elements; restate `FromElemFn` as `FromElemEW.FnT` in a second form of the `EqKernelW` entry if needed). Its hypotheses should be the legend's environment facts only. Update row 137's open hypotheses.
2. **The rest of `verify_layer` 138's `Iota` with values**, per `runW8p2k.md`'s "Not done": the segment count (`p112`), the segment loop (`l200`, `l206`, `l236`: `iotaRust`'s fold through `ESumRcBitsW.SumFnT` and `E::mul`), `kappa` (`p260` to `p266`: `Table/Field.eSumCopied` combined with `ESumCopiedSafeT` by `HoldsT.of_holds_out`), and the product check (`p274` to `p294`, `e548`), each carrying `Rest`.
3. If time remains, whatever of `PartsD` does not wait on `sumcheck` 85.
