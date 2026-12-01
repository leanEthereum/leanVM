# Wave 8, track B0 (design and prototype for `MainSpecB`), one batch

Worktree `/home/devops/leanEthereum/leanVM-t3`, branch `formal/rv64mc-boolb-b0`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8b0/DEFENCE.md`. Read `W8common.md` first, then `scope-mainspecB.md` in full, `Final/MainSpecB.lean`, `Final/MainSpecTProof.lean`, `Core/HoldsT.lean`, `notes/total-correctness.md`.

`MainSpecB` narrows `MainSpecT`'s stop to "`a0 = 2` and the input does not decode". The scoping report proposes per-function second contracts with a narrower stop (`BudgetStop`: abort only when the heap at entry cannot hold this call's budget; no stop at all for non-allocating functions), and a cheaper route through partial contracts. Your job is to choose the design by prototyping, so the later tracks follow one recipe.

## List, in order

1. **Combinators**: `HoldsT.mono_stop`-style lemmas to narrow a contract's stop given a proof that its abort points are unreachable under a stated precondition; a `BudgetStop` definition and its weakening to `AbortStop`; whatever the composition of a caller from callees with narrowed stops needs (look at how `Total`, `Cuts` and the sealed callee wrappers compose `AbortStop` today).
2. **Prototype on three functions**: `fold_row`, `novel_basis` (its assert, tight at `mu = 2`) and `eq_kernel`: second contracts with the narrowed stop, `Table` theorems, beside the existing total ones. Also one allocating function (a small `grow_one` or `from_elem`) under `BudgetStop`.
3. **The recipe**, in the defence: how a later worker states a function's narrowed contract, what of its total proof it reuses (cuts, keep lemmas), and how the heap budget threads through a loop. Say whether the cheaper partial-contract route (`scope-mainspecB.md`) would be simpler for which functions, and estimate the campaign again from what the prototype cost.
