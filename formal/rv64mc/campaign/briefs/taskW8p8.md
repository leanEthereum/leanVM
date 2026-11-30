# Wave 8, track P8 (MainSpecW: walk functionally), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t8`, branch `formal/rv64mc-partial-p8`, base `50e72d618` on `formal/rv64mc-safety`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p8/DEFENCE.md`. Read `W8common.md` (all of it, with its rules at the end), `campaign/scope-mainspec.md` (what `MainSpecW` needs of `walk`), `campaign/scope-completeness.md` (Sections 2 and 6: `walk`'s target is the two-sided `Execution.specAlC`, `ResultOkAt ↔ isSome`, from the start), `notes/walk-obligations.md` (Functional: every callee's contract to use and what `walk` owes it), `Spec/Walk/Execution.lean`, `Model/Walk.lean`, `Proof/Walk*/` (`WalkT`'s cuts and parts), `campaign/defences/runW8b3a.md` (its plan for `walk`'s cut points and split), and the pitfalls in `campaign/PROVING.md`. Build before each commit and check its exit status.

`verify_bus_balance` (48) is still being proved functionally (track P6, branch `formal/rv64mc-partial-p6g`; its statement `BusBalW/Defs.FnTB` with `BcBound`). Take its contract as one named hypothesis until it merges.

## List, in order

1. `walk` 42's two-sided functional target, `Execution.PostC`/`specAlC` beside `Execution.Post`/`specAl` (no existing statement changes), and the functional join invariants (a `Rest`-style run equality against `Model.walkRust`/`walkBodyRust`, the values each later call reads), fixed in one definitions file; the model cut at `walk`'s calls, by `rfl`.
2. `walk`'s parts with values against them (up to four parallel subagents for disjoint parts, each told the build rules), through every callee's functional contract named in `notes/walk-obligations.md`, discharging what `walk` owes each; the 48 call through the named hypothesis.
3. `total` and its `Table` theorem as far as they go (conditional on 48's contract), then `verify_execution` 214.
