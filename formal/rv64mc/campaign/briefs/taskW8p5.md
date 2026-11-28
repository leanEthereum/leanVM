# Wave 8, track P5 (layout leaves), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t4`, branch `formal/rv64mc-partial-p5`, base `9b77fa97d`. Defence: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runW8p5/DEFENCE.md`. Read `W8common.md` first, then P0's defence `defences/runW8p0.md` (the recipe for a windowed partial contract from a total one), P4's `defences/runW8p4.md` (the patterns that made specs wrong: an output slot not apart from an input read later; a transcript or proof without `ProofSafe` and apartness), P3's `defences/runW8p3.md` (`F`/`W` pairs: a functional total contract, then `holds_abort_code`), `scope-mainspec.md` (Appendix A), the Model's layout (`Rv64mc/Model/`: find the mirrors of `verifier::layout`).

These are class D: no spec exists. Each item: a spec against the Model, checked at every call site (`python3 campaign/scripts/sites2.py <name>`) and against the two patterns above before you prove it; then the proof (preferably as an `F`/`W` pair from the total proof's skeleton), with a `Table` theorem in `Table/LayoutP8P5.lean`. The layout family's integer-level functional correctness is also what `MainSpecB` needs (`scope-mainspecB.md`, risk 1): state the posts at the integer level the callers need.

## List, in order

1. `keccak_cell_lanes` 208, `jump_constraints` 148, `Table::constraints` 145.
2. `Form::evaluate` 146 (over P3's `eSumFormW`, 33, merged).
3. `Flushes::pair` 200, `column_kappas` 181, `stacked_blocks` 186.
