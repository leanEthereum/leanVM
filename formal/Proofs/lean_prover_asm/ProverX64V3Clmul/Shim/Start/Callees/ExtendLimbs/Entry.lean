module

public import ProverX64V3Clmul.Shim.Start.Callees.ExtendLimbs.Entry.One
public import ProverX64V3Clmul.Shim.Start.Callees.ExtendLimbs.Entry.Four
public import ProverX64V3Clmul.Shim.Start.Callees.ExtendLimbs.Entry.Fin

/-!
# `Vec<F192>::extend_trusted`: from the entry

The entry's walk ends at `fin` (no triples), at `one` (fewer than eight, or the ranges overlapping,
which they do not), at `four` (eight or more), or at the call of `do_reserve_and_handle`, dead: the
count `n` is at most `cap - len` (`count_eq`, `gt_test` of `LayoutTables/Extend`).

The leaves are split by target (`Entry/One`, `Entry/Four`, `Entry/Fin`) over the entry's
environment (`Entry/Env`) and arithmetic (`Entry/Arith`), so that each module's kernel check is
measured apart.
-/
