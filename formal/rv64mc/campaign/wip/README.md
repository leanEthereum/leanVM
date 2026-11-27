# Unfinished proof files

Each file here is a proof module that was being written when the campaign stopped. They sit outside `Rv64mc/` so that the library's build (which builds every file under `Rv64mc/`) ignores them. To resume one, copy it to the same path under `formal/rv64mc/` in your worktree, finish it, and commit it there; delete it here in the same commit.

## `Rv64mc/Proof/Transcript/SumcheckRoundPolyT.lean`: `Transcript::sumcheck_round_poly` (107), track T2

- 817 lines. `lake env lean` stops at the main theorem `kept` (lines 795 to 817): `pro_ok`'s implicit `ret` is not determined, and two of its arguments are still `sorry`; the parts before it elaborate. Everything else (the parts, their invariants) was written in the stopped run and has not been reviewed.
- It imports `Rv64mc.Proof.Field.ESumCopiedSafeT` (in the library: `E::sum` over a copied slice for a possibly empty slice, which `VecT` does not make `Live`).
- Shape (from `defences/runW6f.md`, "Not done (pass 2)"): 13 calls (`next_scalars`, `next_scalar`, `grind_check`, `grinding_bits`, `<[Vec<E>]>::concat`, `E::mul`, `E::sum`, `alloc`, `panic_nounwind_fmt`) with the transcript threaded through; one call per executor run, about seven parts with invariants in the style of `Proof/Whir/RingSwitchT.lean`'s `base_call`.
- It unblocks `sumcheck` (85), which seven functions wait on (`plan.py`): finish it first.

## `Rv64mc/Proof/Layout/LayoutLimbT.lean`: `layout_limb` (209), track T1

- The contract (`PreT`: `sret` a caller's frame object, aligned; post `SumArr3T.PostT`, `OutT` `sret`'s 24 bytes) and the lemmas for the option it builds elaborate: `Opt` (a product's capacity `-1` or its slot a `Form`), `ob` (the option's fourteen stores, instructions 75 to 91), `ob_keep`, `ob_rd`, `ob_static`, `opt_move`, `ob_opt` (`SumFlatT.PreT`'s `OptF` for each element). `fin` (from instruction 66, pc 132: the stores, `sum`, the return) runs the executor and closes `sum`'s precondition, the static data and `NEXT`; its last goal (`Holds.post` after `sum`) is `sorry`: it needs `fin` to also take `R .x22 = regs .x22` to `R .x27 = regs .x27`, the frame through `ob`'s stores (a lemma like `ob_static` with `Tactic.frame_store`) and `sum`'s `OutT` (`sret`), and `PostT` from `hret1_16` to `hret1_23` (`FormT`'s parts; the freshness from `NEXT` at `sum`'s entry, weakened to the entry's).
- Not written (commented out at the end): the entry run (stop at pc 114, label 57, and pc 132), the part from pc 114 (`prod` into `top - 128`), `total`. One `rv_autoT` over the whole function exceeds the default heartbeats, so cut it as above. The four paths: `col` into `sret` after a dead `constant` (post from `ColAlT` by `TermAlT.formT_of` and `MemoryIfT.blk_of`); `constant(0)` copied into `sret` (`FormT.move`); and the two product paths through `fin`. `ColPre` is `SretPre`, so `prod`'s index argument on the label-35 path (a register only the other path sets) needs nothing.
- Reuses `SumFlatT.Base` and `SumFlatT.pro` (the same seven saved words); `fin`'s heartbeats are tight, so keep its context small (lemmas outside, as `ob_static`).
