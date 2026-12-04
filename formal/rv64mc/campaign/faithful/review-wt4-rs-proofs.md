# Review: ring_switch at the image (wave T4), parts F to O, `run`, `total`, `total_image`

Branch `formal/rv64mc-faithful-wt4`, reviewed at `be541d3516` (code as at `a6e0a20fbd`; `be541d3516` changes one line of `wt4-defence.md`). Diff `f6ca4a7a55...be541d3516`, restricted to `RingSwitch2/` and the defence's section "ring_switch at the image (wave T4)". The `VerifyKeccak`, `MultilinearEvalE` and `Shared/Contracts/Multilinear.lean` changes in the same diff come from faithful's merge (`5f268b34cf`, second parent `1d5bf8b500`) and are out of scope.

**Verdict: merge.** No blocking finding. The non-blocking findings are below.

## Checks

1. **Statement drift: none.** `RingSwitch2/Cuts.lean` and `Shared/Contracts/RingSwitch.lean` were last changed in `c2f0d6edc1`, `RingSwitch2/Defs.lean` in `fdf27d8fd2`, and `RingSwitch2/Parts.lean` in `61061e147b`. All of these are ancestors of `f6ca4a7a55` and were reviewed there. `git diff c2f0d6edc1 a6e0a20fbd` over the four files is empty.
2. **`total_image`'s hypotheses.** In `out/genF.elf`, `.rodata` starts at `0xa0000000` (file offset `0x2e000`). The word at `0xa0000348` is `0x8888888888888888` and the word at `0xa00003e0` is `0xaaaaaaaaaaaaaaaa`. Both match `Link/Verifier/RingSwitch.lean`'s `d_c8_d07a1b83.addr` and `d_c8_6893a08c.addr`. `d_ALLOCATOR.addr = 0xa0002008` is the start of `.bss`, the allocator's 48-byte object. `LinkOk` is closed by `⟨rfl, rfl, rfl⟩`. The generated need is `1584` (`GenF/Needs.lean:293`). Every callee comes from its image theorem: `grindCheck_image`, `Deallocate.total_image`, `alloc_image_c`, `duplex_image`, `halt_image`, `memcpy_image`, `Frobenius8.total_image`, `PolyEval.total_image` and `Clmul.total_image`. The 8-aligned stack limit and `KeccakFData` feed only `grind_check` and `duplex`.
3. **`total` from `run`.** There are five strong inductions: `tgt` on `8 - q`, `psi` on `(|s| - k) * 8 + (8 - b)`, `row` on `8 - q`, and, nested in `row`, `sq` on `64 - (8j + k)` and `mul` on `8 - b`. Every recursive call takes its bound from the frozen cut it receives (`TgtAt`, `PsiAt`/`Img`, `CoefAt`, `SqAt`, `MulAt`/`Row`) and closes with `omega`. Nothing is assumed beyond the parts' own statements. `total` gets `own = bp` and `ret = regs .x1` from the precondition, and gets `Ctx.Ok` from `Ctx.Ok.of_entry`.
4. **Parts H and L.** Each is one `rv_symTH` chain. H has 15 executor calls and its last stop is index 2406, label 1203. L has 17 calls and its last stop is index 4642, label 2321. Neither part has an intermediate cut or a twin. H hands over to the frozen `MulEnd q b` through `h_post`, and L to the frozen `PsiEnd k b` through `l_post`. Both close the continuation `hk` at the cut's own index. The Model facts are proved: `eMul_swap` from `Model.eMul_eq`, `psi_limbs` from `Model.eAdd_eq`, `Model.eMul_eq` and `Model.squareE`, and `psiAcc_succ` by unfolding. The `clmul_low` and `reduce` steps use `ac_rfl` and `reverse_net`.
5. **Axioms.** A probe over every theorem in the modules F to O, `Late`, `RingSwitch` and `RingSwitchImage` (122 theorems) found only `[propext, Classical.choice, Quot.sound]`. These modules contain no `sorry`, `admit`, `native_decide`, `bv_decide` or `unsafe`.
6. **Heartbeats.** Every raise is per declaration and has a reason comment. No raise is file-wide and no `#count_heartbeats` is left. Each raise is about 1.5x the defence's measure. I re-measured `partK` under `Elab.async false` and got 981,132, which is below 1M (the defence says 981,164).
7. **Hygiene.** No line is over 120 characters (counted in characters), there are no em or en dashes, and no comment contains a measurement. Every declaration is used. The findings below are copies of lemmas and comment nits.
8. **Budget.** The defence's facts match the proofs:
   - C needs `alignSize 256 ≤ ringSwitchP n`.
   - F needs `256 + 1024 ≤ ringSwitchP n` for `kb` and `256 + 1024 + 128` (1408) for `pw`.
   - K uses `ringSwitchP n = ringSwitchP 0 + alignSize (16 n)` with `l'.hi ≤ τ + ringSwitchP 0`.
   - G, H, I, J, L, M and N allocate nothing.

Build: `lean-slot.sh --timeout 3600 lake build Rv64mcFaithful.ProofF.RingSwitch2.RingSwitchImage`, `Build completed successfully (5946 jobs)`, rc 0.

## Non-blocking findings

- **N1. Copies of helper lemmas.** These copies keep the parallel modules (`Late`, `K`, `M`, which import `B`/`D`, not `F`) independent of `F`. They could be moved into `D.lean`, the common ancestor, or into `Shared/Lemmas/Store.lean`:
  - `Late.gne` is identical to `F.get_ne`.
  - `Late.blk_notW` is identical to `F.blk_notW`, and `Late.blk_notW'` generalises both.
  - `M.blk_disj` is identical to `F.blk_disj`.
  - `K.fresh'` is identical to `F.fresh_of'`, which generalises `Samp.fresh_of`.
  - `Late.shl4'` is identical to `MultilinearEvalE/Entry.shl4` and `IndexMle.shl4`.
- **N2. Defence drift from the frozen map.** `Defs.lean`'s map still describes "Twenty-seven parts" with field-kernel parts `H1 to H5` and `L1 to L7`. The code has one part H and one part L. No predicate is frozen at those labels, so no statement changed, but the defence says the parts follow "`Defs.lean`'s map" and should state this deviation.
- **N3. Comment nits.** H's module doc says `MulAt p b` and `MulEnd p b`, but the theorems use `q`. L says `PsiAt i b`, but the theorems use `k`. The stop counts in the raise comments are counted two ways: H's "fourteen stops" excludes the final stop at the cut (15 executor calls), while L's "seventeen stops" includes it.
- **N4. `partK`'s margin.** 981k is within 2% of the 1M ceiling. It is not over, but it would cross with a small toolchain or executor change. Split the two `|s| = 0` arms (`k_empty` is already a lemma) the next time the file is touched.
