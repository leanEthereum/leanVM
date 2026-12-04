# Review: wave F5 proofs, `multilinear_eval::<E>` (`MultilinearEvalEC` at the image)

- **Scope:** `formal/rv64mc-faithful-wf5`, `020341775e..7a0c6fd938` (the parts Ret, Latch, Fin, Entry, Head, Tab, Spread, Inner, `total`, `total_image`), the J1 change to `Shared/Contracts/Multilinear.lean` (`f64191d18c..020341775e`), and `wf5-defence.md`.
- **Verdict:** merge after fixes. No defect in the proofs or the statements; the one blocking item is the defence and the status row, which still describe the work as unfinished.

## Checks

1. **Statement drift: none.** `git diff 020341775e HEAD` touches no file under `Shared/`, nor `MultilinearEvalE/Cut.lean` or `Parts.lean`. The parts close the frozen goals (`total_of_parts entry head tab spread inner latch fin ret`), and `total` gives `MultilinearEvalEC env p i need` at `816 ≤ need`, the same as `GenF.Needs.Verifier.Multilinear.MultilinearEvalE`. The J1 change (`MultilinearEvalEPost` gains `multilinearEvalRust mle pt = none → ErrWordOk m' (regs .x10 + ResultE.Err.f0)`) has the policy form that `NextScalarC`, `MerkleC` and `SumcheckC` use, and `RetAt` carries the same implication. It merges cleanly into `formal/rv64mc-faithful`: since the merge base, faithful has not touched `Shared/Contracts/Multilinear.lean`, and its edit to `Shared/Repr/Result.lean` is docstring only.
2. **`total_image`'s hypotheses: env only.** `hae`, `hd` and `hn` are the only ones. `hd` matches the ELF: `out/genF.elf`'s `.rodata` starts at `0xa0000000` (file offset `0x2e000`), and the word at `0xa0000348` is `0x8888888888888888`. No `.rela.rodata` entry targets that word (the `R_RISCV_PCREL_HI20` relocations that name it are in `.text`, referencing `.LCPI*`). Link gives `d_c8_d07a1b83.addr = 0xa0000348`. Every callee contract comes from a proved image theorem: `AllocateFirstFit.total_image`, `ScalerNew.total_image env hae le_rfl`, `Field.ScaledMul.total_image`, `Deallocate.total_image`, `Runtime.Panics.panicBoundsCheck_image` and `Alloc.Halt.halt_image`. The same `hd` hypothesis appears in `Dot`, `IndexMle`, `MultilinearEvalK`, `PolyEval`, `EqEval`, `EqAboveImage` and `SubspaceRoots`.
3. **Axioms.** The `#guard_msgs` pins of `entry`, `head`, `tab`, `spread`, `inner`, `latch`, `fin`, `ret`, `total` and `total_image` each give `[propext, Classical.choice, Quot.sound]`. No `sorry`, `native_decide`, `admit` or `unsafe` appears in the new files. Build: `lean-slot.sh --timeout 3600 lake build Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalEImage`, rc 0, with no warning from a `MultilinearEvalE` module. The oleans were already current, so lake replayed them and rebuilt nothing.
4. **Heartbeats.** Every raise is per declaration (`set_option ... in`), and none is file-wide. Each raise against its commit's measurement (`#count_heartbeats`, `Elab.async false`): `seg1` 530000 / 350553, `head` 390000 / 257316, `spread` 360000 / 238170, `inner` 780000 / 515641, `inner_s3` 650000 / 429263. Every ratio is 1.51 to 1.52, and none is near 1M. No `#count_heartbeats` is left. The measurements are in the commit messages, not in the comments. Not re-measured: the brief allows only the one `lake build`, and a re-measure needs a separate `lake env lean` probe.
5. **Hygiene.** No em or en dashes and no dead declarations: every declaration in the new files is used, including `Entry.heap`, `Entry.sizes` and `Entry.slot_apart`. Findings are under non-blocking.
6. **Budget table: it matches the proofs.**
   - The entry's `halt` stop uses `alloc_site_err` and `galloc_none_not_room`, then unfolds `multilinearEvalEP` (`Entry.lean` 266 to 272). Its success case uses `alloc_site`.
   - The head's `Scaler::new` stop uses `room_tr` (`Head.lean` 98, used at 304), which is exactly the table's inequality over `multilinearEvalEP`'s definition. The plain arm uses `ExtendClaims.hi_after` (320).
   - The table's free uses `free_contract` (`Tab.lean` 514) with `Canon.hi_le`, `Canon.stop_le_hi` and `hi_le_top` (591 to 595).
   - The result's free uses `free_contract` (`Fin.lean` 111).
   - The spread and the inner loop call nothing and keep `Hp` by the frame.

## Blocking

- **B1. `wf5-defence.md` and `status.md` are stale.** This is drift between the defence and the code.
  - The defence's "Not done" still lists `InnerGoal`, `total` and `total_image`, and its continuation note still says "Open: `InnerGoal`, `total`, `total_image`".
  - The defence does not describe `Inner.lean`, `InnerS1.lean` to `InnerS3.lean`, `InnerClose.lean`, `InnerTac.lean`, `MultilinearEvalE.lean` or `MultilinearEvalEImage.lean`. It gives no build or axiom evidence for them and no heartbeat figures for the inner stages (those are only in `8fb617ce8d`'s message).
  - `status.md`'s row still reads "parts 7/8 ... Inner, `total`, `total_image` open". It should read image, `Multilinear.MultilinearEvalE.total_image`, env (`hae`; class mask at `0xa0000348`; `816 ≤ need`), and the commit.
  - Fix: update both, with the inner stages' design, their evidence, and the final hypotheses of `total_image`.

## Non-blocking

- **N1. Lines over 120 characters (7):**
  - `Common.lean:167` (`foldl_length`'s signature).
  - `Entry.lean:508`, `521`, `547`, `598`, `606`.
  - `Latch.lean:87`: the `#guard_msgs` info line. Wrap it with `(whitespace := lax)`, as `MultilinearEvalEImage.lean` does.
- **N2. `maxRecDepth 20000` raises have no reason comment.** `inner_s1` and `inner_s2` have no comment at all. On `inner` and `inner_s3`, the comment covers only the heartbeats.
- **N3. The defence's J2 split points do not match the implementation.** J2 says the inner loop is cut at 380, 530, 610, 700 and 823, with no stretch over 150 instructions. The proof uses four stages cut at 485, 666 and 839: 333 to 485, 485 to 666, 666 to 839 and 839 to 947, so three stretches are over 150. The proof is fine; the defence (and the map's "Internal stretches") should say what was done.
- **N4. Local duplicates of generic lemmas.**
  - `Common.ofNat_add_ofNat` is `(BitVec.ofNat_add _ _).symm` from core. It is also copied in `Keccak/Open/Common.lean` and `Rv64mc/Proof/Bytecode/IsValidEncodingB.lean`.
  - `Keep.get_set_same` is a one-line `simp`.
  - `Common.foldl_length` is also a private lemma in `Model/Complete/B6.lean`.
  - `Keccak/Open/Common` is not importable here because of its `Ctx` and offsets. The `in_side`, `cz_name`, `rev_name` and `rv_rev` macros in `InnerTac.lean` copy `Keccak/Open/PInner.lean`'s with this frame's names, which is justified because they read local hypothesis names. `row_c0`, `row_c1`, `clZ*`, `reverse_net` and `classMask_*` are imported, not copied.
- **N5. `total_image`'s docstring has no final period** ("(`GenF.Needs`' 816)").
- **N6. Follow-up on faithful, outside this diff.**
  - `Keccak/VerifyKeccak/Parts.lean` keeps a `Pending.MultilinearEvalEC` described as "verbatim" from `f671125ee2`. After J1 it is weaker than the shared contract: the shared post implies the pending one, so the integration needs a short adapter, and the comment's "verbatim" goes stale.
  - `VerifyKeccakImage.lean` still takes `hMl` as a hypothesis, which this `total_image` can now discharge through that adapter.
  - `Whir/StackedOpening/Parts.lean` takes the shared contract as a field and does not destructure the post, so J1 does not break it.
- **N7. Commit shape.** Per the coarse-commits practice, fold `7a0c6fd938` (the switch away from the `InnerGoal` hypothesis) into `8daa3e99c8`, and fold the doc commits `c4b5f7c127` and `ddfbeed332` into the merge.
