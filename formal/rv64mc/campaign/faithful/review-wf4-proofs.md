# Review of wave F4's proof stage (`eq_kernel`, `EqKernelC` at the image)

- **Range:** cut freeze `877c9285ad` (the last commit touching `EqKernel/Cut.lean` and `EqKernel/Parts.lean`) to head `016d4bc145`, branch `formal/rv64mc-faithful-wf4`, worktree `leanVM-t9`.
- **Verdict:** merge after fixes. One blocking finding (B1); the rest is non-blocking.

## What was checked and holds

- **Build.** `lean-slot.sh ... lake build Rv64mcFaithful.ProofF.Multilinear.EqKernelImage`: rc 0, no warnings from the EqKernel files.
- **No statement drift.** `git diff 877c9285ad 016d4bc145` is empty on `EqKernel/Cut.lean`, `EqKernel/Parts.lean`, `EqKernel/Common.lean`, `Latch.lean`, `Ret.lean` and all of `Shared/`. `total` is `total_of_parts entry head tab spread inner latch ret`, with `Fx` built from `total`'s hypotheses (the three room facts from `752 ≤ need`, i.e. `0x220 + 208`).
- **The seg3 split.** `s3R` and `s3M` are plain definitions of the run's final registers and memory; `seg3_hd` takes only `he`, `F`, `hE`, `h60` and the branch fact `hc`, all of which `seg3` has, so it assumes nothing extra. `seg3` closes the `n ≠ 0` exit with `exact kH bO _ _ (seg3_hd ...)`, so the kernel checks that the executor's state is definitionally `s3R`/`s3M`; a wrong transcription would fail there. `entry` composes `seg1`, `seg2`, `seg3` and has the frozen `EntryGoal` type.
- **`total_image`'s hypotheses** are env facts only: `hae`, `hd`, `752 ≤ need`. `hd` checked: in `Rv64mc/GenF/Link/Verifier/Multilinear.lean`, `EqKernel.link.d_c8_d07a1b83.addr = 0xa0000348`, and the word at `0xa0000348` in `out/genF.elf` is `0x8888888888888888`, in the read-only load segment at `0xa0000000`. `GenF.Needs`' `Verifier.Multilinear.EqKernel` is `752`. Every callee comes from its image theorem (`capacity_overflow_image`, `AllocateFirstFit.total_image`, `memsetH_image`, `ScalerNew.total_image` at 208, `ScaledMul.total_image` at 112, `Deallocate.total_image` at 80, `sliceIndexFail_image`, `panic_fmt_image`, `halt_image`); `hDA` from `wf.d_ALLOCATOR`.
- **Axioms.** `#guard_msgs` pins `[propext, Classical.choice, Quot.sound]` on `entry`, `head`, `tab`, `spread`, `inner`, `latch`, `ret`, `total_of_parts`, `total`, `total_image`. No `sorry`, `native_decide`, `admit` or `unsafe` in the files.
- **Budget.** Every stop and allocation site matches the defence's charges: `capacity_overflow` by `not_room_ge` at `eqKernelP n`; the buffer's `halt` by `room_d` (`D ≤ eqKernelP n`); `Scaler::new` called at `τ + D` with `Hp`'s `hi ≤ τ + D`, its stop lifted by `room_tr` (table only where `8 ≤ k < n`, so `9 ≤ n`, the `if` of `eqKernelP`); the free at the table pass's end gives `LtAt`'s `hi ≤ τ + D` by `Canon.hi_le` (every live block ends by `τ + D`: `bO` by `Ob`, the rest by the entry's `hi ≤ τ`) or `hi_le_top`; the plain path by `hi_after`, drift 0; `RetGoal`'s `PostRel` at `eqKernelD n`. `tab` ignores `Stops` (`_`), as the defence says.
- **Hygiene.** No em or en dashes, no line over 120 characters (counted in characters), no measurements in comments, every heartbeat raise is per declaration with a reason comment, no file-wide raise, no `maxHeartbeats 0`.
- **Heartbeats re-measured** (`#count_heartbeats in` before every declaration, `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DElab.async=false`, through `lean-slot.sh`): `seg1` 241907, `seg2` 76984, `s3_ew` 696850, `seg3_a` 586909, `seg3_b` 188711, `seg3` 892436, `inner_e` 897973, `fr_e` 676680, all within 0.1% of the defence's table. Not in the table before: `head` 67647 (no raise, fine), `tab` 209353 (raise 320000, 1.53x, fine), `spread` 214950 (no raise: B1). Every declaration of `HeadKeep`, `TabKeep`, `SpreadKeep`, `InnerKeep`, `Latch`, `Ret` and `Common` is under 50000.

## Blocking

- **B1. `spread` is over the default heartbeat limit with no raise.** Measured 214950 under `Elab.async false`, the campaign's measuring mode. Compiling the unmodified `EqKernel/Spread.lean` with `-DElab.async=false` fails: `Spread.lean:133:2: (deterministic) timeout ... maximum number of heartbeats (200000)`, and the axiom pin then reports `sorryAx`. It passes only in the default async mode, where the proof's task is counted apart. So the file's success depends on the elaboration mode. Fix: `set_option maxHeartbeats 320000 in` on `spread` with a reason comment (the executor's run over the 177 instructions of the spread), and a row for it in the defence's table.

## Non-blocking

- **N1. Duplicate lemmas inside the wave**, from the parallel tracks:
  - `stepAt_len` (`InnerModel`), `stepAt_length` (`SpreadKeep`) and `TabK.stepAt_length'` (`Tab`): one statement, three copies.
  - `stepAt_succ` (`InnerModel`) and `TabK.stepAt_succ` (`TabKeep`); `stepAt_last` (`InnerModel`) and `TabK.stepAt_pow` (`TabKeep`): same statements.
  - `elist_keep` (`SpreadKeep`), `TabK.elist_keep` (`TabKeep`) and `elistAtH_keep` (`InnerKeep`): same statement, also `Keccak/Open/Keep.lean`'s `elistAtH_keep`. `elistAtH_frame` (`HeadKeep`) is the `FrameW` form of the same fact.
  - `TabK.ne_of_toNat` (`TabKeep`) duplicates `Rv64mc.Tactic.ne_of_toNat`, which `Entry` and `Inner` use.
  - `get_set_same` (`Head`) duplicates `MachineState.getMem_setMem_eq`, which `Entry` uses beside it.
  - `setMem_swap` (`Entry`) duplicates `Layout/FormLemmas.lean`'s `setMem_comm`; `clmulLow_comm` (`InnerModel`) is a third copy (also `MultilinearEvalK/Blocks`, `Keccak/Open/ModelC`).
- **N2. Duplicates of `Shared/` and core.** `Entry`'s `shl4` (`BitVec.ofNat 64 n <<< 4 = BitVec.ofNat 64 (16 * n)`) is `Shared.shl4_eq` (`Shared/Lemmas/Concat.lean`); its name also overloads the opened `Shared.shl4` (`Shared/Lemmas/Store.lean`, a different statement), so `rw [shl4]` resolves by overload. `Common`'s `ofNat_add_ofNat` is core's `BitVec.ofNat_add_ofNat`, as the brief notes.
- **N3. Dead lemma.** `elistAtH_update` (`InnerModel.lean:64`) is used nowhere (only `elistAtH_update2` is), and duplicates `Keccak/Open/Keep.lean`'s. It is also listed in `InnerModel`'s header. In the frozen `Cut.lean`, `tabT` is named only by `Parts.lean`'s doc comment; no proof uses it (see D2).
- **N4. `maxRecDepth 20000` raises without a reason comment:** `InnerB.lean:25`, `InnerC.lean:25`, `InnerC.lean:91`, `InnerD.lean:197` (`Inner.lean:29` and `InnerD.lean:83` sit under a heartbeat comment that gives no reason for the depth). The rest of the faithful tree puts a reason on each.

## Drift between the defence and the code

- **D1.** The stage line credits all seven parts to `45407912e6`, `3aefe77aca`, `11501de060`, `f30374f7e4`, `b709012442`. `head`, `tab`, `spread`, `latch` and `ret` landed in `5bda71267e`, `0419bfa26e`, `6998004caa`, `523c293f17`, `98042e0634` (with `1d487c2364`, `909c10b93a`).
- **D2.** M2 says "`def tabT` stays: `TabGoal`'s stop and the charges name it". `TabGoal` does not name it, and neither does any proof; only `Parts.lean`'s doc comment does. Either restate the reason, or leave `tabT` to the dedup pass (it is in the frozen file).
- **D3.** "Dead branches" and M8 say the proof uses only `n ≤ 58`; `head` uses `n ≤ 26` (`n_le`, from `Ob` and the image's heap top through `WindowsH`), as the `HeadGoal` paragraph says. The cut-stage text is historical, but the two paragraphs now disagree.
- **D4.** The heartbeat table's "Not measured: `Head`, `Tab`, `Spread`, ..." hides B1; add `head`, `tab` and `spread`.
