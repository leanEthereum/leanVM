# Review of wave W1 (track W, faithful image): statements in full, proofs one round

- **Reviewed:** worktree `leanVM-t10`, branch `formal/rv64mc-faithful-ww1`, head `929f3b5648`, against the defence `campaign/faithful/ww1-defence.md` and `WFcommon.md` at faithful `ab35483e6a`. The merges (`7bf3c69bbc`, the merge part of `929f3b5648`) were skipped. I edited nothing in the worktree. It was clean at `929f3b5648` while every check below ran. At the end of the review someone else had started a merge of `28cd9928ac` there (`MERGE_HEAD` set, 212 paths staged, `Whir/Repr.lean` modified and unstaged): that is not mine and not reviewed here.
- **Verdict in one line:** five of the six statements stand as frozen; `DeriveConfigC` (through `WhirConfigAtH`) needs one statement change before `verify_stacked_opening` can use it (S1). The proofs can merge after one small fix to `SubspaceRoots.total_image`'s stack bound (P1); `Inner.inner`'s heartbeats are noted (P2).
- **Scratch files** (all under `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/ww1/`): `Ax.lean` (axioms, types), `Elf.lean` (data against the ELF), `CexCfg.lean` (S1's witnesses), `Need.lean` (P1 and its fix), `InnerHB.lean` (P2), `Frame.lean` (S3's lemma), `genF.dis` (disassembly of `out/genF.elf`), `rodata.bin`. Each Lean file was checked with `lake env lean` from the worktree through `lean-slot.sh` (`LEAN_SLOTS=12 LEAN_SLOT_MIN_FREE=40 LEAN_SLOT_NOSCOPE=1`, under `timeout`); no build ran in the worktree.

## Findings

| id | severity | where | summary |
| --- | --- | --- | --- |
| S1 | **major** | `Whir/Repr.lean` `WhirConfigAtH` (so `DeriveConfigC`'s post) | The `queries` slice has no alignment and no window fact; `verify_stacked_opening` loads `config.queries[level]` with `ld` and cannot prove that load. Kernel-checked witnesses. |
| P1 | **major** | `Whir/SubspaceRootsImage.lean` `total_image` | Its stack bound `0x1d0 + 224 + needC ≤ need` needs 704 bytes with `memcpy` at its image need (16); the generated need is 688. The theorem cannot be applied at `GenF.Needs.Verifier.Whir.SubspaceRoots`. A two-token fix is kernel-checked. |
| P2 | noted (rule) | `Whir/SubspaceRoots/Inner.lean` `inner` | Measured 1,676,586 heartbeats (limit 2.6M), over the 1M rule; the defence's figure reproduces. Not a soundness matter; the lead decides whether to cut it before the merge. |
| S2 | nit | `LanesPre`, `FoldPre` | Pointer conditions on a possibly empty slice (alignment, apartness), against the letter of the empty-buffer rule; unreachable at the call sites. |
| S3 | nit | `QueriesPost` | Sponge-only post: `verify_whir` needs a Model lemma that `sampleQueriesRust` changes only the sponge, which nobody ships. |
| S4 | nit | `Whir/Repr.lean` | `ApartH` duplicates `Shared.Apart`; `ProtH` is a second notion beside `Shared.OffFree` with no bridge lemma. |
| S5 | nit | `contracts/whir.py` | `DeriveConfigC`'s Python post checks the slice against the whole `.rodata`, not the window the Lean theorem guarantees; no mutation touches an error arm. |
| P3 | nit | `Whir/SubspaceRoots/*`, `Whir/FoldRow/Body.lean` | `maxRecDepth 8192` twelve times with no reason; two executor runs of 260 and 370 instructions. |
| P4 | nit | closure | `Mem/Closure` and `Transcript/DuplexImage` are not built in this worktree, so the closure with `memcpy_image`, `memmove_image`, `duplex_image` was checked by type only. |
| D1 | nit | defence | Section 3.6 precedes 3.5; "Not done" still promises the `Inner.inner` cut. |

No critical finding: no statement is false, and no proof is unsound.

### S1 (major). `WhirConfigAtH` gives the `queries` slice neither alignment nor a window

`WhirConfigAtH` says of the slice pointer `q` only `env.staticLo ≤ q`, `q + 8 len ≤ env.staticHi` and the words. `verify_stacked_opening` reads `config.queries[level]` with a doubleword load through that pointer:

```
80006140: ld a0, 0xe8(sp)      # level
80006144: slli a0, a0, 0x3
80006148: ld a1, 0x98(sp)      # config.queries.ptr
8000614c: add a0, a1, a0
80006150: ld a3, 0x0(a0)       # queries[level], then sample_queries' count
```

A load needs `inWindow` and, at width 8, an 8-aligned address (`memOk`, `memOkSp1`'s `alignedFor`). Neither follows from the post:

- **Alignment.** Nothing bounds `q % 8`. `WindowsH.data_ok` gives alignment only for addresses in `env.data`, and the post does not say the slice's words are `env.data` entries.
- **Window.** `[staticLo, staticHi)` is not a window: `EnvH.layout` gives only `alloc.top ≤ staticLo`, and with the image's allocator `[0x78000000, 0xa0000000)` lies in no window. `DeriveConfig.total_image`'s own hypothesis bounds `staticLo` from above, not below. This is the "`KeptH` is not a window" rule and the alignment rule, applied to a representation a post returns.

Kernel-checked (`CexCfg.lean`, axioms `[propext, Classical.choice, Quot.sound]`): on an `EnvH` over `AllocEnv.image`, `cfg_unaligned` gives a memory with `WhirConfigAtH envC m a ⟨[], [], [230]⟩ []` whose slice pointer is `0xa0000bb9`, and `cfg_nowindow` one whose pointer is `0x90000000` with `inWindow q 8 = false`. These are not counterexamples to `DeriveConfigC` (which is proved); they show the post admits states in which the consumer's load faults, so W4 cannot discharge the load from the contract. The config is produced inside `verify_stacked_opening` (call at `0x80005828`), so no caller `Pre` can supply the missing facts.

**Fix** (a frozen statement changes: one more statement round, for this definition only). Add to `WhirConfigAtH`: `q.toNat % 8 = 0` and a window fact, for example `inWindow q (8 * c.queries.length) = true` or `0xa0000000 ≤ q.toNat`. Both are provable: I checked the ELF, where all 60 table entries point to 8-aligned slices inside `[0xa0000bb8, 0xa0001928)` (46 distinct). `entryOk` needs one more conjunct (`ptr.toNat % 8 = 0`; the window follows from `0xa0000bb8 ≤ ptr`), and `DeriveConfig/Exit.lean` passes it on. `contracts/whir.py`'s post gains the same two checks. A stronger form that needs no window arithmetic: state the slice as static data, `∀ k (h : k < c.queries.length), (q + BitVec.ofNat 64 (8 * k), BitVec.ofNat 64 c.queries[k]) ∈ env.data`. `WindowsH.data_ok` then gives the window and the alignment of every word, `env.static_data` gives the words in every later state with `env.Static` (so the static-range conjuncts and the keep argument go away), and `entryOk_all` with `hdata` already proves it.

### P1 (major). `SubspaceRoots.total_image` does not reach the generated stack need

`total_image` asks `hnC : 0x1d0 + 224 + needC ≤ need`, because it takes `grow_one` at `224 + needC`. `Mem.Closure.memcpy_image` needs `16 ≤ needC`, so the least `need` is `464 + 224 + 16 = 704`. `GenF.Needs.Verifier.Whir.SubspaceRoots` is 688, and `WFcommon.md` section 2 asks the image theorem at every `need` at least the generated one. A caller that budgets its frame from `GenF.Needs` (both callers, `verify_stacked_opening` and `GluedWeight::evaluate`) cannot apply the theorem at 688. `alloc_image_m` gives `grow_one` at every `need` with `144 + needM ≤ need` and `224 ≤ need`, so the overcharge is only in the instantiation; `DeriveConfig.total_image` already uses the right form (`208 + max 224 (144 + needG)`).

Kernel-checked (`Need.lean`): `¬ (0x1d0 + 224 + 16 ≤ GenF.Needs.Verifier.Whir.SubspaceRoots)` by `decide`; and `total_image'` with `hnC : 0x1d0 + max 224 (144 + needC) ≤ need` and `hg (max 224 (144 + needC))` in place of `hg (224 + needC)`, the rest of the proof unchanged, which then holds at `GenF.Needs.Verifier.Whir.SubspaceRoots` for `needM = needC = 16`. No contract changes. The other five image theorems reach their generated needs (`SubspaceAt`: `0xc0 + 160 = 352 ≤ 416`; `DeriveConfig`: `208 + 224 = 432`; the rest are stated at `GenF.Needs`).

### P2 (noted). `SubspaceRoots.Inner.inner` over the 1M rule

`#count_heartbeats in` on a scratch copy (`InnerHB.lean`, `Elab.async false`): `Used 1676586 heartbeats`, against the defence's 1,677,389. The limit (2.6M) is about 1.55 times the use and has its reason beside it. `WFcommon.md` section 6 says to cut such a declaration smaller, and the defence's "Not done" says the cut was requested and did not happen. The proof is one theorem of about 100 lines with six executor stretches per word, so a cut after the third stretch (the inlined `clmul` reduction, before the square) is the natural one. It changes no statement. Either cut it in the close-out or record it in `status.md` as an accepted exception.

### S2 (nit). Pointer conditions on an empty slice

The empty-buffer rule puts every alignment, non-null or window condition on a slice's pointer inside the nonempty case. Two `Pre`s do not:

- `LanesPre`: `WordsH` asks `a2 % 8 = 0` for `row = []` (its `ReadOk` and `ProtH` are trivial at length 0), and `ApartH` constrains `a2` against the slot.
- `FoldPre`: `a2 % 8 = 0` and `OffBlocksH own a2 0` for `rs = []`.

The code reads neither pointer in the empty case (`lanes_of`: `beq s1, zero` before both loops; `fold_row`: `beq a3, zero` at entry), so the nonempty-case form is provable. It is not blocking: at the two call sites a row has `2^fold ≥ 16` words (after `merkle`'s length check) and `rounds` at least 4 entries, so W4 can show the alignment from a nonempty block. If the statements are reopened for another reason, wrap these conjuncts in `row = [] ∨ …`; otherwise record in `status.md` that W4 must carry `row ≠ []` and `rs ≠ []` to those calls.

### S3 (nit). `QueriesPost` restates only the sponge

`QueriesPost`'s `some` arm gives `SpongeAt m' (spongeAddr regs) t'.sponge`, and the frame keeps the transcript's other 32 bytes. To rebuild `TranscriptAtH … t'` for the next transcript call, `verify_whir` also needs the Model fact that `(sampleQueriesRust bl n).run t = some (qs, t')` changes only the sponge (`t' = { t with sponge := t'.sponge }`). `TM.sample` has that form, so the lemma is true, but only private `sampleQueriesLoop_sim`/`_comp` exist in `Model/Whir.lean`. The memory half is announced (`TranscriptAtH.of_sponge`, `Shared/Lemmas/Transcript.lean`). I proved it in scratch (`Frame.lean`, `sampleQueries_frame`, 25 lines, axioms `[propext, Quot.sound]`): ship it with W1 or list it for W4, in a faithful module (not in `Model/`). The `none` arm says nothing of the sponge, as T2's `Err` posts; every caller propagates the `Err`.

### S4 (nit). Duplicated notions in `Whir/Repr.lean`

`ApartH` is definitionally `Spec.Transcript.Apart`, which `Shared` exports. `ProtH` (byte-wise, with the callee's stack excluded) is a second notion beside `Shared.OffFree` (one containing block): W4 will hold `OffFree` facts from T2's contracts and need `ProtH` for W1's. At the move to `Shared/Repr/Whir.lean`, drop `ApartH` and add `ProtH.of_offFree` (from `OffFree`, `a + n < 2^64` and the range outside the callee's stack).

### S5 (nit). Fuzz coverage

`contracts/whir.py` covers each Lean conjunct I compared (`SlotH`, `WordsH`, `ProtH`, `ReadOk`, `DstOk`, `ApartH`, `OffBlocksH`, `SubspaceAtH`'s headers and blocks in use, `SpongeAt`, the `Vec` headers, the tags, the Model values, `P`). Two gaps: `DeriveConfigC.post` checks the slice against `[0xa0000000, 0xa0002008)`, not the window `[0xa0000bb8, 0xa0001928)` the theorem's hypotheses guarantee (the Lean post must hold for the least such `env`); and no mutation touches an error arm (the K2 rule asks a `Pre`, a stop and an error cut). I re-ran the random-state fuzz: `fuzz_whir.py` with the defence's seeds gives the committed summaries for `lanes` (941), `at` (942), `roots` (943), `config` (944) and `foldrow` (946), each `3000 cases, 0 failures` with the same halt and return counts. `queries 3000 948` did not finish inside my 500 s limit and was killed, so it is not re-checked. I did not re-run `capture.py` or `model_whir.py`.

### P3, P4, D1 (nits)

- **P3.** `set_option maxRecDepth 8192 in` appears twelve times in `SubspaceRoots/{Grow,Tail,Push,Fill,Fin,Inner}.lean` with no reason beside it (`FoldRow/Exit` split a theorem instead). `FoldRow/Body.lean`'s `body` and `body2` are single runs of 370 and 260 instructions, above the 100 to 150 guidance; their measured uses (680k, 802k) are under 1M and the limits (1.05M, 1.2M) are about 1.5 times the use, with reasons beside them. Every `maxHeartbeats` raise has its reason on the line or the line above; no measurement sits in a comment.
- **P4.** In this worktree `Rv64mcFaithful/ProofF/Mem/Closure.olean` and `Transcript/DuplexImage.olean` are not built, so I checked the closure only for `SubspaceAt` (with `Field.Clmul.total_image`, in `Ax.lean`). The other three match by type: `Shared.MemcpyGH`/`MemmoveGH env (liftProg GenF.fns) GenF.Idx.Memcpy/Memmove need` for `16 ≤ need`, and `Shared.DuplexC … GenF.Idx.Verifier.Transcript.Sponge.Duplex need` for `880 ≤ need`, where `GenF.Needs.Verifier.Transcript.Sponge.Duplex = 880` (by `decide`). The lead's full build at merge closes them.
- **D1.** The defence numbers `fold_row` 3.6 before `subspace_roots` 3.5, and "Not done" still says the `Inner.inner` cut is requested; correct both in the close-out.

## Verdict per statement

| statement | faithful to the Rust, the Model and the disassembly | rules | verdict |
| --- | --- | --- | --- |
| `LanesOfC` | Yes. `a1` is `level` by value (`beq a1, zero` at `800049b8`), `a2`, `a3` the row; level 0 reverses with a zero high limb, deeper levels pair words; no overflow check on the pair path, sound because `ReadOk` bounds the row. Both loops are guarded by `beq s1, zero`. | All but S2. | **Stands.** |
| `SubspaceAtC` | Yes. Capacity `roots.len`, length `min(roots.len, inverses.len)` as the Model's zip; the loop is entered only when the minimum is not zero; `grow_one` unreachable. | All. The 48-byte header is never empty; buffers are blocks in use. | **Stands.** |
| `SubspaceRootsC` | Yes. `none => False` is right: the theorem is proved for every `a1` with only `SlotH`, so the Model never fails where the code returns. `rootsP` is satisfiable at every `log_n` the verifier uses. | All. | **Stands.** |
| `DeriveConfigC` | Yes for the value: `a1 = log_n`, `a2 = log_inv_rate`, `Err`'s tag `2^64 - 1` before any allocation, the table at `0xa0001928` indexed as the Model's; `Ok`'s tag is excluded by `cap < 2^61`. | Fails alignment and window for the returned slice (S1). | **Change `WhirConfigAtH` (S1), then one more statement round for it.** |
| `SampleQueriesC` | Yes. The compiled test is `a2 & (a2 - 1) == 0` (`8001e670` to `8001e678`), which passes 0, so `a2 ≠ 0` is needed; a shift of 1 is never 0 at the sites. The sponge is stored through at `8001e77c` and by `duplex`, so `DstOk` is needed, as approved. De Bruijn multiplier at `0xa00003d0`, table at `0xa0000643`. | All. S3 for chaining. | **Stands.** |
| `FoldRowC` | Yes. Two-sided (`∃ v`), `Fail` the Model's `none`, which is exactly `assert_eq!(values.len(), 1)`; the header is only read; the buffer is freed when `cap ≠ 0`; rounds are read only when `half ≠ 0`. `own.Nodup` holds by `PVecAtH.nodup` (at most one block), so the consuming rule is met without a conjunct. | All but S2. | **Stands.** |

Rules checked for each: two-sided posts; `DstOk` or ownership on written regions (slots are `SlotH`, in the caller's frame above the allocator's static; the sponge has `DstOk`; `fold_row`'s buffer is owned); alignment of doubleword reads; `ProtH` excludes the allocator's static and free holes; bottom-tested loops; chainable posts; window facts for every loaded region; no Rust-only `Fail`; consuming contracts; capacity pinning (no returned `Vec` is pushed to later); Python conjunct coverage.

## Proofs

- **Build state.** `lake build --no-build` of the six `…Image` modules: `All targets up-to-date`, so the committed sources are the ones built, and every `#guard_msgs in #print axioms` passed.
- **Axioms.** `#print axioms` of the six `total_image` theorems: `[propext, Classical.choice, Quot.sound]` each (`Ax.lean`). No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`, `unsafe`, `opaque` or `extern` in `Whir/`. Pins are present on all six `total` and all six `total_image` theorems.
- **Hypotheses** (printed types, `Ax.lean`): `LanesOf`: `hae`. `FoldRow`: `hae`, the word at `0xa0000348`. `SubspaceAt`: `hae`, `Shared.Contracts.ClmulC`. `SampleQueries`: `hae`, the word at `0xa00003d0`, `htab`, `Shared.DuplexC`. `DeriveConfig`: `hae`, `hdata`, the static window, `Shared.MemcpyGH`. `SubspaceRoots`: `hae`, the word at `0xa0000348`, `Shared.MemmoveGH`, `Shared.MemcpyGH`. Only environment facts and the four `Shared` statements. `Shared/`, `CoreH/`, `Heap/`, `Model/` and `GenF/Layouts.lean` do not differ between this head and faithful `ab35483e6a`, where the four have image theorems (`Field.Clmul.total_image`, `Mem.Closure.memcpy_image`, `memmove_image`, `Transcript.Duplex.duplex_image`).
- **Data words against `out/genF.elf`.** `0xa00003d0 = 0x0218a392cd3d5dbf` and `0xa0000348 = 0x8888888888888888`: match. `htab`'s nine words at `0xa0000640 + 8k`: all nine match. Word 8 equals word 0 because the 64-byte table sits three times in a row (`0xa0000603`, `0xa0000643`, `0xa0000683`), so the bytes on both sides of the middle copy repeat. `DeriveConfig.data`: `data.all inElf = true` by `decide +kernel` against the ELF's words of `[0xa0000bb8, 0xa0001ce8)` (`Elf.lean`), every address 8-aligned; independently the ELF's 60 entries equal `WHIR_QUERIES` in `whir.rs`, with 46 distinct slices spanning exactly `[0xa0000bb8, 0xa0001928)`, the window of `hlo`, `hhi`. Track E's environment must contain that window and those words; with S1's fix it must also place the static data in the stack window.
- **Call sites.** The ELF's calls match the defence: `derive_config` `80005828`; `subspace_roots` `80005998`, `80011464`; `sample_queries` `80006164`, `80007130`; `Subspace::at` `80006370`, `80007218`, `800116a0`; `lanes_of` `80006428`, `800071e4`; `fold_row` `80006440`, `800071fc`. `lanes_of`'s slot (`sp + 0x2c0`) is the header `fold_row` takes, so the two posts chain.
- **Verdict on the proofs: merge after P1** (a hypothesis of one image theorem, no contract touched). P2 needs the lead's decision. S1's fix touches `DeriveConfig/{Table,Exit}.lean` and the definition, and is a statement change, so it gets its own short statement round; the other five proofs are unaffected by it.

## Round 2 (commit `0ca94a3e35`)

Read-only; the worktree was clean at `0ca94a3e35` before and after. `lake build --no-build` of the six image modules and `Whir.SampleQueriesFrame`: `All targets up-to-date`. No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide` or `implemented_by` in `Whir/`. Scratch check: `ww1/R2.lean`.

### (1) S1, the statement change: accepted

- **The statement.** `WhirConfigAtH`'s last conjunct is `∀ k (h : k < c.queries.length), (m.getMem (a + ofNat (queries + SliceE.ptr)) + ofNat (8 * k), ofNat c.queries[k]) ∈ env.data`; the static-range conjuncts and the memory words are gone.
- **It gives the `ld` at `0x80006150` what it needs.** Kernel-checked (`queries_ld` in `R2.lean`, axioms `[propext]`): from `WhirConfigAtH env m a c bs`, `WindowsH env top M` and `env.Static M` for any later state `M`, and `k < c.queries.length`, the address `x = ptr + 8 k` has `inWindow x 8 = true`, `x % 8 = 0` and `M.getMem x = ofNat c.queries[k]`. The window and alignment come from `WindowsH.data_ok`, the value from `env.static_data`, so no frame argument is needed for the slice. W4 still has to show `level < c.queries.length` (the Model's `queries.length = folds.length`) and keep the pointer word in the caller's frame, both ordinary.
- **Hypotheses.** `DeriveConfig.total_image` now takes `hae`, `hdata : ∀ q ∈ DeriveConfig.data, q ∈ env.data`, `Shared.MemcpyGH` and the stack bound; `hlo` and `hhi` are dropped. Only environment facts and a `Shared` statement. Axioms `[propext, Classical.choice, Quot.sound]`.
- **Python.** `DeriveConfigC.post` checks `qp % 8 == 0` and `[qp, qp + 8 ql) ⊆ [0xa0000bb8, 0xa0001928)`, beside the words. It does not test `env.data` membership literally, but the words, the alignment and the window are what membership means on this image.

### (2) The rest

| id | state | check |
| --- | --- | --- |
| P1 | fixed | `hnC : 0x1d0 + max 224 (144 + needC) ≤ need`, and the committed `example` applies `total_image` at `GenF.Needs.Verifier.Whir.SubspaceRoots` with both callees at 16; it is in the built module. |
| P2 | fixed | `Inner.inner`'s limit is now 400,000 and the module builds, so it is under 1M; I did not re-measure the 254k. `SubspaceRoots/Code.lean` has `rev_code`, `clmulLow_code`, `step_code`, proved (`step_code` and `inner` print the three standard axioms); `step_code`'s limit is 800,000 with its reason. |
| S2 | fixed | `LanesPre`: `row = [] ∨ WordsH … ∧ Apart …`. `FoldPre`: `rs = [] ∨ a2 % 8 = 0 ∧ OffBlocksH …`; `RoundsAt`, `ReadOk`, `ProtH` stay outside the guard and are trivial at length 0. The Python `pre`s return early at `n == 0` in the same places. |
| S3 | fixed | `Whir/SampleQueriesFrame.lean`: `sampleQueries_frame : (sampleQueriesRust bl count).run t = some (qs, t') → SpongeOnly t t'`, pinned to `[propext, Quot.sound]`. |
| S4 | fixed | `ApartH` is removed in favour of `Spec.Transcript.Apart`; `ProtH.of_offFree` is proved in `Whir/Repr.lean`, from `OffFree`, no wrap, the live blocks in the heap, and the range outside the callee's stack. |
| S5 | fixed | Mutation `config-err-tag`: `3000 cases, 2477 failures` (`run_fuzz_whir_mutation_config-err-tag_974.log`). Re-runs committed with 0 failures: `config` 971, `lanes` 972, `foldrow` 973, capture 975 (72 runs, 21,960 calls, Pre 0, other 0). I read the logs and did not re-run them. |
| P3 | fixed | Three `maxRecDepth 8192` remain (`Push.lean:82`, `Fill.lean:51`, `Inner.lean:29`), each with a reason on its line. |

All six `total_image` theorems still print `[propext, Classical.choice, Quot.sound]`.

**W1 can merge.**
