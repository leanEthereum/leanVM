# Review of wave F2 (rv64mc faithful image): `K::inv`, `E::sum<Chain>`, `Scaled::mul`, `multilinear_eval<K>`, `Scaler::new`

Scope: `b114ffb6a..d96fc00ea` plus the contract commit `0402fd1e6`, read through `git show` at `d96fc00ea`. Nothing in the worktree was edited or built. Round 1.

## Verdict

**Not clean: one major finding (R1-1), on the frozen shared contract `ESumChainC`.** It is a usability defect at the contract's only call site, not a soundness one, and the fix is small. Everything else is sound and as the defence claims, with nits. No critical finding.

## What was checked, and how

- **Build state.** The worktree's HEAD is `d96fc00ea` and its `Rv64mc`/`Rv64mcFaithful` trees match it. `lake build --no-build` returns rc 0 for `ScalerNewImage`, `ESumChain`, `KInv`, `ScaledMul`, `MultilinearEvalK` and `Shared.Lemmas.Free`, so the committed sources are the ones that built, `#guard_msgs` pins included.
- **Axioms and statements.** A scratch file outside the worktree (`scratchpad/review/wf2/Chk.lean`, run with `lake env lean`) printed all five `total_image` types and their axioms: `[propext, Classical.choice, Quot.sound]` for each.
- **Trust scan of the diff.** No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`. One `decide +kernel` (`reverse_zero`), which is fine. `ScaledMul`'s local `dead_close` elaborator only applies a lemma, so the kernel checks its result.
- **Machine code.** `out/genF.elf` disassembled for all five functions, `halt`, the `from_iter` that feeds `E::sum<Chain>`, and every call site of the five (found by resolving `auipc`/`jalr` pairs).
- **T's statements** on `formal/rv64mc-faithful-wt1` at `9d6564b5a`.
- **Fuzz logs**: last lines of all thirteen match the defence's numbers.

## Findings

### R1-1 (major) `IntoIterEAtH` cannot be established for an empty `Vec` of capacity 0, which the only call site passes

- **Where:** `Shared/Contracts/Field.lean`, `IntoIterEAtH` (`buf ≠ 0` and `ptr.toNat % 8 = 0`, both unconditional).
- **Issue:** The one caller is `verify_bus_balance` (`bus.rs:237`, call at `0x8001c64c`). On the count side `bus_layout(&[], …)` gives an empty `framework`, so `framework_selectors` is an empty `Vec<E>` of capacity 0. It is built by the out-of-line `from_iter` at `0x8002b5bc` (track B, wave 2, `todo`), which writes `cap = 0`, `ptr = 8`, `len = 0` (`li s3, 0x8` at `0x8002b690`). The shared `EVecAtH` says nothing of the pointer when the capacity is 0, so a `from_iter` contract whose post is `EVecAtH` leaves B unable to prove `buf ≠ 0` or `ptr % 8 = 0`.
- **Evidence:** kernel-checked in `scratchpad/review/wf2/Chk2.lean` (rc 0): `EVecAtH M a [] []` holds with all three header words `0`, and `¬ IntoIterEAtH M a es bs` whenever the word at `a` is `0`. The fixtures pass `Pre` only because the real pointer is 8.
- **Precedent:** this is the F1 review's R1-1 (`ESliceH` and empty-slice alignment) again.
- **Why the proof does not need it:** with `es = []` nothing is read (`ptr = end`, the loop is skipped), and with `cap = 0` nothing is freed. `buf = 0` with `cap = 0` behaves as `None`, with the same sum and the same blocks.
- **Fix (either):**
  1. Relax `IntoIterEAtH` to ask alignment only where there is an element (`es = [] ∨ ptr.toNat % 8 = 0`), and ship a lemma taking the header B writes from an `EVecAtH` to `∃ xs, OptIntoIterEAtH … xs bs ∧ xs.getD [] = es` (case `buf = 0` gives `none`).
  2. Keep the statement and record in `waves.md` 2.3 that B's `from_iter` contract must pin the dangling pointer (nonzero, 8-aligned) beyond `EVecAtH`.
  Option 1 is safer, since the contract is frozen and B has not started consuming it.

### R1-2 (nit) `Scaler::new`'s image theorem takes `HaltH`, which is already proved in this tree

- **Where:** `Multilinear/ScalerNewImage.lean`, `total_image`'s `hH`; `status.md` row 53 (`open`: `env, MemsetH, HaltH`); the defence calls both "T's".
- **Evidence:** `Alloc.Halt.halt_image (env) : HaltH env (liftProg GenF.fns) GenF.Idx.VerifierRv64.Halt` exists at `d96fc00ea`, and `status.md` row 126 has it `closed`. `ESumChain.lean` already imports the `Alloc` area, so there is no cycle.
- **Fix:** discharge `hH` with `Alloc.Halt.halt_image env`; `open` becomes `env, MemsetH`.

### R1-3 (nit) Defence drift on `ChainHdr`

- The defence says the `Chain` is "read after the first free: it must not lie in a freed buffer". The code loads all eight header words (`0x800010a0` to `0x800010c0`) before either `deallocate`, and never reads the `Chain` again.
- `ChainHdr`'s `b ∉ B` is therefore stronger than this code needs. It is harmless and true at the call site (the `Chain` is on `verify_bus_balance`'s stack). Keep it, but correct the defence.

### R1-4 (nit) `ESumChainC` is not literally `ContractTH`

- It follows `DropSpecT` (no stop), with the two register conjuncts outside `HeapPost`. `WFcommon` section 2 prescribes `ContractTH` for a function that frees a block it is given, and `ContractTH.call` will not match.
- **Fix:** ship `ESumChainC.toContractTH` (`mono_stop` from `False`, the register facts moved under the existential) beside the contract, so B does not write it.

### R1-5 (nit) Fuzz coverage gaps, all covered by the proofs only

- `Scaler::new`'s `halt` stop: no fixture runs out of heap (the defence says so).
- `E::sum<Chain>`: every captured call has both halves `Some`, so the `None` arms were never run; there is no random-state mode (it is not a leaf, so the 2,000-case rule does not strictly apply).
- `Scaled::mul`: all 29,184 captured calls are from `eq_kernel` (`0x80013bd0`). The second call site, `multilinear_eval<E>` at `0x80002658`, is never reached, because no fixture takes its table path. Likewise all 50 table-path `Scaler::new` calls are `eq_kernel`'s. `Pre` is structurally the same at both sites (pointer and length loaded from the `Scaler` slot after the tag test), so this is an evidence gap, not a doubt.
- Elsewhere the unit fuzzer is adequate: 2,000 cases each for `kinv`, `scaled_mul`, `mle_k`, with mutations caught.

### R1-6 (nit) `ScalerNew.unrolled` has a 9% margin under the 1M rule

- Measured 911,191, limit 1,400,000 (1.5 times, as the rule says), reason beside it. It complies, but a toolchain or tactic change will push it over. The defence defers the split to golf; do it before F4 builds on the module.
- The other three raises (320,000, 500,000, 500,000) carry reasons and are about 1.5 times their measurements. `ScaledMul.total`'s and `MultilinearEvalK.total`'s reasons sit on the line above the option, not beside it.

### R1-7 (nit) `Shared/Lemmas/Free.lean` layering

- `free_site` does not duplicate `Heap/Step.lean`'s `dealloc_site`: it sits two layers above it (`dealloc_site`, then the drop's `free_step` and `hs_next`, then `free_site` over `HS`).
- But a `Shared` module imports `Drop.DropGlueVecVecForm.State` for `HS`, `Wr`, `hs_next`, `free_step`, `allocA`, so `Shared` depends on one function's proof. The drop's own `site_step` still composes the same two lemmas by hand.
- It also landed inside `74b752d07`, not in its own commit (`WFcommon` section 7).
- **Fix at merge:** move `HS`, `Wr`, `free_step`, `hs_next` to `Shared`, and have `site_step` call `free_site`.

### R1-8 (nit) Helpers F4 will need are local

- `ScaledMulC` quantifies over `tabs : List E`, while `ScalerAtH` holds `Model.scaledNewE r : List Limbs`. F4 needs `(scaledNew r).length = 1408` (today only via the local `scaledNew_eq` and `part_length`; the Model's `scaledNew_filled` is private) and a `List E` preimage (`limbs_ofLimbsW`). Export a `scaledNew_length` lemma with `ScalerNewC`.

### R1-9 (nit) `ResultEAtH`'s `Err` arm pins only the tag

- `GenF.Layouts.ResultE.Err.f0 = 8` carries a `VerifierError`, which the predicate leaves free. That suits an `Option` Model, and here the arm is dead (the function always returns `Ok`). The lead should decide this before the predicate becomes shared for `multilinear_eval<E>`.

### R1-10 (nit) Style

- Nine Lean lines exceed 120 characters: `ESumChainHalfA.lean` (5), `ESumChainParts.lean` (2), `KInv/Defs.lean` (1), `Shared/Contracts/Field.lean` (1).

## Answers to the questions asked

**1. `KInvC`, `ESumChainC`.**
- `KInvC` is faithful: `Spec.Field.KInv.Post` reused, `Model.kInv` mirrors `field.rs:70` step for step, no pointer, write set the callee's stack. Both call sites (`verify_stacked_opening`, `GluedWeight::evaluate`) pass a value in `a0`.
- `ESumChainC`'s layout is the image's: `buf` at 0 (tested for `None`, passed to `deallocate`), `ptr` at 8, `cap` at 16 (tested for zero, shifted by 4 for the size), `end` at 24; half `b` at `+32`. `None` as a zero `buf` word is what `beqz` tests at `0x800010b4` and `0x80001130`.
- `own`: `Pre` asks `ba ++ bb ⊆ own` and `Nodup`; `HeapPre` gives `own ⊆ live`; the post gives `live' = live.diff (ba ++ bb)` and none of them left, under `PostRel … 0`. Extra owned blocks stay live. A capacity-0 half owns nothing and is not freed, which `BufH` and `bufH_cases` handle. This is right.
- Non-vacuous: `Pre` held at 69 captured calls. Usable: see R1-1 and R1-4.

**2. Local contracts.**
- `ScaledMulC`: sound and sufficient. The image passes `(ptr, len, a.c0, a.c1)`; all 22 checks are `bgeu idx, len` with `idx ≤ 1407`. Both callers load `ptr` and `len` from a `Scaler` slot that `Scaler::new` wrote with `cap = len = 0x580`.
- `MultilinearEvalKC`: legitimate. The contract is about the function the image holds; its ABI (`sret`, two `K`s, one point) is what the template proves, and the Model's `walk` calls `multilinearEvalRust [eNew …, eNew …] [publicChallenge]` in the same shape (`Model/Walk.lean:224`). The two-sided post is right, with the `Err` arm dead.
- `ScalerNewC`: the code matches (threshold `uses > 255`, request `0xb << 11 = 22528`, tag `-1` then `r` for `Plain`, `0x580, ptr, 0x580` for `Table`). `scalerP` is `alignSize 22528 = 22528` on the table path. The post names `live' = ⟨P, 22528⟩ :: live` with the block fresh. The stop comes from `alloc_site_err` and `galloc_none_not_room`.

**3. Image theorems.** Hypotheses are `env.data`'s class mask (`KInv`, `MultilinearEvalK`), `env.alloc = AllocEnv.image` (`ESumChain`, `ScalerNew`), none (`ScaledMul`), plus `MemsetH … GenF.Idx.Memset 0` and `HaltH` for `Scaler::new`.
- `MemsetH` is byte-identical on `wt1` (`BytecodeNew/Defs.lean` has no diff against `9d6564b5a`); only `MemsetGH`, `ReadOk`, `DstOk` moved to `Shared/Contracts/Mem.lean`, re-exported under their first names.
- `wt1` proves `memsetH_image env htop need` for every `need` (`GenF.Needs.Memset = 0`), with `htop` decidable from `hae`. So `hM` at need 0 is dischargeable.
- `InHeap` is what the site needs: `memset(q, 0, 22528)` on the block `allocate_first_fit` just returned.
- `HaltH` holds of the image (`halt` is `li a0, 2; ecall`), and is already proved (R1-2).

**4. Fuzz.** See R1-5.

**5. Heartbeats.** See R1-6.

**6. Hygiene.** See R1-7. No trust escape.

## Claims not verified

- The heartbeat measurements themselves (not re-measured).
- The fuzz runs were not re-run; only the committed logs were read.
- Loop measures and part compositions were not re-derived by hand; they are accepted on the up-to-date build and the axiom print.

# Round 2 (`853f903530`; fixes `9c9a481053`, `5c46d990e1`, `d40eb6a705`; defence section 6)

## Verdict

**Clean: F2 can merge**, on one condition that is the lead's usual merge step: the full build at the merge must confirm `Field.ESumChain`, `Field.KInv`, `Field.ScaledMul`, `Multilinear.Dot`, `Multilinear.EqEval`, `Shared.Lemmas.IntoIter` and `Shared.Lemmas.Slice`. I could not confirm those seven with `lake` (see "Build evidence"). No important finding remains; two small nits.

## Build evidence, and its limit

- The worktree has moved on to the F3 branch (HEAD `9b82be334d`, of which `853f903530` is an ancestor). Between the two, no F2 source file changed; the only change under F2's imports is `Shared/Contracts/Field.lean`, to which F3 added `PowersC`.
- `lake build --no-build` is rc 0 for `ScalerNewImage`, `MultilinearEvalK`, `Shared.Lemmas.Free`, `Shared.Repr.Result` and `Drop.DropGlueVecVecFormImage`.
- It is rc 3 ("out of date") for the seven modules above, all because of that one F3 edit of `Shared/Contracts/Field.lean`. That is not a defect of F2, but it means the oleans on disk are not attested by `lake` for those modules.
- The oleans on disk do load: a scratch file (`scratchpad/review/wf2/Chk3.lean`, rc 0) imported `ESumChain`, `ScalerNewImage` and `IntoIter`, and printed `[propext, Classical.choice, Quot.sound]` for `ESumChain.total_image` and `ScalerNew.total_image`, `[propext, Quot.sound]` for the bridge.
- I did not build: the worktree belongs to another agent, and a private copy would cost a 26 GB cache copy for a check the merge build makes anyway.
- Trust scan of `d96fc00ea..853f903530` over the F2, `Shared` and drop modules: no `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`.

## R1-1 (major): fixed

- **Statement.** `IntoIterEAtH` now has `es = [] ∨ buf ≠ 0 ∧ ptr.toNat % 8 = 0`; nothing else in `ESumChainC` changed.
- **The counterexample is excluded.** Kernel-checked in `Chk3.lean`: with all four header words `0`, `IntoIterEAtH M a [] []` now holds (round 1 proved its negation).
- **The caller can discharge it.** Also kernel-checked: from any `EVecAtH M v [] []` and the four header equations, `OptIntoIterEAtH.of_eVecAtH` gives `∃ xs, OptIntoIterEAtH M a xs [] ∧ xs.getD [] = []`, with its heap side condition vacuous. No fact about the dangling pointer is needed.
- **The bridge's header is what the image writes.** At `0x8001c624` to `0x8001c640` `verify_bus_balance` stores `ptr, ptr, cap, ptr + 16 len` for each half, which are the bridge's `h0`, `h8`, `h16`, `h24`.
- **The relaxation is sound for the code.** A nonempty half still has `buf ≠ 0` and an aligned `ptr`. An empty half skips the loop, because `end = ptr` cannot wrap (`ptr + 16 |es| ≤ buf + 16 cap < 2^64`). An empty `Some` half with `buf = 0` takes the code's `None` path and frees nothing; the proof shows it owns no block (`It.zero`: a block in use is never at address 0).
- **Fuzz.** The capture `Pre` was relaxed to match; 69 calls, 0 failures (seed 9705).

## R1-2 to R1-10

| finding | state | what I checked |
| --- | --- | --- |
| R1-2 `HaltH` hypothesis | fixed, and more | `ScalerNew.total_image env hae hn` takes only `hae`: `MemsetH` by `Mem.Memset.memsetH_image`, `HaltH` by `Alloc.Halt.halt_image`. Type printed. `status.md`: `closed`, `env`. `Dot` and `EqEval` likewise closed. |
| R1-3 `ChainHdr` drift | fixed | Docstring and defence now say the header is read before any free. |
| R1-4 adapter | fixed | `ESumChainC.toContractTH` is beside the contract; its type (printed) is a `ContractTH` at peak and drift `0` with the register facts under the live set. |
| R1-5 fuzz | fixed, except the `halt` stop | `esum_chain` 5,000 cases, all four `None`/`Some` combinations hit (574, 1,107, 1,132, 2,187); mutation caught 416 of 2,000. `mle_e_table`: 242,176 `Scaled::mul` calls at the second site, 0 failures; mutation caught. `Scaler::new`'s `halt` stop stays proof-only, as stated. |
| R1-6 `unrolled` | fixed | Split into `part57`, `part137`, `part180` (measured 185,601, 445,995, 421,447; limits 280,000, 670,000, 630,000, each with a reason). Largest is now 45% of the 1M rule. |
| R1-7 `Free.lean` | fixed | Imports only `Alloc.DeallocateDefs`, `CoreH.Tactic`, `Heap.Step`. The drop's `Free.lean` and `State.lean` are deleted and its `site_step` calls `free_site`. `DropGlueVecVecFormImage` is up to date (rc 0). |
| R1-8 table exports | fixed | `scaledNew_length`, `scaledNewE_length`, `scaledNewList` with `_limbs` and `_length` are in `ScalerNew/Table.lean` (read in the commit, not exercised). |
| R1-9 `ResultEAtH` | fixed | Moved unchanged to `Shared/Repr/Result.lean`; the `Err` arm is documented as tag-only. |
| R1-10 line length | withdrawn | My count was in bytes. Counted in characters, no F2, drop or F2-touched `Shared` line exceeds 120. |

## New nits

- **R2-1.** `Shared/Lemmas/Move.lean` has one line over 120 characters (not an F2 module; it came with a merge).
- **R2-2.** The defence notes that `Shared/Repr/Vec.lean`'s `Layouts.Vec.*` resolve to the legacy `Rv64mc.Layouts.Vec`, not `GenF.Layouts.Vec` (equal values today). The bridges normalise both, but this is T's to fix before the two can diverge.

## Not verified in round 2

- The seven modules listed under the verdict, by `lake` (stale against F3's edit).
- The new fuzz runs were not re-run; committed logs read only.
- The new heartbeat measurements were not re-measured.
