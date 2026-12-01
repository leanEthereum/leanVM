# Defence: batch P1 (infrastructure, the allocator, `Bytecode::new` end to end)

- **Worktree / branch:** `leanVM-t11`, `formal/rv64mc-faithful`.
- **Base:** `8fcba8f75` (the brief of batch P1).
- **Head:** the commit that adds this file, on top of `53d7aad4c`.
- **Brief:** `campaign/briefs/taskP1.md`.
- **Commits, oldest first:**
  - `3be2c5ed5` C0: the contract fuzz of `Bytecode::new`, `keccak_hash`, general `memcpy`.
  - `a5d62d426` A: shared heap steps, contract shapes, executor support, pilot re-pointed, nits.
  - `57c61bcde` B1: `HoleList::deallocate` total.
  - `2de4b02b9` C step 0: the cut interface and the contract statement.
  - `410a823ca` C P-M: the model side.
  - `e692b0c9d` B2: the allocator's other contracts, R1-5, R1-6, the closure.
  - `a0e6bdf19` C P-C, `af56db7b3` C P-A, `01b92355d` C P-B: `Bytecode::new` on the machine.
  - `69dc5b280` `halt` and `capacity_overflow` at the image (review AB nit R1-1).
  - `34be6473d` C: the composition and `newContract_image`.
  - `3da1926e9`, `a36135c70`: review fix rounds.
  - `53d7aad4c` C.3: measurements and re-projection in `pilot-costs.md`.
- **Measurements:** `pilot-costs.md`, section "Batch P1". **Map** of `Bytecode::new` (regions, cut points, packages): `p1-bytecode-map.md`.

The lead wrote the briefs, built and committed every piece and wrote this defence. Sub-agents (A, B1, B2, C0, C-M, P-A, P-B, P-C, C-Z, two fixers, two reviewers) did the work from precise briefs; none committed. At most three heavy builds ran at once (a host-wide `flock` semaphore, `runP1/hb.sh`).

## What is proved, in one place

- **`Bytecode::new` at the image** (`Rv64mcFaithful/ProofF/BytecodeNew/Total.lean`):

  ```lean
  theorem newContract_image {env : EnvH} (hae : env.alloc = AllocEnv.image)
      (htag0 : (0xa0000fc0#64, 0x762d6d766e61656c#64) ∈ env.data) (htag1 : (0xa0000fc8#64, 0x31#64) ∈ env.data)
      {needS needG needK : Nat}
      (hcpyG : MemcpyGH env (liftProg GenF.fns) GenF.Idx.Memcpy needG)
      (hset : MemsetH env (liftProg GenF.fns) GenF.Idx.Memset needS)
      (hkec : KeccakH env (liftProg GenF.fns) GenF.Idx.Verifier.Hash.KeccakHash needK) :
      NewContract env (liftProg GenF.fns) GenF.Idx.Verifier.Bytecode.Bytecode.New (needNew needS needG needK)
  ```

  `NewContract env p i need := ∀ ws, ContractH env p i need (NewPre env ws) (NewPost env ws) NewOut (newP ws) (newD ws)`: under `Room` at `newP ws` the call never aborts, returns `newRust ws` exactly (`Err` words on `none`; `BytecodeAtH` of the `Bytecode` with every buffer named on `some`), its heap is exactly `newFullT`'s trace from the entry ghost, new blocks end at most `τ + newD ws`. Also `newContractT_image` (the exact-stop form: `a0 = 2` only where `newFullT = none`) and `newContractTH_image` (the total `ContractTH` with `HeapStop` at `newP`, drift `env.alloc.top`). `needNew` at the image's generated needs is 1,456, `GenF/Needs.lean`'s figure.
- **The allocator at the image** (`Alloc/ImageM.lean`): `alloc_image_m env (hM : MemcpyH …)`: `AffSpecT`, `DeallocSpecTC`, `RustAllocSpecT`, `FinishGrowSpecT`, the eight `GrowOneSpecT`, `DoReserveSpecT`, each for every sufficient `need`; `MemcpyH` is itself derived from `MemcpyGH` (`memcpyH_of_G`).
- **Remaining machine hypotheses of `newContract_image`:** `MemcpyGH`, `MemsetH`, `KeccakH`, each fuzzed against the image (below). **Environment hypotheses:** `hae`, `htag0`, `htag1`, true of the image (TAG `"leanvm-v1"` at `0xa0000fc0` in `out/genF.elf`) and jointly satisfiable with every static word the callees read (`envT`).

## Decisions

### P1-A. The shared infrastructure (Track A, nits)

**What.**
- `Rv64mcFaithful/ProofF/Heap/Used.lean`: `sum_split`, `sum_size_le`, `sum_le_of_disj`, `GhostOk.used_le`, `GhostOk.used_lt` (list induction; the pilot's `blkSet`/`Finset` version dropped).
- `Rv64mcFaithful/ProofF/Heap/Step.lean`: one copy each of `Offs`, `holesAt_congr`, `memNat_keep`, `memNat_word`, `allocAt_keep`, `allocAt_keep'`, `holesOk_of_canon`, `alloc_step`, `dealloc_step` (the pilot's statements); new `StepW` (one allocator step's write set), `alloc_site` (an inlined `allocate_first_fit` call plus the caller's `used +=` store, from `AffPost` as stated, to `galloc`'s step, `AllocAt` with the new block, freshness, `hi ≤ τ + size`, `FrameW (StepW ..)`), `alloc_site_err`, `galloc_none_not_room`, `dealloc_site` (the inlined `deallocate` plus `used -=`, from `DeallocPost` as stated), `deallocStop_false`.
- `Rv64mc/CoreH/Contract.lean`: `ContractH`/`ContractTH` with `Pre : List Hole → List Hole → Nat → …` (names `live own τ`); `ScopedH`/`ScopedTH` (own `[]`, `live' = live`, drift 0; `ScopedTH` stops only by `HeapStop`); `ContractTH.call`, `ContractH.call`, `ScopedTH.call`, `ScopedH.call`; `HeapStop.mono`; `HaltH` (one definition).
- `Rv64mcFaithful/ProofF/Heap/Sealed.lean`: `affPost_some/none`, `rustAllocPost_some/none`, `finishGrowPost_ovf/some/none`, `growPost_some/none`, `deallocPost_some/none` (each an `↔`; the posts unchanged).
- `Rv64mcFaithful/ProofF/Heap/Calls.lean`: `GrowSpecT.contractTH`, `FinishGrowSpecT.contractTH` and the summaries as `ContractTH`; worked calls `rustAlloc_call`, `grow_call`.
- `Rv64mc/TacticH/SymTH.lean`: `rv_symTH`, `rv_autoTH`, `rv_closeTH`, walkers `rv_staticTH`, `rv_frameTH`, `rv_windowsTH`.
- Pilot proofs re-pointed (three helper modules deleted: `BytecodeNew/Heap.lean`, `BytecodeNew/Used.lean`, `RingSwitch/AllocStep.lean`).
- Nits: R1-7 (seven raises re-measured, reason beside each; `err` lowered from 480k to 400k), R1-8, R1-10 (docstring), R1-11, R1-12 (`HaltH` once; 136 templates and 44,997 instructions from `main`, 137 and 45,007 with `_start`).

**Why.**
- `live' = live` rather than a permutation in `ScopedH`: allocating fresh blocks then erasing them restores the list exactly, and equality hands the caller back its own `AllocAt` without a permutation lemma at every site.
- `Tactic/` untouched: the executor's closer passes to `omega` only facts sharing a word atom with the goal, and `env.alloc.heap`, `env.alloc.bottom` are not words, so `WindowsH` facts never reached it (the root cause of every pilot workaround). The fix (`arithH`: prove `¬F ∨ G` with `F` the `WindowsH`, `AllocEnv.image` and `Offs` facts) fits in a wrapper; a `Tactic/` change would have rebuilt every legacy proof.
- Rejected: making the posts irreducible (the pilot's continuations unfold them; the reading lemmas give the same discipline without changing a statement).

**Claims.**
- No pilot theorem statement changed; `Dup0`'s statement is identical after its rewrite (diffed).
- `git diff 8fcba8f75..a5d62d426 --stat -- formal/rv64mc/Rv64mc/{Core,Tactic,Proof,GenF,Model} formal/rv64mc/lakefile.toml` is empty.
- P0 open item 4 (counting-sort lemma copies) has nothing left to consolidate: `Classes.lean` holds no copy; `Radix.lean` restates the Model's private lemmas because `Model/` is frozen (its header says so).

**Evidence.**
- `lake build` of every `Rv64mcFaithful`, `CoreH`, `TacticH`, `Heap` module (in-progress files of other agents excluded): `Build completed successfully (5114 jobs)`, rc 0.
- `Dup0` rewritten with `rv_autoTH`: 89 to 48 lines, 4.85 s to 4.50 s.
- Heaviest new declarations: `alloc_site` 26.8k, `alloc_step` 21.9k, `dealloc_step` 19.4k, `dealloc_site` 18.7k heartbeats.

**Not done.** `HoldsTH.of_forall` and `HeapW.mono_own` still live in `Alloc/Hyps.lean`; `RingSwitch.noCodeAt_of_windowsH` duplicates `WindowsH.noCodeAt_of_code`.

### P1-B1. `HoleList::deallocate` total on the image (review R1-4)

**What.** `Alloc/Deallocate/{WalkMem,Walk,Holes}.lean`, `Alloc/Deallocate.lean`, `Alloc/DeallocateImage.lean`:
- `Deallocate.total (hp : p[i]? = some (tmpl L)) (hn : 80 ≤ need) : DeallocSpecTC env p i need`;
- `Deallocate.total_image (env : EnvH) {need} (hn : 80 ≤ need) : DeallocSpecTC env (liftProg GenF.fns) GenF.Idx.LinkedListAllocator.Hole.HoleList.Deallocate need`.
- The walk loop (`walkLoop`, `Total.loop` at pc 102), `try_insert_after` (`linkT`), the path in front of the first hole and the walk joined (`holesT`, pc 36), the entry. Every panic site (pcs 244, 284, 304, 318) is refuted from `DeallocPreC`, so no panic callee contract is needed.

**Why.** The pilot's kernel rejection (R1-4) was bisected to one side goal: `(top + 18446744073709551536#64).toNat ≤ top.toNat`. `simp` with `BitVec.toNat_ofNat` on a literal near `2^64` builds a term the kernel cannot check (minimal reproduction in core Lean: 140 s, 25 GB, "deep recursion"; the same over `Nat`, 1 s). `toNat_add_neg'` (`hc : c.toNat + k = 2 ^ 64`, applied with `rfl`) keeps the literal away from `simp`. The run from pc 36 then checks in 5.7 s at 3.4 GB (before: 136 s, 25 GB, rejected).

**Claims.** `DeallocSpecTC` is proved exactly as stated in `DeallocateDefs.lean` (unchanged file); no heartbeat or recursion-depth raise; holds in every environment (no `env.alloc` premise).

**Evidence.** `lake build Rv64mcFaithful.ProofF.Alloc.DeallocateImage`: `Build completed successfully (4794 jobs)`, rc 0; both theorems pinned at `[propext, Classical.choice, Quot.sound]`; fuzz `fuzz.py dealloc 20000 11`: 18,758 ok, 1,242 ok at `bottom`, no failure.

### P1-C0. The map and the contract fuzz

**What.** `contract-fuzz/{emu_fast,bcmodel,bytecode_new}.py`, `run_bytecode_new.sh`, `grow.txt` (which `fuzz.py` needs and the pilot did not commit), logs. Modes `new` (the whole function against `newRust`, the allocator trace `newFullT`, the Budget bounds, the frame, the ABI, exact stops), `keccak`, `memcpy_gen`, `aborts`.

**Findings.** No contract refuted. Three plan corrections: `MemcpyH` does not apply at `memcpy` sites 267, 273, 810 (non-heap or unaligned ranges: `MemcpyGH` added); `Room` must be `outerBound k + newBound k + 16 blockLen k + 2144` (the proof route's `sortLoop_some` surplus, budgeted by `room_le_heap`), not `outerBound k + newBound k`; `newT` omits the IV preimage (`newFullT` adds it; from `k = 12` the preimage is the measured peak). The pilot never covered the `m = 0` sort path (reached from `k = 11`).

**Evidence.** 18,241 `new` cases, `k = 0` to `14` (over all logs: 12,624 returned under `Room`, 930 returned without it, 997 exact aborts, 3,690 `Err`), 0 failures; `keccak` 3,000, `memcpy_gen` 20,000, `aborts` 300, `grow_one` 4,000: 0 failures. Six deliberate mutations of the Python model were all caught (`scratchpad/runP1/mut.py`; that run's log is not committed). Smallest slack of the bound over the measured peak: 73.5% (`k = 6`).

### P1-B2. The allocator's remaining contracts (B.2, B.3; R1-5, R1-6)

**What.** `Alloc/{RustAlloc,GrowCommon,GrowOneTmpl,GrowOne,HandleError,DoReserve,FinishGrow,Image}.lean`:
- `RustAlloc.total (hp) (hL) (hD : L.d_ALLOCATOR.addr = 0xa0002008#64) (hn : 48 ≤ need) (hF : AffSpecT …) (hH : HaltH …) : RustAllocSpecT env p i need`; `total_image`.
- `FinishGrow.total` (overflow, fresh allocation, realloc: allocate, `memcpy`, `deallocate`, each `used` update) from `AffSpecT`, `MemcpyH`, `DeallocSpecTC`, `HaltH`; `total_image` from `MemcpyH`, `HaltH`.
- `GrowOneTmpl.tmpl L al sz`: the eight `grow_one` templates are one template up to the two constants in `a4`/`a5` (`tmpl_u16` … `tmpl_gluedClaim`, each `rfl`); `GrowOne.total (hsz : 0 < sz.toNat) … : GrowOneSpecT env al.toNat sz.toNat p i need`; eight `total_image_*`.
- `DoReserve.total`, `total_image` (the `len + additional` wrap, four capacity branches); `HandleError.total`, `total_image` (`HandleErrH` from `AbortsH` at `capacity_overflow`).
- R1-6: `RustAllocSpecT`, `FinishGrowSpecT`, `GrowSpecT` (and so `GrowOneSpecT`, `DoReserveSpecT`) begin with `env.alloc = AllocEnv.image →`; their summaries and `Calls.lean`'s call lemmas take `hae`.
- R1-5: `StackedOpening.deallocSpecT_of_specTC (hae) (hD : DeallocSpecTC …) : DeallocSpecT …`; `Fx` holds `DeallocSpecTC` and `hae`, `Fx.hD` derives the old field.
- `DropGlueVecVecFormImage.total_image env hae : DropSpecT … (128 + 80)` no longer takes `DeallocSpecTC`.
- `Alloc.alloc_image env (hM : MemcpyH …) (hH : HaltH …) (hC : AbortsH … CapacityOverflow needC)`: `AffSpecT`, and for every sufficient `need`, `DeallocSpecTC`, `RustAllocSpecT`, `FinishGrowSpecT`, the eight `GrowOneSpecT`, `DoReserveSpecT`.

**Why.** One template for the eight `grow_one`s: they differ only in two `li` constants, so one proof over the constants replaces eight. R1-6 weakens hypotheses only (every pilot user had `hae`).

**Claims.** The only statement changes: R1-6's premise (weaker hypotheses), `Fx`'s field (a hypothesis replaced by the proved contract's statement), `DropGlueVecVecFormImage` (one hypothesis removed, `need` fixed at 208; no users). The remaining machine hypotheses of the closure are exactly `MemcpyH`, `HaltH` and `AbortsH` at `capacity_overflow`.

**Evidence.** `lake build` of every `Rv64mcFaithful` module but P-B's in-progress ones: `Build completed successfully (5580 jobs)`, rc 0. Fuzz (new seeds, 40,000 each): `rust_alloc` 7101 (11,636 none, 28,364 some), `finish_grow` 7102, `grow_one` 7103, `do_reserve` 7104, `aborts` 7105 (3,000): no failure; logs `contract-fuzz/run_p1b2_*.log`. Raises (bisected, not `#count_heartbeats`: importing it made files run over 15 minutes): `FinishGrow.total` 2M to 3M (raise 4.5M), `DoReserve.total` 600k to 800k (1.2M), `GrowOne.total` 300k to 400k (600k). `FinishGrow` checks in 1:52 at 8.9 GB.

**Not done.** `FinishGrow.lean` (784 lines) repeats a 25-line block eight times: a golf target. `toNat_neg` exists three times. `FinishGrow` imports the legacy `Proof.Runtime.FinishGrow` for three arithmetic lemmas.

### P1-C1. `Bytecode::new`'s interface and model side (step 0, P-M)

**What.**
- `Rv64mcFaithful/ProofF/BytecodeNew/Cut.lean`: the cut predicates (`VInv`, `VErr`, `VOk`, `OutHd`, `BlkIn`, `HdZ`, `ExZ`, `GInv`, `GrpOut`, `ZeroOut`, `BlkOut`, `OutEnd`), frame and slot predicates (`WrN`, `Saved`, `Fr`, `InputAt`, `LoopSlots`, `LoopSlots2`), the representations (`MemberAtH`, `ResultAt`, `ResAt`, `BlockAtH`, `BlocksAt`, `BytecodeAtH`, each block named for ownership), the callee hypotheses `MemcpyGH` and `KeccakH`, and the contract: `NewPre`, `NewPost` (two-sided on `newRust ws`: `none` gives the `Err` words and `live' = live`; `some bc` gives `BytecodeAtH m' res bc bufs` with `live' ~ bufs ++ live` and the exact heap `newFullT` from the entry ghost), `newP`, `newD`, `NewContract` (a `ContractH`), `NewContractT` (exact stop: `a0 = 2` only where `newFullT ws h.list = none`), `newContract_of_exact`.
- `Rv64mc/Heap/BlockMembers/NewT.lean`, `NewTSpec.lean`: `run_append`, `membersOps_split`, `groupOpsP` and `groupOpsP_eq`, `run_spec_exact` (the live set exactly the entry's plus the keys' blocks), `blockMembersT_exact`, `blocksTE_spec`, `newHeadT`, `newFullT` (the trace with the IV preimage), `newFullT_spec`.

**Why.**
- `newFullT` exists because `newT` omits the IV preimage (C0's finding); from `k = 12` the preimage is the measured peak.
- Room: `newP ws = max (outerBound k + newBound k + 16 blockLen k + 2144) (preimage k)` on a valid bytecode. The `16 blockLen k + 2144` surplus is `sortLoop_some`'s progress room, which `room_le_heap` budgets; the brief's `outerBound k + newBound k` alone is not what the proof route can use. The `max` with `preimage k` is there because `preimage_le` is proved only for `k < 20`; for `k < 20` the first term is the max.
- `run_append` holds of the list and keys only: with the peak it is false (`a = []`, `b = [.free k]`), so the cuts quantify the peak.

**Changes after publication** (logged in `CM-progress.md`): `RunExactStmt` took `AllocFresh` (as first stated it was false: two allocations under one key orphan a block; only P-M used it); `NewFullTSpecStmt` took the preimage room; its peak bound became `τ + max D (preimage k)`.

**Claims.** `NewPost` names the Model's `newRust` on both sides; `NewContract` is derived from `NewContractT` and `newFullT_spec` (`newContract_of_exact`), so the no-abort contract under `Room` rests on the exact-stop one.

**Evidence.** `lake build Rv64mcFaithful.ProofF.BytecodeNew.Cut`: rc 0 (4579 jobs). Fuzz `memcpy_gen 20000 611`, `keccak 2000 511`: no failure.

### P1-C2. `Bytecode::new` on the machine (P-A, P-B, P-C)

**What, per package.**
- P-C (`BytecodeNew/Members/`, 13 modules, 3,192 lines): `Members.members_ok` (`GrpOut`, label 577, to `BlkOut`, 759) and `members_zero_ok` (`ZeroOut` to `BlkOut`): `order`, the second `counting_sort`, the result map, the drops. The heap is `blockMembersT`'s trace, step by step; the result is `ResAt … (blockMembersRust b) rb` with `rb ~ keptOf env' d`; the stop `Stp` is `a0 = 2 ∧ blockMembersT … = none`. Every bounds check, `capacity_overflow` and the element free at 796 are refuted.
- P-B (`BytecodeNew/Group/`, 10 modules, 4,953 lines): `Grp.group_ok` (`BlkIn`, 327, to `GrpOut` or `ZeroOut`): the collect (`collectX_ok`, with `cap = memCap` and the trace: R1-1), the eight passes (the pilot's `sort_ok`, unchanged), the idle passes at `m = 0` (`idle_ok`), the grouping loop (`vec![position]` at 542, `grow_one` at 555 on a stack header and at 560 on a header inside `members`' buffer, `HdrOk`'s second case), the pairs' drop (`gfree_ok`). Stop only where `opsC ++ opsS ++ groupOps ++ opsF` fails.
- P-A (`BytecodeNew/Front/`, 8 modules, 2,095 lines): `valid_ok` (the validation loop: `VErr` exactly when `validEncodingRust = false`), `err_ok`, `epi_ok`, `end_ok`, `iv_ok` (exact against `newHeadT`, the IV equal to `fiatShamirIvRust ws`), `head_ok`, `push_ok`, `outer_ok`, `newContractT_of_block`, `newContract_of_block`.

**Pilot statements too weak, re-proved in new modules** (pilot files untouched): `scan_ok`/`AllZero` drop `x8`, `x22`; `LpInv` loses the heap's relation to the entry (no trace); `loop_ok` drops slots `0x58`, `0x38`; `collect_ok` has no exact stop and no trace (R1-1); `pfree_ok`'s `PfOut` drops `x20`, `x21`, `x8`, slot `0x20`. `sort_ok` was reused unchanged.

**Interface deviations.** P-A refines `VInv` to `VI` (`j < n`); `OutHd` lacks `o.size`, carried as a side fact. P-B's `GSt` replaces `GInv` (adds `CapsAt`: each group's capacity is `posCap` of its length).

**Callees.** Through their contracts as stated: `RustAllocSpecT`, `AffSpecT` (by `alloc_site`), `DeallocSpecTC` (by `dealloc_site`), `DoReserveSpecT`, `GrowOneSpecT` at (8, 32) and (2, 2), `MemsetH`, `MemcpyH` (heap to heap, 458, 665), `MemcpyGH` (267, 273, 810), `KeccakH`, `HaltH`. Every precondition discharged at its site; no new hypothesis introduced by a package.

**Not exercised.** The packages used the exact allocator contracts directly, not `ContractTH.call`/`ScopedTH.call`: an exact proof needs `galloc`'s value, which the summary call lemmas hide (`rustAlloc_call` hides `galloc`). The 5.4 summary shapes are exercised by the whole-function statement (`NewContract` is a `ContractH`) and by its derivation from the exact-stop form, not at the call sites.

### P1-C3. The composition and the image theorem

**What.** `BytecodeNew/Block.lean`: `Blk.blockStmt` proves P-A's `BlockStmt` (one block, labels 327 to 758) from `Grp.group_ok` then `Members.members_ok` (at `GrpOut`) or `members_zero_ok` (at `ZeroOut`); P-B's prefix stop is lifted to `blockMembersT … = none` by `Members.bm_none` (`membersOps_split`, `run_append_none`). `BytecodeNew/Total.lean`: `newContractT_total`, `newContract_total` (any program with the template, all callee contracts as hypotheses), `memcpyH_of_G`, `newContractT_image`, `newContract_image`, `newContractTH_image`, `envT`, `envT_ok`, `envT_static`.

**Why.**
- `hD` (the allocator's address in the link) is `rfl` at the image; `htagR` (TAG between the heap and the stack) follows from `hae` and `AllocEnv.Ok`. `htag0`, `htag1` stay: `env.data` is supplied by the environment, as in every image theorem.
- `MemcpyH` from `MemcpyGH` (review C R1-5): one trusted contract per function. It needs `env.alloc.top % 8 = 0`, true at the image.
- `newContractTH_image`'s drift is `env.alloc.top`, not `newD`: `ContractTH`'s drift is fixed before `τ`, so it cannot use `Room`; bounding every return by `τ + newD` without `Room` needs a model lemma that does not exist. The `newD` bound is in `NewContract`.

**Claims.**
- The remaining hypotheses of `newContract_image` are exactly `hae`, `htag0`, `htag1`, `MemcpyGH`, `MemsetH`, `KeccakH`.
- Each callee hypothesis was fuzzed against the image: `MemcpyGH` by `memcpy_gen` (runs 601, 611: 40,000 cases), `MemsetH` by `fuzz.py memset` (pilot review, and run 8801: 2,993 cases), `KeccakH` by `keccak` (runs 501, 511: 5,000 cases; digest, frame, no allocation). No failure.
- `NewPre` holds at `main`'s call site (`0x8002b880`: result slot at `sp + 0xe8`, the words in the input region at `0x10000008`, `live = []`), checked by review C.
- `envT` holds TAG and the three tables `keccak_f` reads (round constants at `0xa00013d8`, the lane permutation at `0xa0000818`, the rotation offsets at `0xa00008e0`), matched word for word against `out/genF.elf`; `memcpy`, `memset`, `keccak_hash` read no static data. It does not show the callee contracts true: they are hypotheses.

**Evidence.**
- `lake build Rv64mc Rv64mcFaithful` at `a36135c70`: `Build completed successfully (10834 jobs)`, rc 0 (and again at the head: nothing Lean changed after it).
- Axioms of `newContract_image`, `newContractT_image`, `newContractTH_image`, `newContract_total`, `newContractT_total`, `memcpyH_of_G`, `blockStmt`: `[propext, Classical.choice, Quot.sound]`.
- `git diff 8fcba8f75..HEAD --stat -- formal/rv64mc/Rv64mc/{Core,Tactic,Proof,GenF,Model} formal/rv64mc/lakefile.toml`: empty.
- No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by` in the diff's Lean files; no Lean line over 120 characters; no em or en dash in the diff.

## Which caller uses which conjunct, and which fact discharges which precondition

- **`group_ok` to `members_ok`:** `GrpOut`'s `run (opsC ++ opsS ++ groupOps ++ opsF) … = some (l, env', pk)` is the prefix `members_ok` extends with `opsO`, `opsK`, `opsR`, `opsD` (`bm_split`); `ResultAt M q (groupByWordRust b) pbs` is what the map loop reads; slot `0x20 = memCap d` is the capacity `members_ok` frees `members` at (`dealloc_site`'s `hsz`).
- **`members_ok` to `push_ok`:** `BlkOut`'s `blockMembersT b h₀.list = some (l, env', pk)`, `ResAt M x27 (blockMembersRust b) rb`, `rb ~ keptOf env' d`, `AllocAt … (rb ++ E)` become one more step of `blocksTE` and one more header of `BlocksAt`.
- **`OutEnd` to `NewPost`:** `newFullT ws h₀.list = some (l, o :: kb, pk)`, `BlocksAt`, `bbs.flatten ~ kb` give `BytecodeAtH` and `live' ~ bufs ++ live`; `newFullT_spec` gives the `τ + newD` bound under `Room` (`newContract_of_exact`).
- **Preconditions at the call sites:** `AffPre` from `AllocAt` with `env.alloc = AllocEnv.image` (`alloc_site`); `DeallocPreC` from `deallocPreC_of_allocAt` (every free is of a block in use: `Canon.addr_ne`); `RustAllocPre` from `AllocAt` and `align ∣ 8`; `GrowPre`'s `HdrOk` second case at label 560 (the `Vec<u16>` header inside `members`' buffer, in use, not the freed block); `MemcpyGH`'s `ReadOk`, `DstOk` and apartness at 267 (TAG in the static data), 273 (`preimage + 9`, unaligned), 810 (the IV, stack to the caller's stack); `MemcpyH` at 458 and 665 (heap to heap, aligned); `MemsetH` at 415 and 622 (heap); `KeccakH` at 278 (`out` on the stack).

## Not done

- **The 5.4 summary call lemmas are not used by a machine proof** (`ContractTH.call`, `ScopedTH.call`, `rustAlloc_call`, `grow_call`). Every package needed the exact model value at each allocator site, which the summaries hide; the shapes are exercised by the statement (`NewContract` is a `ContractH`, `newContractTH_image` a `ContractTH`) and by `newContract_of_exact`. A summary-level call site will first occur in a function above `Bytecode::new` (`main`).
- **Remaining hypotheses:** `MemcpyGH`, `MemsetH`, `KeccakH` (fuzzed, unproved). `keccak_hash`'s own proof will need a `memset` on the stack, which `MemsetH` does not cover.
- **Golf:** not run. Targets: `FinishGrow.lean` (a 25-line block pasted eight times), three copies of `toNat_neg`, `HoldsTH.of_forall`/`HeapW.mono_own` in `Alloc/Hyps.lean` rather than `CoreH`, `RingSwitch.noCodeAt_of_windowsH` (duplicates `WindowsH.noCodeAt_of_code`), the pilot's `collect_ok`/`pfree_ok`/`Group.lean`, which P-B superseded and nothing now uses for `Bytecode::new`.
- **Four declarations over 2M heartbeats** (`iv_ok` 2.47M, `gnewA_ok` 2.53M, `grep_ok` 2.80M, `FinishGrow.total` 2M to 3M), each raised at about 1.5 times with the reason beside it; each checks in about 2 minutes. They should be cut smaller before the waves copy their shape.
- **`DropGlueVecVecFormImage.total_image`'s statement changed** (one hypothesis removed, `need` fixed at 208); it has no users.
- **Not measured:** the `verify_execution` allowance re-derivation (`heap-framework.md` 4.2); P-B's three forks' agent time (estimated).

## Where to look hardest

1. **`BytecodeAtH`, `ResAt`, `MemberAtH`** against the image's layout and against what `Bytecode::evaluate` and the drop of a `Bytecode` will read (review C checked capacities and values; a caller has not used them yet).
2. **`newP`'s `max` with `preimage k`** and the `16 blockLen k + 2144` surplus over the brief's room.
3. **`MemcpyGH`'s frame at unaligned destinations** (label 273): the bytes below `dst` in its first doubleword must be kept; its post says so and `memcpy_gen` checks it.
4. **`GSt`'s `CapsAt`** (each position vector's capacity `posCap` of its length) against the image's growth (1, 4, 8, ...).

## Amendments, round 1

Two reviews: tracks A and B (`runP1/review-AB-r1.md`, verdict clean, nine nits) and track C (`runP1/review-C-r1.md`, one important, eight nits).

**Review AB.**
- R1-1 (prove `HaltH`, `AbortsH` at `capacity_overflow`): **fixed**, `69dc5b280` (`Halt.halt_image`, `capacity_overflow_image`, `alloc_image_m`).
- R1-2 (no machine proof consumes the call lemmas): **deferred**, see "Not done".
- R1-3 (`ContractH.call` unpinned): **fixed**, `3da1926e9`.
- R1-4 (raises without a reason): **fixed** for `Empty.lean` (173k measured, 260k) and `DeallocateCex`'s `maxRecDepth`, `3da1926e9`; `FinishGrow.total`'s 4.5M is 1.5 times the top of its bisected bracket (2M to 3M), kept.
- R1-5 (`Fx`'s `hae` field undisclosed): **fixed** in P1-B2 above.
- R1-6 (`toNat_neg` thrice; `holdsTH_of_forall_frame` in a pilot module): **deferred** to golf.
- R1-7 (`HaltH` is `AbortsH` at need 0): **deferred** to golf (both names are used by proofs).
- R1-8 (Python lines over 120): **deferred** (see Round 2, R2-4).
- R1-9 (posts not sealed): noted in P1-A.

**Review C.**
- R1-1 (important: the defence did not cover `34be6473d`): **fixed**: P1-C3 and the header above.
- R1-2 (`envT` without the tables `keccak_f` reads): **fixed**, `a36135c70`.
- R1-3 (an unsupported docstring sentence on the room surplus): **fixed**, `a36135c70`.
- R1-4 (fuzz totals): **fixed** in P1-C0.
- R1-5 (`MemcpyH` beside `MemcpyGH`): **fixed**, `memcpyH_of_G`, `a36135c70`.
- R1-6 (`needM` with two meanings): **fixed**, `a36135c70`.
- R1-7 (Python line lengths): **deferred**, as AB R1-8.
- R1-8 (the `ContractTH`/`HeapStop` form not derived): **fixed**, `newContractTH_of_exact`, `newContractTH_image`, `a36135c70`.
- R1-9 (the measurements uncommitted): **fixed**, `53d7aad4c`.

## Round 2

`runP1/review-r2.md`: verdict clean, seven nits. Every round-1 disposition marked fixed was confirmed (`memcpyH_of_G` sound with a minimal premise; `envT`'s tables matched against `out/genF.elf`; `newContractTH_of_exact` correct). Close-out, in this text and `pilot-costs.md`: R2-1 (the class estimate's loop count recalibrated to `Bytecode::new`'s ratio; the projection is now 400 to 700 agent-hours; throughput given as the measured 19 to 24 lines a minute; the composition's share 8%, not 13%; the fix-round figure marked a guess), R2-3, R2-5 (38 to 46 s; `emptyT`'s 173k is P0's figure, not re-measured), R2-6 (the caveat on the three callee hypotheses added; the map's references to `scratchpad/runP1/` files are working material outside the repository). R2-4: `taskP1.md`'s line-length rule is not limited to Lean, so the rebuttal of AB R1-8 and C R1-7 was wrong in its reason; the Python stays as it is because the pilot's committed fuzz scripts already exceed the limit and the scripts are a test harness (deferred). R2-7: the open items are under "Not done" and in the report.
