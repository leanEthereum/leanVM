# Defence: wave 8, track B1a (MainSpecB: allocation and iterator leaves), batch 1

- Worktree `/home/devops/leanEthereum/leanVM-t7`, branch `formal/rv64mc-boolb-b1a`.
- Base `50d5fdb15` (B0 merged). Head `385ce469a`.
- Commits:
  - `760e009df` feat(formal): rv64mc's vector growth with no abort: finish_grow, grow_amortized, do_reserve_and_handle, reserve, novel_basis at the image
  - `2ae39ac76` feat(formal): rv64mc's try_allocate_in and grow_one with no abort, at the image
  - `9cbc0439b` feat(formal): rv64mc's Vec clone and from_elem::<E> with no abort, at the image
  - `5bac09ced` feat(formal): rv64mc's from_elem::<Option<E>> with no abort, at the image
  - `385ce469a` feat(formal): rv64mc's Vec<ColumnClaim>::from with no abort, at the image

Paths are relative to `formal/rv64mc/`.

## Summary

Second contracts with no abort (B0's recipe: `HoldsT` with no stop, `Fits env B` where it allocates, `Placed`/`Owned` for heap inputs, a `preB_lower`, a `within` corollary) for 31 functions of T1's row, each at the image over `hnext` only (no `hend`), with its heap use:

| idx | function | proof | `Table` |
| --- | --- | --- | --- |
| 41 | `finish_grow` | `Proof/Runtime/FinishGrowB.total` | `BoolB1a.finishGrowB`, `finishGrowW` |
| 40 | `grow_amortized` | `GrowAmortizedB.total` (`after`) | `BoolB1a.growAmortizedB`, `growAmortizedW` |
| 39 | `do_reserve_and_handle` | `DoReserveB.total` | `BoolB1a.doReserveB`, `doReserveW` |
| 38, 115, 117, 124, 169, 173, 178 | the seven `reserve` | `ReserveB.total` (B0's stated `ReserveSpecB`, unchanged), `e_total`..`usize_total`, `within` (`ReserveSpecBW`) | `BoolB1a.reserve{E,OptionE,K,U8,Form,Usize,BusBlock}B`, `...W` |
| 116 | `novel_basis` (B0's proof) | `NovelBasisB.total` | `BoolB1a.novelBasisB`, `novelBasisW` |
| 3, 37 | both `try_allocate_in` | `TryAllocateInB.rv64_total`, `total` | `BoolB1a2.tryAllocateInRv64B/W`, `tryAllocateInB/W` |
| 62, 65, 81, 91, 92, 118, 125, 129, 147, 166, 201, 221, 222 | the thirteen `grow_one` | `GrowOneB.total`, 13 instances | `BoolB1a2.growOne*B`, `growOne*W` |
| 55, 165 | `Vec<E>`, `Vec<usize>` `clone` | `CloneB.e_total`, `usize_total` | `BoolB1a3.cloneEB/W`, `cloneUsizeB/W` |
| 58 | `from_elem::<E>` | `FromElemB.e_total` | `BoolB1a3.fromElemEB/W` |
| 84 | `from_elem::<Option<E>>` | `FromElemOptB.total` | `BoolB1a3.fromElemOptionEB/W` |
| 154 | `Vec<ColumnClaim>::from` | `Proof/Bus/ClaimsFromB.total` | `BoolB1a3.claimsFromB/W` |

Plus support: `MemcpyNextB.keepsNext` (`memcpy` keeps `NEXT` under `CopyPreT` alone), `HoldsT.with_pre`, `getMem_eq_of_bytes`, and `BoolB1a.allocW`, `baseMulW`, `memcpyN` (the callee shapes `novel_basis` and `from_elem` take). Rows: a new "No-abort contracts" table at the end of `notes/total-status.md` (also lists B0's `box_new_uninit` (63) and `novel_basis`).

## Decisions

### D1. `finish_grow` (`FinishGrowB`)

- **What.** `fgBudget = new_cap * size + 7`; `FinishGrowPreB = FinishGrowPreT ∧ new_cap * size + align ≤ 2^63 ∧ Fits`; `FinishGrowPostB = (FinishGrowPost ∧ FinishGrowAligned) ∧ tag = Ok`. `no_overflow` (the code's check `mulhu(a,b) > 0 || 2^63 - al < a*b` is `0` when `a*b + al ≤ 2^63`); `total` (copy of `FinishGrowAT.total`, `alloc` through `AllocSpecB`); `preB_lower`; `within`.
- **Why.** The only way `grow_amortized` returns `Err` (hence `do_reserve_and_handle`/`grow_one` call `handle_error`) is `finish_grow`'s `Err`: the overflow check, or a null block. The overflow is refuted by the precondition, the null branch is pruned by `rv_symT` from `AllocPost` (block at or above `NEXT ≥ 0x10000000`), so the post can promise `Ok`.
- **Claims.** (a) The overflow path's goals all close by `exact hc (no_overflow ...)`. (b) The tag goals close by `res3_tag`. (c) `maxHeartbeats 400000` (the original had `2000000`): measured, `200000` fails with `timeout at whnf` at the theorem, `400000` passes.
- **Evidence.** `campaign/scripts/lean-check.sh Rv64mc/Proof/Runtime/FinishGrowB.lean` -> no output but `time 17.71 s, peak 3962508 KB`; with the option at `200000`: `error: (deterministic) timeout at whnf, maximum number of heartbeats (200000)`.

### D2. `grow_amortized` (`GrowAmortizedB`) and its new capacity's bound

- **What.** `gaBudget = (2 cap + len + additional + 8) size + 7`; `GrowPreB = GrowPreT ∧ (2 cap + len + additional + 8) size < 2^63 ∧ align ≤ size ∧ 0 < len + additional ∧ Fits`; `CapBound cap need c' := c' ≤ 2 cap ∨ c' ≤ need ∨ c' ≤ 8`; `GrowPostB = GrowAmortizedPostT ∧ a0 = Ok ∧ CapBound cap (len + additional) cap'`. `nc_bytes` (with `0 < len + additional` and `align ≤ size`, `nc ≤ max(2 cap, len+add, 8)` gives `nc * size + align ≤ 2^63` and `nc * size ≤ (2 cap + len + add + 8) size`); `after` (copy of `GrowAmortizedT.after` with `hnc4 : CapBound ...` and the budget facts; `hstop` dropped, `finish_grow` has no stop); `total` (the four capacity choices give `hnc4` by `omega`; the `len + additional` overflow branch refuted from the bound and `size > 0`).
- **Why.** `0 < len + additional` is needed only when the minimum non-zero capacity (8 for `size = 1`) is chosen: `9 size ≤ (len + add + 8) size` then. Every caller grows only when `additional > cap - len` (`reserve`'s branch, the inlined reserves of `walk`, `build_layout`, `group_by_word`, `verify_gkr_grand_products`, `extend_desugared`) or with `(cap, 1)` (`grow_one`), so it holds. `align ≤ size` holds for every Rust type with nonzero size; each instance proves it by `decide`. Rejected: a `+9` budget, which would not match B0's stated `reserveBudget` (`+8`).
- **Claims.** `after`'s extra hypotheses are cleared after deriving `hnb1`, `hft` (omega over the full context is not slower for them; the default heartbeats are exceeded cumulatively, see Evidence). `maxHeartbeats 400000` on `after`.
- **Evidence.** Bisected by truncating `after`: up to `rv_symT` and the precondition bullets it passes at `200000`; the full proof fails at `200000` (`timeout at whnf` at `theorem after`, the error moving between `hkeep`'s `omega`s depending on the cut), passes at `400000`. `lean-check.sh Rv64mc/Proof/Runtime/GrowAmortizedB.lean` -> `time 13.45 s, peak 4106716 KB`, no message.

### D3. `do_reserve_and_handle`, `reserve` (`DoReserveB`, `ReserveB.total`)

- **What.** `DoReserveSpecB` (pre `GrowPreB`, post `DoReserveSpecT`'s and `CapBound`): `handle_error`'s path is `False` from `grow_amortized`'s `a0 = Ok` (`exact hc rfl`). `ReserveB.total` proves B0's stated `ReserveSpecB` for `reserveBody` with `align ≤ size` as a theorem hypothesis; the instances' `ReserveSpecBW` by `ReserveB.within`.
- **Why.** `ReserveSpecB`'s statement is B0's, unchanged; its `ReservePostB` capacity bound is exactly `CapBound` (the tail call) or `cap' = cap` (no grow). The `0 < len + additional` of `GrowPreB` comes from the branch (`additional > cap - len`), closed by `rv_autoT` automatically.
- **Claims.** B0's `ReserveB.lean` statement lines (`reserveBudget`, `ReservePreB`, `ReservePostB`, `ReserveSpecB`, `ReserveSpecBW`) are unchanged: `git diff 50d5fdb15 -- Rv64mc/Proof/Runtime/ReserveB.lean` shows only the docstring, imports, opens and appended theorems.
- **Evidence.** `lake build ... Rv64mc.Proof.Runtime.ReserveB` -> `Build completed successfully (4495 jobs)`; `#guard_msgs` on `ReserveB.total`.

### D4. `memcpy` keeps `NEXT` (`MemcpyNextB`), and a finding about B0's R1-3

- **What.** `HoldsT.with_pre` (a contract's post with its entry's `HoldsT.pre`, generic), `getMem_eq_of_bytes` (an aligned doubleword whose eight bytes are kept is kept, from `eq_of_forall_extractByte`), `keepsNext`: from `memcpy`'s total contract (`CopyPreT false` to `CopyPostT`), the same with `NEXT' ≤ NEXT + 0`.
- **Why.** **Finding:** `NovelBasisB.total`'s `hcp` asks `memcpy` with precondition `CopyPreT false env` and `NEXT` kept, but B0's `Table/BoolB0.memcpyW` (R1-3: "hcp's shape is now shown dischargeable") has precondition `CopyPreT ∧ (n = 0 ∨ Placed dst)`, which does not give `hcp`: `HoldsT.within` cannot lower a destination above `NEXT`. Rather than change B0's proof, `keepsNext` derives the exact `hcp` shape: `CopyPostT` keeps every byte outside the destination and off the stack below `sp`; `NEXT`'s eight bytes are outside (the destination is below `heapEnd ≤ staticLo ≤ nextAddr` or at or above `stackLimit ≥ nextAddr + 8`, `env.layout`) and below `stackLimit`.
- **Claims.** `keepsNext` uses only `memcpy`'s existing total contract and `Windows` (`nextAddr_aligned`).
- **Evidence.** `lean-check.sh Rv64mc/Proof/Runtime/MemcpyNextB.lean` -> `time 2.38 s`, no message; `#guard_msgs` pins `[propext, Classical.choice, Quot.sound]`.

### D5. `novel_basis` at the image (`BoolB1a.novelBasisB`, `novelBasisW`)

- **What.** `NovelBasisB.total` instantiated with `reserveKW` (`ReserveB.within` of `reserveKB`; `novel_basis`'s link names `Vec<K>::reserve`), `allocW` (`within` on `BoolB0.allocB`, `AllocPre ∧ Fits` lowered with `Env.lowerHeap_heapEnd`), `baseMulW` (`within`, budget `0`, precondition `True`), `memcpyN` (D4), and the aborts. `novelBasisW` by `within` with B0's `NovelBasisB.preB_lower`.
- **Claims.** Open hypotheses: `hnext` and `FieldT.ClmulTable` (both do not read `heapEnd`; the lowered instances take the same hypotheses definitionally).

### D6. `try_allocate_in` (`TryAllocateInB`)

- **What.** Guest's: `taBudgetRv64 = count * size + 7` (`a1 * a3`), pre `(TryAllocRv64Pre ∧ SretWin) ∧ count * size + align(a2) ≤ 2^63 ∧ Fits`, post `TryAllocRv64SpecT`'s and `tag = 0`. Verifier's: over `TryAllocateInZT.total`'s proof (zeroed bytes kept), `taBudget = a1 * a4 + 7`, align `a3`, post `TryAllocSpecZT`'s and `tag = 0`. `rv64_preB_lower`/`preB_lower` (slot `Owned` hence `Placed`), `rv64_within`/`within`.
- **Why.** `try_allocate_in` itself returns `Err` rather than aborting; the abort is its callers' `handle_error` on `Err`. So its contract promises `Ok`, which the callers (`main`'s `with_capacity`s, `column_kappas`, `stack`, `stack_offsets`, `counting_sort`'s closure) need. The verifier's instance is done over `ZT` so its post implies `TryAllocSpecT` and `TryAllocSpecZT` both.
- **Claims.** One alternative of the copied `first` (the `Err` tag implication) is never used once the overflow path is refuted; removed (the linter flagged it).

### D7. `grow_one` (`GrowOneB`)

- **What.** `growOneBudget size = (3 cap + 9) size + 7`; `GrowOnePreB align size = GrowPreT ∧ (3 cap + 9) size < 2^63 ∧ align ≤ size ∧ Fits`; post `GrowOneSpecT`'s and `CapBound cap (cap + 1) cap'`. The call is `grow_amortized(self, cap, 1, ..)`, so `GrowPreB`'s bound and budget are `2 cap + cap + 1 + 8 = 3 cap + 9` (lemma `e3`); `0 < cap + 1` closes by itself.

### D8. `clone` (`CloneB`)

- **What.** `cloneBudget size = len * size + 7`; `ClonePreB = ClonePreT ∧ Fits`; post unchanged. `chk_ok`: the size check `x >>> (64 - s) ≠ 0 || c < x << s` is `0` when `x * 2^s ≤ c`. `handle_error`'s path is refuted from the source's `BufT` (`len = 0`, or `ptr + len * size ≤ NEXT ≤ heapEnd ≤ 0x78000000`), so no extra precondition. `maxHeartbeats 400000` (cumulative, as D2: `200000` fails at `whnf` on both theorems).

### D9. `from_elem::<E>`, `from_elem::<Option<E>>` (`FromElemB`, `FromElemOptB`)

- **What.** `feBudget = 64 n + 160`, `feoBudget = 96 n + 224`; pre `PreT ∧ Fits` (and, for `Option<E>`, the element `Placed`); post `ClonePostT` unchanged. `alloc` through the heap-use shape (`allocW`), `reserve` through `ReserveSpecB`; `FromElemT.tail`/`loop` and `FromElemOptT.tail`/`loop` reused unchanged (they take no stop). New goals: the size check's failure (`chk_ok` with `s = 4` for `E`; `n ≤ isize::MAX / 24` for `Option<E>`) refuted from `Fits` (`n < 2^27`); `alloc`'s `Fits`; `reserve`'s bound and `Fits` on the in-frame header, whose capacity and length are read through `SelectorPoint.hdr_reads` (`0` or `n`, length `0`); on the allocating path `NEXT` after `alloc` is bounded by `allocW`'s heap use (`hret2_19`).
- **Why.** `reserve` finds the room and allocates nothing, but its stated budget charges `(3 n + 8) size + 7`; the budget pays it rather than restating `reserve`.
- **Claims.** `FromElemOptPreB`'s `Placed` for the element: every call site passes a slot of the caller's frame (`sites2.py fromElemGlobal`: `Keccak/Open` `x11 = sp + 0x90`, closure 74 `x11 = sp + 0x1c8`, `TableSumcheck` `x11 = sp + 0xd0`), so `Placed.of_stack`.

### D10. `Vec<ColumnClaim>::from` (`ClaimsFromB`)

- **What.** Budget `103`, `FromPreB = FromPreT ∧ Fits`, post unchanged; `alloc`'s `Fits` closes by itself (constant), the null check's `panic_nounwind_fmt` is pruned from `AllocPost`.

## New `Pre` conjuncts: which call-site fact discharges each

(`python3 campaign/scripts/sites2.py <name>`; owed by the callers' second contracts, tracks T2 to T9, unless the caller is in this batch.)

- `finish_grow` (`finishGrow`): one site, `grow_amortized` step 26: discharged in `GrowAmortizedB.after` (D2), `nc * size + align ≤ 2^63` by `nc_bytes`, `Fits` from `gaBudget`.
- `grow_amortized` (`growAmortized`): the 13 `grow_one`s (discharged in `GrowOneB.total`: `len = cap`, `additional = 1`) and `do_reserve_and_handle` (passes its own `GrowPreB`).
- `do_reserve_and_handle` (`doReserveAndHandleGlobal`): the seven `reserve`s' tail call (discharged in `ReserveB.total`), and inlined reserves in `walk` (378), `build_layout` (425), `group_by_word` (59), `verify_gkr_grand_products` (195), `extend_desugared` 64 (44): each branches on `additional > cap - len` first, which gives `0 < len + additional`; `align ≤ size` is the element type's constant; the bound and `Fits` are the callers' budgets.
- `reserve` (`reserve`, 40 sites listed by `sites2.py reserve`, among them `novel_basis` 51/70, discharged in B0's proof): `ReservePreB`'s bound and `Fits` are the callers'.
- `grow_one` (`growOne`, 13 sites: `derive_config` x4, `sample_queries`, `Subspace::at`, `subspace_roots`, `sumcheck`, `Form::add_scaled`, `Flushes::pair` x2, `powers`, `table_sumcheck`): `(3 cap + 9) size < 2^63` and `Fits` from each loop's capacity bound, which `CapBound` in the post keeps (a push loop's capacity stays below `max(2 cap, cap + 1, 8)` per growth).
- `try_allocate_in` (verifier's: `counting_sort` closure 25, `column_kappas` 75, `stack` 80, `stack_offsets` 14; guest's: `main` 60, 103, 144, 182, 211): `count * size + align ≤ 2^63` and `Fits` (for `main`, from the decodable input's counts below `2^16`, scoping report 1.2).
- `clone` (`clone`: `walk` 353, 429, 477; `build_layout` 288; `add_scaled` 90; the `Form` family): `Fits`.
- `from_elem` (`fromElemGlobal`: `Scaled::new` 21, `eq_kernel` 21, `walk` 419, `tables` x6 (the `Form` one), ...): `Fits`; for `Option<E>` the element on the stack (D9).
- `from` (154): `Fits` of `103` at its callers' (`verify_bus_balance`'s claims).

## New `Post` conjuncts: which caller uses each

- `FinishGrowPostB`'s `tag = Ok`: `GrowAmortizedB.after`'s `Err` branch (`absurd (hret1_19.trans rfl) hc`).
- `GrowPostB`'s `a0 = Ok`: `DoReserveB.total` and `GrowOneB.total` (the `handle_error` branch, `exact hc rfl`). `CapBound`: `DoReservePostB`, `ReservePostB`'s capacity bound (B0's `NovelBasisB` loop invariant uses it), `GrowOnePostB` (for the push loops of T2..T8).
- `TryAlloc*`'s `tag = 0`: the callers' `handle_error` branches (owed).
- The `...W` corollaries' `NEXT' ≤ NEXT + B`: every caller's heap accounting (`FromElemB` uses `allocW`'s; `NovelBasisB` uses `reserveKW`'s, `allocW`'s, `baseMulW`'s, `memcpyN`'s).

## Evidence (final)

```
campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Runtime.FinishGrowB Rv64mc.Proof.Runtime.GrowAmortizedB Rv64mc.Proof.Runtime.DoReserveB Rv64mc.Proof.Runtime.ReserveB Rv64mc.Proof.Runtime.MemcpyNextB Rv64mc.Proof.Runtime.GrowOneB Rv64mc.Proof.Runtime.TryAllocateInB Rv64mc.Proof.Runtime.CloneB Rv64mc.Proof.Runtime.FromElemB Rv64mc.Proof.Runtime.FromElemOptB Rv64mc.Proof.Bus.ClaimsFromB Rv64mc.Proof.Whir.NovelBasisB Rv64mc.Table.BoolB0 Rv64mc.Table.BoolB1a Rv64mc.Table.BoolB1a2 Rv64mc.Table.BoolB1a3
-> Build completed successfully (5304 jobs).
```

No warning from these modules (the only warning in the log is the pre-existing `Proof/Field/Reverse.lean` module-system note). `grep -nE "sorry|admit|native_decide|bv_decide|implemented_by|^axiom"` over the new files: empty. No line over 120 characters (checked with Python's `len`). No em-dash or en-dash. Every `Table` theorem and every new `total` carries `#guard_msgs in #print axioms` pinning `[propext, Classical.choice, Quot.sound]`. `git status` clean.

## Not done

- **159 `from_elem::<Form>`, 160 `from_elem::<Vec<Form>>`, 168 `<Vec<Form> as Clone>::clone`** (item 3): not started. Obstacle: the budget is the nested size of the `Form`s cloned (terms times monomial lengths, `CloneFormsT` 1032 lines with nested loops), and `FormsT`/`VecFormT` bound no length, so a closed-form budget needs a new size measure over the representation (or a functional fact from `MainSpec`'s layout contracts, T5). Same obstacle for 176, 202, 199 (the `Form`/`BusBlock` extend and concat).
- **183, 142, 153, 106, 143, 212, 141, 110, 87, 171, 172, 64** (the rest of the row, in order): not started (budget). Most are iterator adapters (`GenericShunt::next`, `try_from_fn`, `try_map`) whose aborts are their closures' and `grow_one`/`reserve` calls; with this batch's `GrowOneB`, `ReserveB`, `FromElem*B`, `CloneB` they follow the same recipe.
- `MainSpecB`'s `env` docstring caveat: untouched (`Final/*` is not to be edited).

## Where to look hardest

1. `MemcpyNextB.keepsNext` (D4): that `NEXT`'s bytes are outside the destination in both window cases and below `stackLimit`; and the finding that `BoolB0.memcpyW` does not discharge `NovelBasisB.total`'s `hcp`.
2. `GrowAmortizedB.nc_bytes` and the `0 < len + additional` conjunct: that every direct caller of `do_reserve_and_handle` has it (the inlined reserves).
3. `FromElemB`/`FromElemOptB`: the `try` blocks that close the new goals by `omega` on any arithmetic goal (`all_goals try (... omega)`) run before `FromElemT`'s positional bullets; that they close only goals the original script closed by `rv_closeT` (the build passing with the original bullets unchanged is the check).
4. `TryAllocateInB`: the post's `tag = 0` on the zero-byte path (the dangling-pointer `Ok`), and that the verifier's instance keeps `ZeroPost`.
5. The `maxHeartbeats 400000` on `FinishGrowB.total`, `GrowAmortizedB.after`, `CloneB.usize_total`, `CloneB.e_total` (cumulative per declaration; each bisected or measured at `200000` failing).
