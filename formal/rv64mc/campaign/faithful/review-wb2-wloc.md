# Review: `RecordAt.wloc` and `LoopAt.sw_loc` (c618a9d59c)

Scope: `git show c618a9d59c -- formal/rv64mc/Rv64mcFaithful formal/rv64mc/campaign/faithful/contract-fuzz/contracts`, the listing `run-wb1/map/vbb.ann`, the fuzz logs. The defence was read only after the view below was formed. No Lean job was run: every changed module's `.olean` is newer than its source (Cut, then B31Recs, BlkBase, SideSelR3, SideSelR5, SideWts, in dependency order), none contains `sorry`, and the `#guard_msgs` axiom checks are part of those builds.

## Verdict

**Merge.** No blocking findings. Six non-blocking ones below.

## Checks

### 1. Derivability per producer

- **`b31_sinv` (SInv 0).** The listing stores record 0's weights pointer at `sp + 0x400` from `x18` (2758), record 1's at `sp + 0x450` from `x8` (2770), record 2's at `sp + 0x4a0` from `x10 = d_c16_4cbbd8ca` (2779, 2781, 2786). The proof rewrites the first two to `m(sp + 0x2c8)` through `h.w0.1` and `hw8`. For the third it proves `d1w : ∀ M', env.Static M' → EsAt M' d_c16.addr [1]` from `hD 0`, `hD 1` through `env.static_data`. Both are what the code gives. The unused conjuncts are closed by `absurd (by decide)`. Holds.
- **B32 (`binv_mk`).** 2806 loads `x8 = m(rec_k + 0x30)`. `x8` is callee-saved across the calls at 2829, 2840, 2851, 2860, and 2878 and 2879 store `x8 + 8` at `sp + 0x118`. That is the only store to `sp + 0x118` in the function after 2740 (checked with grep over the listing). The proof chains `i118`, `add_sub_cancel`, `h.rg.1`, `hl01`, `wC 0x2c8` for `k < 2` and uses `hl2` directly for `k = 2`. Holds.
- **`recs_keep`.** It carries the `k < 2` conjunct by `wo 48` and `ag.word` at `0x2c8`, which is outside `Wr32` (`nWr`). The `k = 2` conjunct depends on memory only through the frame word `r + 48`. Holds.
- **B37 (`BOut` to `SInv (k + 1)`, not yet proved).** From 3313 to 2797 (through 2794) the stores are frame slots `0x100`, `0x108`, `0x3a0`, `0x520..0x558`, the totals buffer (3362, 3363), and the allocator's static through `x26` (3374, 3385). Nothing in `[sp + 0x3d0, sp + 0x4c0)` is written, and neither is `sp + 0x2c8`. The calls are `sumChainIntoIterEIntoIterE` (3339), `deallocate` (3371, 3382) and `rawVecE_GrowOne` (3391). All are `HeapW` frames below their own `sp`, so the record words and `wloc` carry. The records' `EsAt` in the new memory then follows for `i < 2` from `wloc` and `Rest.kept.weights` (which B37 must re-establish anyway; `evec_esAt` exists), and for `i = 2` from `Static` of the new memory (`V.static` over `Fr.frame`). `bfs` is the same on both sides. The stores after 3395 (3396 to 3430, into the records area) are on the `SOut` path, which carries no records. Derivable.

### 2. Sufficiency

- **Callees B33 to B37.** These are `allocateFirstFit` (2960), `addScaled` (3003, 3015), `clmul`, `form_Evaluate` (3254), `deallocate` (3294, 3308, 3371, 3382), `sumChain` (3339) and `GrowOne` (3391). `ContractH`'s write set is `HeapW = MayWriteH`: own stack below the callee's `sp`, `Out`, the allocator's static, and heap words outside `Prot live own`. For sides 0 and 1, `wb ∈ live` (via `restOwn` in `sideOwn`/`loopOwn` and `perm`) and is never in a callee's `own` (`addScaled`'s is the target form's blocks, `deallocate`'s the freed form or selector or fingerprint buffer). With `sw_loc`/`wloc` pinning the pointer to `m(sp + 0x2c8)`, `WeightsAt`'s `EVecAtH` gives the `EsAt`. This is exactly `wtsKept_of`'s argument, now proved. For side 2, `HoldsTH.post` returns `env.Static m'` after every call, so the `∀ M, env.Static M → ...` form survives every callee with no frame reasoning at all. It needs only the frame word that holds the address.
- **Own stores.** Frame stores keep `Static` (`static_setMem_stack`). The fresh-block stores at 2967 to 2973 go into the block `allocateFirstFit` just returned, which is disjoint from `live`, so `wb` is untouched, and they lie in the heap below `staticLo` (`EnvH.layout`). The allocator-static stores (2968, 3297, 3311, 3374, 3385) are outside the static data (`alloc_ok`) and outside the heap. The totals stores hit `bt`, disjoint from `wb`. All of these keep both forms.

### 3. Weakest form

For `k < 2`, one equality between two frame words is the least that ties the pointer to the owned buffer, and the code establishes it (2758, 2770, 2879). For `k = 2`, the quantified form is exactly what `hD` and `static_data` give. A range form (`staticLo ≤ a`, `a + 16 ≤ staticHi`, plus `EsAt m`) would be no weaker in practice and would need frame-misses-static reasoning at every callee. The fact is not vacuous: `env.Static m0` holds (`Vx.st`). Neither conjunct asks more than the code gives.

### 4. Preservation sweep (every content fact after Cut.lean line 955)

| fact | line(s) | pin |
| --- | --- | --- |
| `MlCall.apart_*` | 955 to 958 | not content |
| `Kept.weights` (`WeightsAt`), `Kept.point` | 983 to 988 | `EVecAtH` owning `wb`, `bp` |
| `Kept.values`, `Mem.values` (`EsAt` at `m(sp+0x140)`, `x23`) | 988, 1036 | `BufLive live`, its `eBuf` in the cut's own list |
| `MemAt`, `ClaimsAt`, `BpAt`, `TotalsAt` | 990 to 1018, 1232 | `EVecAtH`/`ColumnClaimsAtH` owning `bm`, `bk`, `bb`, `bt` |
| `SlotAt` | 1009 | `BufLive` plus `eBuf` in `bpOwn` |
| `LayoutsAt` (`BusLayoutAtH`) | every cut | `PVecAtH` owning `bL`, header words on the frame |
| `RecordAt`'s `EVecAtH` and words `r .. r + 72` | 1204 to 1210 | owning `bf`; frame slots |
| `RecordAt`'s weights `EsAt` | 1208 | **now** `wloc` |
| `FormsAt`, `FormCapsAt` | 1220 to 1230 | nested `VecAtH` owning `bfm`; the cap words lie in the row buffers |
| `LoopAt.fsel`, `tsel` | 1299 to 1302 | `loopOwn`'s `eBuf` at `sp+0xf8`/`0x178`, within cap by `fsel_cap`, `tsel_cap` |
| `LoopAt.sw` | 1298 | **now** `sw_loc` |
| `LoopAt.words`, `fp`, `sw_end`, `SideHd` | | frame words (and `m0` values) |
| `AsForm.self` (two reads through `m(sp+0x3b0)`) | 1594 | forms' owned blocks; call cut |
| `AsForm.form`, `Pw.form`, `EvCall.form` (`FormAtH`) | | owning `bfb` |
| `EvCall.cols` (`x11 = m(x19 + 8)`, the caller's layout) | 1700 | `bl ⊆ live0`, kept by `Fr.frame`; consumed by the call |
| `ScCall.pre` (`OptEAtH` at `x15`) | 1480 | static `d_c96_2ea9ab91` (2321, 2324), stated only as "outside the heap"; consumed by the call at 2328 |
| `TryMapCall`, `FwCall`, `SelCall`, `ShCall` capture words | | frame |
| `OkOut.result`, `claims_cap` | 1437, 1446 | result slot, protected by `TranscSlotPre` |

The two weights facts were the only unpinned facts that must survive a callee or a store. The only other non-frame facts (`ScCall.pre`, `EvCall.cols`) sit at call cuts and are consumed by that call. The author's claim holds.

### 5. No collateral change

`Cut.lean` changes only `RecordAt` (the two conjuncts, `env`), `RecordsAt` and `LoopAt` (`env`, `sw_loc`), the `env` arguments at their uses, and two docstrings. No file under `Shared/Contracts/` is touched. The proof changes adapt, with one addition (N5).

### 6. Twins

`wloc_ok` is called in `records_fields` after the `beta` check (Lean: last two conjuncts, after `sb`) and in `loop_fields` between `sbeta` and `sw` (Lean order). `cut-wloc` moves the `k < 2` expectation by 16. Its log fails `records` at SInv/BInv/BOut/AsForm/Pw/EvCall and `sw_loc` at every loop cut on sides 0 and 1. SInv fails 2 of 4 (the side-2 states keep only record 2, as expected). `cut-wloc2` asks for side 2 in the heap. Its log fails `records` at every records cut (SInv 3 of 3, since record 2 is always present) and `sw_loc` at the count side's loop cuts. Both rc 1. Fibonacci: 31 patches, 0 failures. Capture 9951: 72 runs, 0 cut failures.

## Findings

**N1 (non-blocking), `campaign/faithful/wb2-defence.md` line 391, sweep bullet 4.** The bullet says "the `OptEAtH` slots at 1480 on the stack". `ScCall.pre`'s `x15` is `L.d_c96_2ea9ab91` (labels 2321, 2324), which is static data, and the cut states it only as 8-aligned and outside the heap. The same bullet's "`EvalCall`'s table pointer" is `EvCall.cols` (label 3254), read from the caller's layout (`bl ⊆ live0`), not from "the layout's owned blocks" (`bL`). No soundness effect, because both are call cuts consumed at the call. Failure scenario: a later reader trusts the sweep's text, moves a fact like `ScCall.pre` into a non-call cut, and assumes it is on the stack, so frame reasoning would keep it, when it actually needs `Static`.

**N2 (non-blocking), `Cut.lean` 1208 (`RecordAt`) and 1298 (`LoopAt.sw`), redundancy.** Each `EsAt` conjunct now follows from `wloc`/`sw_loc` together with `Rest.kept.weights` (sides 0, 1) or `Static m` from `Fr.frame` and `V.st` (side 2). Every cut that carries `RecordsAt` or `LoopAt` also carries `Rest` and `Fr`. Keeping both conjuncts is sound and saves consumers a lemma. Dropping them would shrink the statement. The author decides. Failure scenario: none for soundness; it is cost only, since every producer proves a fact twice.

**N3 (non-blocking), `Rv64mcFaithful/ProofF/Bus/VerifyBusBalance/SideWts.lean`.** The commit leaves an empty module that says "to be deleted". `lakefile.toml`'s glob `Rv64mcFaithful.+` still builds it, and nothing imports it. Delete it in this PR rather than leave a stub (rule: never commit what is dead). Failure scenario: the stub survives and later confuses the module map.

**N4 (non-blocking), `Cut.lean` lines 1198 to 1200 (`RecordAt` docstring).** "(`sp + 0x2c8`, stored at 2748 on)" reads as if `sp + 0x2c8` were written at 2748. What 2748 on (2758, 2770) stores is the records' pointer words, with values copied from `sp + 0x2c8`, which is set when the weights are allocated, before 534. Suggest: "records `0`, `1` copy the pointer at `sp + 0x2c8` (2758, 2770)". Failure scenario: a reader looks for a store to `0x2c8` at 2748 and finds none.

**N5 (non-blocking), `SideSelR5.lean` (`Vx.b32_step`).** This new wrapper restates `Vx.b32` in `side_step`'s premise shape. It goes beyond adapting to the statement change. It is harmless and proof-side only, but it belongs to the side-loop assembly, not to this amendment. Failure scenario: none. It is a scope note for the PR description.

**N6 (non-blocking), `contracts/bus_b2_cuts.py`, `wloc_ok`, side 2.** The twin checks only `STATIC <= a < ALLOC`. The Lean fact is "`[1]` at `a` in every `Static` memory", and the contents are already checked by the existing `es_at`. The proxy is acceptable, but `a == d_c16_4cbbd8ca`'s address is what the code gives and would be a sharper check. It would also catch a pointer into some other static word that happens to hold `1, 0` on the fuzzed runs. Failure scenario: a miscompiled pointer into another static `[1]` passes the twin.
