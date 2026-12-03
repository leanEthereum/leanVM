# Wave F3 defence: F's remaining contracts, `powers`, `stack_offsets`, the drafted F3 contracts

- **Worktree / branch:** `leanVM-t9`, `formal/rv64mc-faithful-wf3`, from `d96fc00ea`, with the faithful branch (`f05762829`) and `formal/rv64mc-faithful-wf2` (the F2 review fixes, `d40eb6a705`) merged.
- **Head:** `f671125ee2` (review round 1: C1, M1, minors 1 to 6) is the last commit reviewed; this file's commit (review round 2's small items, the drafts `StackPointC` and `StackClaimsDropC` frozen with their fuzz evidence, `ExtendClaimsC` drafted) follows it, its hash in the coordinator's message.
- **Commits, oldest first:** `0cd273a88b` (the five contracts frozen), `d76389af93` (`ScalerNew.unrolled` split), `9c35ba1f04` (`powers` at the image), `08083cacb6` (defence so far), `3c23e7f477` (`StackOffsetsPre` fixed), `c3bb430bba` (ScalerNew uses Shared's `gsn`), `f671125ee2` (review round 1: C1, M1, minors 1 to 6), then review round 2's commit (section 1c).
- **Brief:** the coordinator's track-F brief (fix `StackOffsetsC`, prove `stack_offsets` and the rest of F3, remove one `gsn`), then the review of F3's statements (`review-wf3-statements.md`: C1, M1, minors 1 to 7).

## 1. Frozen contracts

`StackOffsetsC`, `PowersC`, `EqKernelC` (alloc, `ContractTH`), `EqAboveC`, `MultilinearEvalEC` (scoped, `ScopedTH`), frozen at `0cd273a88b`, with two statement changes since: `StackOffsetsPre` at `3c23e7f477` and `MultilinearEvalEPre` in the commit of review round 1 (both below). Over `Shared/Repr/Multilinear.lean` (`PlacementAtH`, `StackWeightAtH`, `StackClaimsAtH`, `UsizeSliceH`, `KeptH`, `SlotH`, `SlotOut`, `FreshBufs`) and `Shared/Lemmas/MultilinearArgs.lean` (`KeptH.zero`, `KeptH.of_block`, `KeptH.of_stack`, `KeptH.mono`, `SlotH.mono`, `UsizeSliceH.of_usizeVecAtH`).

Checked against `WFcommon`'s rules: pointer conditions only in the nonempty case; doubleword reads aligned; every region read across allocations `KeptH` and, for loads, a window fact (`ESliceH`/`UsizeSliceH`'s `inWindow`, `ReadOk` on the placement); loops test before reading; every slice a post restates is apart from every slot the function writes (the rule C1 broke, now held by all three contracts with a slot and slices: `StackOffsetsPre`, `EqKernelPre`, `MultilinearEvalEPre`; `EqAboveC` and `PowersC` write no slot over an input). Two Rust panics the Model does not have are excluded in `Pre`: `eq_above` at `variables > len`, `eq_kernel` at 64 coordinates or more; their discharges are owed by the callers and listed in `status.md`'s notes (review minor 1). A `capacity_overflow` is a stop without `Room` only at the image's allocator (review minor 5): said in both modules' docstrings.

**Which Python line checks which Lean conjunct** (`contract-fuzz/contracts/field_f3.py`):

| contract | Lean conjunct | Python |
| --- | --- | --- |
| all alloc/scoped | `own = []` | capture's `alloc`/`scoped` shapes own nothing; `slot_h` and `kept_h` take `own = []` |
| `StackOffsetsPre` | `SlotH … 32`, `UsizeSliceH`, `KeptH`, apartness | `slot_h(c, a, 32)`, `usize_slice` (alignment, window, below the stack limit or at or above `sp`, nonempty only; `len` is `a2`, elements are words, the end bound follows from the window), `kept_h(c, p, 8 n)`, `apart` |
| `PowersPre` | `SlotH … 24` | `slot_h(c, a, 24)` |
| `EqAbovePre` | `PlacementAtH` (read), alignment, `ReadOk`, `KeptH` (placement), `ESliceH`, `KeptH` (point), `variables ≤ len` | `a % 8`, `read_ok(c.sp, a, 16)`, `kept_h(c, a, 16)`, `eslice`, `kept_h(c, p, 16 n)`, `peek(a) <= n` |
| `EqKernelPre` | `SlotH`, `ESliceH`, `KeptH`, apartness, `len < 64` | `slot_h(c, a, 24)`, `eslice`, `kept_h`, `a + 24 <= p or p + 16 n <= a`, `n < 64` |
| `MultilinearEvalEPre` | `SlotH`, `ESliceH` and `KeptH` of each slice, the two apartness conjuncts | `slot_h(c, a, 24)`, `eslice`/`kept_h` twice, `slot overlaps the table`, `slot overlaps the point` |

### Frozen statement changed: `StackOffsetsPre` (approved by the coordinator)

**What.** `StackOffsetsC` was false as frozen at `0cd273a88b` (found by the proof worker, a hand argument, then a run): `StackOffsetsPre` did not keep the 32-byte result slot apart from the sizes slice; both may lie in the caller's stack, the code stores the header and the `log2` after its last read of the sizes, and the post's `UsizeSliceH … m'` then fails. Before:

```lean
def StackOffsetsPre (env : EnvH) (ns : List Nat) (live own : List Hole) (_τ : Nat) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  own = [] ∧ SlotH live own (regs .x2) (regs .x10) (GenF.Layouts.Vec.byteSize + usizeBytes) ∧
    UsizeSliceH env (regs .x2) (regs .x11) (regs .x12) ns m ∧
    KeptH env live own (regs .x2) (regs .x11) (usizeBytes * ns.length)
```

After (one conjunct added, `EqKernelPre`'s shape; nothing else in the file changed but the docstring):

```lean
def StackOffsetsPre (env : EnvH) (ns : List Nat) (live own : List Hole) (_τ : Nat) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  own = [] ∧ SlotH live own (regs .x2) (regs .x10) (GenF.Layouts.Vec.byteSize + usizeBytes) ∧
    UsizeSliceH env (regs .x2) (regs .x11) (regs .x12) ns m ∧
    KeptH env live own (regs .x2) (regs .x11) (usizeBytes * ns.length) ∧
    (ns = [] ∨ (regs .x10).toNat + (GenF.Layouts.Vec.byteSize + usizeBytes) ≤ (regs .x11).toNat ∨
      (regs .x11).toNat + usizeBytes * ns.length ≤ (regs .x10).toNat)
```

**Why.** Callers pass a heap buffer for the sizes and a stack slot for the result (`capture.py`'s call sites: `BusLayout`, `BuildLayout`), so the conjunct costs them an `omega` over the heap/stack split. Rejected: stating the post's slice only when apart (it would make the post conditional for every caller), or stating it over `m` (a caller chaining calls needs it at `m'`).

**Claims.** (1) With the conjunct, the counterexample's states are excluded and no caller's state is. (2) The Python `pre` checks every Lean conjunct: `own = []` (capture has no owned blocks for this contract; `slot_h` is `SlotH` at `own = []`), `SlotH` (`slot_h`), `UsizeSliceH` (`usize_slice`: alignment, window, below the stack limit or at or above `sp`, all in the nonempty case; the length word is `a2` itself and the elements are read words, so `len = |ns|` and `ns[k] < 2^64` hold by construction, and `ptr + 8 |ns| < 2^64` follows from the window), `KeptH` (`kept_h`), the new apartness (`apart`, 32 bytes for `Vec.byteSize + usizeBytes`).

**Evidence.**

- Unit negative control, `contract-fuzz/stack_offsets_unit.py`, which calls `StackOffsetsC.pre` and `post` of `contracts/field_f3.py` on states built over a fresh image heap and runs the image's `stack_offsets` (log `run_stack_offsets_unit_9801.log`): `python3 -I campaign/faithful/contract-fuzz/stack_offsets_unit.py $PWD/campaign/faithful/contract-fuzz out/genF.elf`, rc 0:

  ```
  overlap (same address): frozen Pre holds; fixed Pre slot overlaps the sizes slice; run ret; post sizes changed
  overlap (slice inside the slot): frozen Pre holds; fixed Pre slot overlaps the sizes slice; run ret; post sizes changed
  apart: frozen Pre holds; fixed Pre holds; run ret; post holds
  summary: as expected
  ```

- Capture on all twelve fixtures (honest, flipped, truncated, and one random flip each, 72 runs, with the fixed `pre`), `python3 -I campaign/faithful/contract-fuzz/capture_f3.py --contracts stack_offsets,powers,eq_above,eq_kernel,mle_e --flips 1 --seed 9802 --jobs 8 <the 36 fixture files>` (log `run_capture_f3_9802.log`), rc 0, last line: `summary: … 72 runs, 4937 calls checked, 0 failures (Pre 0, other 0), 0 shadow/ABI errors, … StackOffsetsC 120 calls, Pre fails 0, other failures 0)`. The callers' sites (`BusLayout`, `BuildLayout`: slot in the caller's stack, sizes in a heap block) all meet the new conjunct.
- `lake build Rv64mcFaithful.ProofF.Shared.Contracts.Multilinear`: rc 0, no warning from the module.

### Frozen statement changed: `MultilinearEvalEPre` (review round 1, C1)

**What.** `MultilinearEvalEC` was false as frozen: the 24-byte `Result` slot at `a0` could overlap the table or the point (both in the caller's stack, or in one block in use), the code stores the `Result` at the slot on return, and the post restates both slices. Counterexample (the reviewer's, now unit states in `f3_states.py`): `a0 = a1 = 0xbffff040`, `mle = [(5, 7)]`, `pt = []`; the `Ok` tag overwrites `mle[0]`. Before:

```lean
def MultilinearEvalEPre (env : EnvH) (mle pt : List E) (live : List Hole) (_τ : Nat) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  SlotH live [] (regs .x2) (regs .x10) GenF.Layouts.ResultE.byteSize ∧
    ESliceH env (regs .x2) (regs .x11) (regs .x12) mle m ∧
    KeptH env live [] (regs .x2) (regs .x11) (GenF.Layouts.E.byteSize * mle.length) ∧
    ESliceH env (regs .x2) (regs .x13) (regs .x14) pt m ∧
    KeptH env live [] (regs .x2) (regs .x13) (GenF.Layouts.E.byteSize * pt.length)
```

After (two conjuncts added, `EqKernelPre`'s shape, the reviewer's text):

```lean
def MultilinearEvalEPre (env : EnvH) (mle pt : List E) (live : List Hole) (_τ : Nat) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  SlotH live [] (regs .x2) (regs .x10) GenF.Layouts.ResultE.byteSize ∧
    ESliceH env (regs .x2) (regs .x11) (regs .x12) mle m ∧
    KeptH env live [] (regs .x2) (regs .x11) (GenF.Layouts.E.byteSize * mle.length) ∧
    ESliceH env (regs .x2) (regs .x13) (regs .x14) pt m ∧
    KeptH env live [] (regs .x2) (regs .x13) (GenF.Layouts.E.byteSize * pt.length) ∧
    (mle = [] ∨ (regs .x10).toNat + GenF.Layouts.ResultE.byteSize ≤ (regs .x11).toNat ∨
      (regs .x11).toNat + GenF.Layouts.E.byteSize * mle.length ≤ (regs .x10).toNat) ∧
    (pt = [] ∨ (regs .x10).toNat + GenF.Layouts.ResultE.byteSize ≤ (regs .x13).toNat ∨
      (regs .x13).toNat + GenF.Layouts.E.byteSize * pt.length ≤ (regs .x10).toNat)
```

**Why.** All four call sites pass a slot in their own frame and heap slices (the review), so the conjuncts cost an `omega`. **Claims.** The counterexample states and the one-block variant are excluded; no captured call is. **Evidence.** Below (section 1b); `lake build Rv64mcFaithful.ProofF.Shared.Contracts.Multilinear Rv64mcFaithful.ProofF.Shared.Lemmas.MultilinearArgs`: rc 0, no warning from either module.

### 1b. Fuzz obligations of the review (M1), for all five contracts

`contract-fuzz/f3_states.py` (new) runs constructed states on the image and checks each contract's own `pre`, then where it holds the post plus the frame (no word of the caller's stack region or the blocks in use changed outside `Out`) and `hi ≤ τ + D` (`alloc`) or `≤ τ` (`scoped`) on a return, and the exact stop (`stop_exact`, `Room` at the state's `τ`) on a halt. From `formal/rv64mc`, `python3 -I campaign/faithful/contract-fuzz/f3_states.py $PWD/campaign/faithful/contract-fuzz out/genF.elf <mode> [MUT]`:

- `unit` (`run_f3_states_unit_9901.log`), rc 0: `states 44, pre held 31, returns 28, stops 3, unsound 0, pre verdict wrong 0`. The reviewer's states (the C1 counterexamples A to C and the one-block variant, rejected; `multilinear_eval`'s `Err` exits at `n = 64, t = 1`, `t = 3, n = 2`, `t = 0, n = 0`; empty `stack_offsets` at pointers `8` and `3`; sizes `65, 64, 130` for the masked shift; `eq_above` at `d = 0`, empty, `variables = 70`, the excluded panic; `eq_kernel` at `n = 0, 1, 3, 9` and the excluded `n = 64` and overlap; `powers` at `0, 1, 5` and past `isize::MAX`, which stop; a `powers` slot in a heap hole, rejected; six `stack_point` states for the drafted `StackPointC`, below), each with its expected `pre` verdict.
- `Pre` mutations, each caught on the unit states (rc 1, unsound states): `f3-so-noapart` 2, `f3-eqk-noapart` 1, `f3-mle-noapart` 3, `f3-eqa-nov` 1, `f3-pow-hole` 1 (`run_f3_states_unit_mut_<m>_9902.log`).
- `stops` (`run_f3_states_stops_9903.log`), rc 0: `states 26, pre held 26, returns 17, stops 9, unsound 0`: a heap whose only hole is its last `room` bytes, for all five functions, including the mid-run failures (`eq_kernel` `n = 9` with room for the result but not the `Scaler` table, `multilinear_eval` `t = 1024` likewise) and the `Err` exit with no room (`P = 0`, it returns). Stop mutation `f3-stop-P` (`Room` at a quarter of the peak), rc 1, caught at 5 of the 9 stops (`run_f3_states_stops_mut_f3-stop-P_9904.log`): only at a stop whose room is at least `P/4 + 16`, and none of `powers`' or `eq_above`'s stops had one (review round 2). Round 2 adds `powers` at room 64 (`n = 8`, `P = 128`) and 512 (`n = 64`, `P = 1024`) and `eq_above` at room 64 (`d = 8`) and 512 (`d = 64`), each with `P/4 + 16 ≤ room < P`; the rerun is in section 1c.
- `random 3500 9907` (`run_f3_states_random_9907.log`): rc 0, `states 17500, pre held 13281, returns 13281, stops 0, unsound 0`; `Pre` held at 2,769 (`stack_offsets`), 3,168 (`powers`), 2,271 (`eq_above`), 2,732 (`eq_kernel`) and 2,341 (`multilinear_eval`) states, at least 2,000 each. Each state draws the slot and the slices from the caller's stack and three blocks in use, in a small window so that they often overlap, rarely from the callee's stack, the hole or an unaligned address; random lengths (empty included, `multilinear_eval` with a mismatched table size, `eq_kernel` at 64) and contents. Its mutation check, `random 300 9906 f3-mle-noapart`: 15 unsound states, rc 1 (`run_f3_states_random_mut_f3-mle-noapart_9906.log`).
- Capture on the twelve fixtures with the C1 fix: `capture_f3.py --contracts stack_offsets,powers,eq_above,eq_kernel,mle_e --flips 1 --seed 9908 --jobs 6 <36 fixtures>`, rc 0: `72 runs, 5051 calls checked, 0 failures (Pre 0, other 0) … MultilinearEvalEC 550 calls, Pre fails 0` (`run_capture_f3_9908.log`).

### 1c. Review round 2: `StackPointC` and `StackClaimsDropC` frozen with their evidence, `ExtendClaimsC` drafted

The round-2 review found both drafts fit as statements, owing fuzz evidence; with this commit they count as frozen.

- **`StackClaimsDropC`** (`ProofF/Drop/DropGlueVecStackClaimsDefs.lean`): `drop_glue::<Vec<(StackWeight, E)>>`, consume, `VecPairsDropC`'s shape over `StackClaimsAtH` (`HdrAtN`, `bs.Nodup`, `bs ⊆ own`; post `DropPost`, `P = D = 0`, never stops). The code tells the variants by the tag word's sign and value; `PlacedRing`'s untagged word is its point's capacity, below `2^60` by `VecAtH`'s `ptr + 16 cap < 2^64`, so the signed test agrees with `StackWeightAtH`. **Representation change (coordinator, from T3):** `StackWeightAtH`'s `RingWeight` is now T's `RingWeightAtH M a pt cs bp bc` (`EVecAtH` of the point and of the coefficients at `RingWeight.point`, `.coefficients`), copied verbatim from `Shared/Contracts/VecRuntime.lean` at `2c4ca03d4b` (`wt4`) into `Shared/Repr/PendingRingWeight.lean` (namespace `Shared.Pending`), owned blocks `bp ++ bc` (`RingWeightOwnsH`); `RingWeightVecsH` is gone. The meaning is unchanged (the same two `EVecAtH`, the point's blocks first). To switch to an import when T's commit lands.
- **`StackPointC`** (`Shared/Contracts/StackPoint.lean`): `Placement::stack_point(&self, point, stack_log)`, alloc, `stackPointP n d = allocP (16 d) + allocP (16 (n + d))`, `d = stack_log - variables`. ABI: `a0` sret, `a1` `&Placement`, `(a2, a3)` the point, `a4` `stack_log`. `Pre`: `SlotH`, `PlacementAtH` aligned, `ReadOk` and `KeptH`, `ESliceH` and `KeptH` of the point (`concat` reads it after the selector's allocation), `variables ≤ stack_log` (owed, `status.md`), the slot apart from the placement and a nonempty point. Docstring now says that `16 d` and `16 (n + d)` at most `2^63 - 1` hold only at the image's allocator (a larger request has no `Room`, so its stop is the contract's).
- **Fuzz of both** (`contracts/field_f3b.py`, `capture_f3b.py`, `f3_states.py`'s `sp` and `scd` states): capture `--contracts stack_point,stack_claims_drop --flips 1 --seed 9812`, rc 0, `1768 calls checked, 0 failures` (`run_capture_f3b_9812.log`); `f3b-sp-sel` caught on two fixtures (`run_capture_f3b_mutation_f3b-sp-sel_9813.log`), `drops-own-short` on two (`..._drops-own-short_9813.log`). Constructed states: `unit` rc 0, `states 70, pre held 50, returns 44, stops 6, unsound 0, pre verdict wrong 0` (`run_f3_states_unit_9931.log`; the 1b states plus 6 `stack_point`, 14 drop and 12 `extend_desugared` states); `stops` rc 0, `states 66, pre held 66, returns 31, stops 35, unsound 0` (`run_f3_states_stops_9933.log`; the 1b states, the four new `powers` and `eq_above` ones, 21 `stack_point` states at rooms below, between and at its two allocations, and 13 `extend_desugared` ones); `random 3500 9927`, rc 0, `states 24500, pre held 17989, unsound 0`, `Pre` held at 2,066 `stack_point` and 2,751 drop states (the others as in 1b: 2,799, 3,145, 2,193, 2,727, 2,308) (`run_f3_states_random_9927.log`). The drop's states check `DropPost` on the allocator's hole list (each owned block inside a hole, every other block in use outside all) and the frame over the caller's stack and the blocks not owned; they cover every weight variant, empty vectors, spare capacity, the header in the caller's stack or inside a block not owned, and the excluded headers (inside its own buffer or a point's), `len > cap` and a wrong block size. Mutations: `Pre` mutation `f3b-sp-noapart` (the slot-apart-from-the-point conjunct dropped) caught, unit rc 1 (1 unsound, 1 verdict wrong, `run_f3_states_unit_mut_f3b-sp-noapart_9922.log`) and random rc 1 (13 unsound, `run_f3_states_random_mut_f3b-sp-noapart_9928.log`); `drops-own-short` caught, unit 9 and random 352 unsound (`..._drops-own-short_9922.log`, `..._9928.log`); `f3b-sp-P` caught by the unit states (`run_f3_states_unit_mut_f3b-sp-P_9902.log`); stop mutation `f3-stop-P` rerun, rc 1, 16 unsound stops (`run_f3_states_stops_mut_f3-stop-P_9934.log`): every stop with room at least `P/4 + 16`, now including `powers` at 64 and 512 and `eq_above` at 64 and 512, and 7 `stack_point` stops (`ExtendClaimsC`'s `stop` does not take this mutation).
- **`ExtendClaimsC`** (draft, `Shared/Contracts/ExtendClaims.lean`, for a statement review): `extend_desugared` over `column_claims.iter().filter_map(|c| c.on_stack(&layout))`, exact-stop `ContractXTH`, alloc. `Pre`: `HdrH` of `self`, `StackClaimsAtH` owning `own` (distinct); the iterator (8-aligned, readable) with `end = ptr + 48 n`; the claims' array (`ClaimArrH`, readable, kept, apart from `self`'s header); the layout (`LayoutAtH`, 8-aligned, readable 192 bytes, kept, apart from the header); every block of the claims' points and of the layout in use, not owned, apart from the header; every placement a claim names fits `stack_log` (`stack_point`'s panic, owed). `Fail`: a claim's column at or past `placements.len()` (exactly the code's `panic_bounds_check`; the Model's `getD` skips), with `¬ Fail` in `Post`; the Model lemma that it is unreachable on decodable input is owed to track E (`status.md`). `Post`: `self` is `cs ++ claims.filterMap (Model.onStackRust l)`, owning `bufs` fresh or recycled, the live set `bufs ++ live.diff own` up to order, the capacity `capTo` of the entry's for the new length. `P = D = extendP`: `growsP 80` to the new length plus each claim's `stackPointP`. L's `TermAtH` to `LayoutAtH`, `OptPlacementAtH`, `HdrH`, `growsP`, `capTo` are copied verbatim from `d8db14c30f` (`wl1b`) into `Multilinear/Pending.lean`. Fuzz: capture `--contracts extend_claims --flips 1 --seed 9815` on the 36 fixtures, rc 0, `72 runs, 12 calls checked, 0 failures` (one call per fixture that reaches `walk`; `run_capture_f3b_ext_9815.log`); mutation `f3b-ext-cap` (the capacity expected one past `capTo`) caught at all 3 calls of 3 fixtures (`run_capture_f3b_mutation_f3b-ext-cap_9816.log`); constructed states (`ext`, in `unit` and `stops`): nothing to push, pushes from capacity 0, `None` placements skipped, a full vector regrowing (its old buffer freed), spare capacity, `d = 0`, the three `Fail` stops (first claim, after pushes, no placements), and rejected: `variables > stack_log`, the header inside the claims or the layout; `f3b-ext-cap` caught at all 6 returning `ext` unit states (`run_f3_states_unit_mut_f3b-ext-cap_9932.log`); in `stops`, rooms 16 to 480 stop, 560 and up return, and the three `Fail` states stop at every room, all exact. Owed before freezing: a random-state mode for it.

### 1d. Review round 3: `ExtendClaimsC`

- **R3-1 (coordinator's decision): the post restates the claims' array and the layout.** `ExtendClaimsPost` now ends with `ClaimArrH m' (m.getMem (regs .x11)) claims cbs ∧ LayoutAtH m' (m.getMem (regs .x11 + 16#64)) l bc lbs`. For that the blocks the claims and the layout own (`cbs`, `bc`, `lbs`) are the contract's ghost arguments (`∀ cs claims l cbs bc lbs`), no longer existentials of `Pre`, and `ptr`, `lp` are the iterator's words at entry (`let` in `Pre`, `m.getMem` in `Post`), so that `Post` names the same objects. Nothing else changed. `lake build Rv64mcFaithful.ProofF.Shared.Contracts.ExtendClaims`: rc 0.
- **R3-4: what `ExtendClaimsC.pre` checks.**

| Lean conjunct | Python |
| --- | --- |
| `HdrH` | `hdr_ok(c, a, 24, own)` |
| `StackClaimsAtH … own`, `own.Nodup` | `StackClaimsDropC.blocks` (each header's `len ≤ cap`, `ptr + sz cap < 2^64`, the buffer's block), `blocks_ok` (distinct, in use at their sizes) |
| iterator aligned, `ReadOk 24`, `end = ptr + 48 n` | `it % 8`, `read_ok(c.sp, it, 24)`, `(end - ptr) % 48` |
| `ClaimArrH` | read word by word (`read`): columns and values are words; the points' `Vec<E>` headers through `vec_blocks` |
| the array's alignment, `ReadOk`, `KeptH`, apartness (nonempty) | `ptr % 8`, `read_ok`, `kept_h`, `self header overlaps the claims` |
| layout aligned, `ReadOk 192`, `KeptH`, apartness | `lp % 8`, `read_ok(c.sp, lp, 192)`, `kept_h(c, lp, 192)`, `self header overlaps the layout` |
| `LayoutAtH m lp l bc lbs` | only what the code reads: the placements' `Vec` at `Layout.placements` (each element's tag `0` or `1`, its `variables` and `index`), its buffer's block, and `stack_log`. The rest of `LayoutAtH` (the tables, the bus blocks, the other logs and their blocks) is not checked: the code never reads it, and `Post`'s `LayoutAtH m'` of it follows from the frame, which the states check word by word over the layout and every block not owned |
| every block of `cbs.flatten ++ lbs` in use, not owned, apart from the header | the points' and the placements' blocks: `c.cap.live`, `not in own`, apartness (of `lbs`, only the placements' buffer, as above) |
| `variables ≤ stack_log` for each named placement | `placement variables … above stack_log` |

- **R3-2: random mode** (`f3_states.py random N SEED only=ext`, `go_ext_random`), covering the review's six points: (1) the header, the claims' array and the layout each in the caller's stack or inside a spare block in use not owned, rarely the callee's stack, a hole or unaligned, and the header overlapping the array, the layout, the first point's buffer or the placements' buffer; (2) `self` empty, full (`extra = 0`), with spare capacity, holding `Eq`, `Ring` and `PlacedRing` weights; (3) up to 5 placements, `None` with probability 0.3, `variables` up to `stack_log` and rarely above it, `stack_log` up to 8 or 63 to 70, up to 13 claims with columns in range or at or past the placements' length in any position, empty points (dangling), enough pushes for several regrowths; (4) half the states on a heap whose only hole is its last `room` bytes, `room` uniform in multiples of 16 up to 4784, so that the run stops between allocations, with and without a later `Fail`; (5) on a return, the post (old elements word for word across a regrowth, the pushed claims against `stack_point`'s port, the capacity pin), the frame over the caller's stack (the layout and the array included when they live there) and every block not owned (the spare block, the points, the placements), `hi ≤ τ + D`, and the live set: `live_post` checks that the Lean's `bufs` (every block `StackClaimsAtH` owns at the return, `lean_bufs`) and the entry's blocks not owned tile `[BOT, TOP)` exactly with the allocator's hole list, which is `live'.Perm (bufs ++ live.diff own)`, and that each of `bufs` was not in use or was owned (provenance); on a halt, the exact stop. `random 3500 9953 only=ext`, rc 0: `states 3500, pre held 2047, returns 1031, stops 1016, unsound 0, pre verdict wrong 0` (`run_f3_states_random_ext_9953.log`, after round 4's follow-ups: the post also compares every buffer `self` owned at entry word for word after the call, and the header lands on the claims' array in 8% of the states).
- **R3-3: mutations**, each on `random 500 9942 only=ext`: `Pre` mutation `f3b-ext-noapart` (the header-apart-from-the-claims conjunct dropped): its random signal is weak (a header written over a claim usually breaks the claim's own `Vec` header, which `Pre` rejects anyway; 1 unsound at seed 9942 in the round-3 run, 0 in `run_f3_states_random_ext_mut_f3b-ext-noapart_9954.log`), so round 4 adds the deterministic unit state `ext self header on the second claim` (the header over the second claim's column and value, which stay a valid claim; ample room; one push): `unit` rc 0 rejects it (`run_f3_states_unit_9951.log`, `states 71, …, unsound 0`), `unit f3b-ext-noapart` rc 1 with 2 unsound and 2 verdicts wrong, that state among them (`run_f3_states_unit_mut_f3b-ext-noapart_9952.log`); `Fail` mutation `f3b-ext-fail-lt` (`<` for `≤`), rc 1, 59 unsound (stops at `column = len` judged without `Fail`); stop mutation `f3-stop-P` (`Room` at a quarter of `extendP`), rc 1, 7 unsound; `f3b-ext-cap`, rc 1, 143 unsound (every return); and a control of the live-set check, `f3b-ext-bufs-short` (the last of the Lean's `bufs` dropped), rc 1, 136 unsound (`live set and holes do not tile the heap`). Logs `run_f3_states_random_ext_mut_<m>_9942.log`.

### 1e. Frozen statement changed: `StackPointPre` gains `OffFree` for the point (approved by the coordinator)

**What.** `StackPointC` could not be proved from `ConcatSliceEC` as frozen (found by the `stack_point` proof worker, no commit): at the `concat` call, `ConcatSliceEC`'s `Pre` asks `OffFree env live ptr (16 n)` of each nonempty slice, and `StackPointPre` gave the point only `KeptH`, which is pointwise and does not imply it. A point spanning two adjacent blocks in use, or straddling the heap's bottom from the input window, is `KeptH` and not `OffFree`. Concrete state: image allocator, `live = [⟨0x20000010, 16⟩, ⟨0x20000000, 16⟩]`, `own = []`, a 2-element point at `0x20000000`, placement and slot in the caller's stack, `d = 0`: `StackPointPre` and `HeapPre` hold, `ConcatSliceEC`'s `Pre` fails. `StackPointC` was not false (Rust's slices lie in one allocation), but it did not compose. Round 2's "its `OffFree` from `KeptH`" step was wrong (correction line in `review-wf3-statements.md`). One conjunct added after the point's `KeptH`, the docstring updated:

```lean
    (pt = [] ∨ OffFree env live (regs .x12) (GenF.Layouts.E.byteSize * pt.length)) ∧
```

**Why this fix.** The alternative weakens T's `ConcatSliceEC` (another track's frozen contract and its callers). The only caller, `extend_desugared`, passes a claim's `Vec<E>` point, one block in use not owned; the cost there is a lemma, now proved in `Shared/Contracts/ExtendClaims.lean`: `EVecAtH.offFree` (a `Vec<E>` whose blocks are in `live` has its elements in one block of `live`) and `ExtendClaimsPre.point_offFree` (under `ExtendClaimsPre`, claim `k`'s point is `OffFree`, at exactly the address the code passes), axioms `[propext, Classical.choice, Quot.sound]`, pinned. `ExtendClaimsPre` is unchanged.

**Did any other F contract make the same step?** No. Of F's callees' contracts only `ConcatSliceEC` asks `OffFree` (of each slice, and through `SretOk` of its slot, which `SlotH` gives: a single block or the caller's stack); the other contracts that use it (`ConcatVecEC`, `FromElemOptEC` in `Shared/Contracts/Runtime.lean`, `TranscSlotPre`, Merkle's `InputOk`) belong to functions no F function calls; F's own `Pre`s (`Multilinear.lean`, `Field.lean`, `StackPoint.lean`, `ExtendClaims.lean`, the drop) never mention it. The callees of F's functions (from the templates): `allocate_first_fit`, `deallocate`, `memset` (`MemsetH`/`MemsetGH`: `DstOk`), `memcpy` (`MemcpyGH`: `ReadOk`, `DstOk`, apartness), `eq_eval` (`EqEvalC`), `clmul`, `grow_one`, `do_reserve_and_handle`, `E::mul`, `Scaler::new`, `stack_point`, `concat`, the panics and `halt`; only `stack_point` calls `concat`.

**Evidence.** Python `StackPointC.pre` checks the conjunct (`off_free`, nonempty points). Negative controls, unit states `sp point across two adjacent blocks` and `sp point across the heap bottom` (rejected) and `sp point in one block` (holds): `unit` rc 0, `states 74, pre held 51, unsound 0, pre verdict wrong 0` (`run_f3_states_unit_9961.log`); `unit f3b-sp-nooff` (the conjunct dropped) rc 1 with exactly those 2 verdicts wrong (`run_f3_states_unit_mut_f3b-sp-nooff_9962.log`; the states still return with the post holding, since `concat` itself works on such a slice: the conjunct is for the composition, not the code). Random mode with 8% of nonempty points placed across a block boundary or the heap's bottom: `random 3500 9963 only=sp`, rc 0, `pre held 1967, returns 1967, unsound 0` (`run_f3_states_random_sp_9963.log`). Capture on the 36 fixtures: `capture_f3b.py --contracts stack_point --flips 1 --seed 9964`, rc 0, `1620 calls checked, 0 failures (Pre 0, other 0)`: no captured call is rejected (`run_capture_f3b_sp_9964.log`). `lake build Rv64mcFaithful.ProofF.Shared.Contracts.ExtendClaims` (imports `StackPoint`): rc 0.

## 2. Proofs

- `eq_above` (`d837343e46`, by the proof worker): `Multilinear.EqAbove.total_image (env) (hae : env.alloc = AllocEnv.image) (hd : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data) (hn : 368 ≤ need) : EqAboveC env (liftProg GenF.fns) GenF.Idx.Verifier.Multilinear.Placement.EqAbove need`, from `total` (template, `L.WF`, the allocator's static address, `hae`, `AffSpecT`, `EqEvalC`, `DeallocSpecTC`, `AbortsH` of `capacity_overflow` and `slice_index_fail`, `HaltH`; need `96 + needE`); axioms `[propext, Classical.choice, Quot.sound]`, pinned; no heartbeat raise (largest `entryT`, then `entry`, `tailB2`). Parts in `Multilinear/EqAbove/` (`Cut`, `Entry`, `EntryT`, `Loop`, `TailB`, `TailZ`). Helpers for `Shared/` later: `eslice_frame`, `eslice_drop`, `kept_not`, `placement_frame`, `placement_keep`, `frame_stack`, the saved-register lemmas (`pro`, `pro_saved`, `keep_frame`, `keep_below`), `readOk16`, `eqEval_ne_none`, `not_room`.
- `stack_offsets` (`a07bd394df`, by the proof worker): `Multilinear.StackOffsets.total_image (env) (hae : env.alloc = AllocEnv.image) (hn : 80 ≤ need) : StackOffsetsC env (liftProg GenF.fns) GenF.Idx.Verifier.Multilinear.StackOffsets need`, from `total` (template, `L.WF`, the allocator's static address, `AffSpecT`, `MemsetH`, `HaltH`; need `80 + needM`); axioms `[propext, Classical.choice, Quot.sound]`, pinned. Every declaration under the default heartbeat limit (none raised). The `panic_bounds_check` at label 54 is unreachable (the index stays below `n`). Parts in `Multilinear/StackOffsets/` (`Cut`, `Entry`, `EntryT`, `Max`, `Inner`, `Loops`, `Log`, `Fin`); the legacy `StackOffsetsW.Vals` is imported. Helpers for `Shared/` later: `WordsAt.frame`, `ofNat_sub_one`, `ofNat_sub8`, `ofNat_of_toNat`, `foldl_max_lt`, `big_lt`, `step_skip`, `step_hit`, `St.keep`. Rebuilt after merging faithful `ac1f213139` (merge `a1e7e51e56`): `StackOffsetsImage`, `PowersImage`, `ScalerNew`, `ExtendClaims`, `DropGlueVecStackClaimsDefs`, rc 0.
- `powers` (`9c35ba1f04`): `Field.Powers.total_image env hae hd (hn : 384 ≤ need) : PowersC …`, closed (open: `env.alloc = AllocEnv.image`, `clmul`'s mask). Heartbeats: `entry` 127,177; `entryT` 329,875 (raised to 500,000: one run over the inlined allocation, 2 calls); `step123` 71,948; `fin130` 155,795; the rest under 13,000. New `Shared/Lemmas/StackWords.lean` (`gsn`, `getMem_setMem_below`, `VecAtH.move`); `ScalerNew/Cut.lean`'s copy of `gsn` removed at `c3bb430bba` (ScalerNew rebuilt, rc 0).
- `ScalerNew.unrolled` split (`d76389af93`, cherry-picked to `wf2` as `d2d3da7d24`): `part57` 185,601, `part137` 445,995, `part180` 421,447 heartbeats, over the cuts `C137`, `C180`.

## 3. Review round 1: what was done for each finding

- **C1**: fixed (section "Frozen statement changed: `MultilinearEvalEPre`").
- **M1**: section 1b (unit states with expected verdicts, `Pre` and stop mutations, stop states with `Room` at `τ`, the unvisited paths, a random-state mode for all five), and the conjunct table of section 1.
- **M2**: the coordinator is told (tracks B, K, L, W must take `StackOffsetsPre`'s fifth conjunct and `MultilinearEvalEPre`'s two new ones; `Bus/Pending.lean` on `wb2` copies the old `StackOffsetsPre`).
- **Minor 1**: `status.md`'s notes list the excluded panics and who owes them. **Minor 2**: `status.md` rows. **Minor 3**: this header. **Minor 4**: `Field.lean`'s docstring. **Minor 5**: both modules' docstrings. **Minor 6**: `KeptH.of_stack`, `KeptH.mono`, `SlotH.mono` in `Shared/Lemmas/MultilinearArgs.lean`, pinned (their axioms are `[propext, Quot.sound]`).
- **Round 2**: the `f3-stop-P` gap closed and the sentence corrected (section 1b, 1c); minor 3, this header's `Head` line names `f671125ee2`; minor 7 stays deferred, noted in `status.md`; the drafts' evidence and the `RingWeightAtH` reconciliation in section 1c.
- **Minor 7** (not done): `GenF.Layouts` has no entry for the tuple `(Vec<u64>, usize)`; adding one means changing `scripts/gen.py` and regenerating `GenF`, which workers may not do. The offset `Vec.byteSize` stays read from the code, checked by capture and the unit states on this image; a regenerated image must recheck it.

## 4. Not done

`drop<Vec<(StackWeight, E)>>`, `Placement::stack_point`, `extend_desugared` (contract drafted, section 1c); wave F4's `eq_kernel`, `multilinear_eval<E>`.
