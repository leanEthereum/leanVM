# Defence: wave 8, track B1a (MainSpecB: allocation and iterator leaves), batch 2

- Worktree `/home/devops/leanEthereum/leanVM-t7`, branch `formal/rv64mc-boolb-b1a2`.
- Base `a21fadc5d` (batch 1 merged). Head `e19510c10`.
- Commits:
  - `a71e9bf08` feat(formal): rv64mc's placement GenericShunt::next and Vec<E>::spec_extend with no abort, at the image
  - `8a5c255c1` feat(formal): rv64mc's Vec<Option<E>> from_iter with no abort, at the image
  - `2e9b4fbaa` feat(formal): rv64mc's try_map of the bus claims with no abort, at the image
  - `fa0d00b4b` feat(formal): rv64mc's Vec<E> from_iter over verify_layer's products with no abort, at the image
  - `ce901cc4a` feat(formal): rv64mc's spec_extend with no abort bounds the new capacity
  - `d6ef8bf1e` feat(formal): rv64mc's from_elem::<Form> with no abort, at the image; goal selectors for the executor's goals
  - `e19510c10` feat(formal): rv64mc's size measure for the Form builders' budgets

Paths are relative to `formal/rv64mc/`.

## Summary

Second contracts with no abort (batch 1's recipe: `HoldsT` with no stop, `Fits env B` where it allocates, `Placed` for heap inputs that `InWin` reads, a `preB_lower`, a `within` corollary) for six functions of T1's row, each with its `Table` theorem at the image (`Table/BoolB1a4.lean`), over `hnext` and the static-data facts the total `Table` theorem already had (no `hend`):

| idx | function | proof | `Table` |
| --- | --- | --- | --- |
| 183 | `GenericShunt::next` over `build_layout`'s placements | `Proof/Layout/PlacementNextB.total` (budget `0`) | `BoolB1a4.placementNextB`, `placementNextW` |
| 106 | `Vec<E>::spec_extend` from a slice | `Proof/Runtime/SpecExtendB.total` | `BoolB1a4.specExtendEB`, `specExtendEW` |
| 141 | `Vec<Option<E>>` `spec_from_iter_nested` | `Proof/Runtime/FromIterOptB.total` | `BoolB1a4.fromIterOptionEB`, `fromIterOptionEW` |
| 153 | `<[usize; 2]>::try_map` (bus claims) | `Proof/Bus/TryMapB.total`, `midB` | `BoolB1a4.tryMapClaimsB`, `tryMapClaimsW` |
| 143 | `Vec<E>` `spec_from_iter_nested` (`verify_layer`) | `Proof/Runtime/FromIterEB.total`, `loopB`, `tailB` | `BoolB1a4.fromIterEB`, `fromIterEW` |
| 159 | `from_elem::<Form>` (`vec![form; 3]`, empty `form`) | `Proof/Layout/FromElemFormB.total`, `tailB` | `BoolB1a4.fromElemFormB`, `fromElemFormW` |

Support: `Proof/Runtime/GoalB.lean` (goal selectors `unfold_in`, `target_mul_lt`), `Proof/Layout/FormSizeB.lean` (item 2's size measure). Rows appended to `notes/total-status.md`'s "No-abort contracts" table; `README.md`'s `Proof/` bullet and `Table/` list updated.

## Decisions

### D1. `GenericShunt::next` over the placements (183, `PlacementNextB`)

- **What.** `RoomB env m it := cur = end ∨ (4 < offsetsLen ∧ count < offsetsLen ∧ Placed slice)`; `PreB = PreT ∧ RoomB ∧ it + 24 ≤ sret ∧ (r + 8 ≤ it + 16 ∨ it + 24 ≤ r)`; `PostB = PostT ∧ (cur ≠ end → count' = count + 1)`. No allocation: `within` with budget `0`.
- **Why.** The only aborts are the two `panic_bounds_check`s at labels 26 (`offsets[QKECCAK]`, `QKECCAK = 4`) and 43 (`offsets[column]`); both are past the read, so `RoomB`'s right disjunct is all they need. `PostT` does not mention the count, so a caller's loop could not re-establish `count < len` from it; `PostB` adds the increment (the count's store at label 52, on every path past the read, including the `None` offset at labels 57 to 58). Proving the increment needs the count's word apart from the result's slot and the residual, which `IterT` does not give (its `it + 8 ≤ s` allows `s` to cover `it + 16`): the two apartness conjuncts.
- **Claims.** (a) The two bounds-check goals are refuted by `RoomB` (`hpre_31`) and the branch hypothesis. (b) The count goals close by the executor's memory resolution once the apartness facts are present, except the end path, where `cur = end` refutes the antecedent. (c) `maxHeartbeats 400000`: `200000` fails.
- **Evidence.** `campaign/scripts/lean-check.sh Rv64mc/Proof/Layout/PlacementNextB.lean` -> `time 16.58 s, peak 3971244 KB`, no message. With the option at `200000` (copy `scratchpad/pn200.lean`): `error: (deterministic) timeout at whnf, maximum number of heartbeats (200000)` at the theorem.

### D2. `spec_extend` (106, `SpecExtendB`) and `reserve`'s sealed room

- **What.** `seBudget = (2 cap + len + (a2 - a1) / 16 + 8) * 16 + 7` (`reserve`'s `reserveBudget` for the source's count); `SpecExtendPreB = PreT ∧ (2 cap + len + k + 8) * 16 < 2^63 ∧ Fits`; `PostB = PostT ∧ CapB` (commit `ce901cc4a`), `CapB`: the capacity after `reserve` at most `2 cap`, `len + k` or `8` (`ReservePostB`'s third conjunct, carried to the exit by `CapB.keep`, the header's capacity word being the one `reserve` left).
- **Why.** The only abort is `reserve`'s. `ReserveSpecB`'s two new conjuncts (`ResRoom`) are sealed (`@[irreducible] def ResRoom`, `res_sealed`) because `rv_autoT` with them open timed out at `1000000` heartbeats in its closer (a whnf through the prologue's six stores); sealed, `rv_autoT` takes seconds and `resroom_ok` discharges the goal from the prologue keeping the header's words and `NEXT`. The goal is picked by `is_room` (a syntactic test): `show ResRoom env _ _` unified with every goal and timed out again. `CapB` was added after the first commit because a caller extending twice (`concat`, D8) cannot bound the second extend's budget without it (`SpecExtendT.PostT` allows any capacity on the fresh path).
- **Claims.** (a) `clear hpre_18 hpre_19` after the room goal and `clear hret1_25` after `CapB` is derived are what bring the copied script back under the original's `1000000` heartbeats (without them, timeout at `1000000`). (b) `maxHeartbeats 1000000` as `SpecExtendT.total`: `600000` fails.
- **Evidence.** `lean-check.sh Rv64mc/Proof/Runtime/SpecExtendB.lean` -> `time 39.11 s, peak 5416744 KB`, no message. At `600000` (`scratchpad/se600000.lean`): `timeout at whnf` at the theorem and at line 185; at `400000` likewise.

### D3. `Vec<Option<E>>` `from_iter` (141, `FromIterOptB`)

- **What.** `fioBudget = 96 n + 224`, `n = (a2 - a1) / 16`; `FromIterPreB = FromIterPreT ∧ Fits ∧ Placed source`. `alloc` through the heap-use shape (`BoolB1a.allocW`), `reserve` through `ReserveSpecB 8 24`.
- **Why.** As batch 1's `FromElemOptB`: the capacity check (`e - b ≤ isize::MAX / 24 * 16`, the data word) fails only above `16 n ≥ 2^62`, refuted from `Fits` and `heapEnd ≤ 0x78000000` (`Windows`); the budget is the block `24 n + 7` plus `reserve`'s charge `(3 n + 8) 24 + 7` (`2 cap + len + n` with `cap ∈ {0, n}`, `len = 0`). The source's `Placed` is for `preB_lower` (`SrcT`'s `InWin` reads the heap's end).
- **Claims.** The original's `on_goal 11` becomes `on_goal 10`: the new closer also closes the original `< 2^63` goal (by `omega`), which the original closed later by `rv_closeT`. The `.code` hypotheses move by one (`hret1_26`, `hret3_26`, `hret2_20`): `allocW` and `ReservePostB` each add one conjunct.
- **Evidence.** `lean-check.sh Rv64mc/Proof/Runtime/FromIterOptB.lean` -> `time 6.02 s, peak 3507664 KB`, no message; no heartbeat option (passes at `200000`).

### D4. `try_map` of the bus claims (153, `TryMapB`)

- **What.** `tmBudget = 2 (16 n + 7)`, `n` the point's length (`a1 + 16`); `PreB = PreT ∧ 1 < values.len ∧ Fits`. `midB` is `TryMapT.mid` with `allocW`'s shape, no `hstop`, and `hv2`, `hfit` (`NEXT` at the second clone plus `16 n + 7` within the heap). `total` passes `hfit` from the first clone's heap use: `NEXT` after `alloc` (`hret2_19`) and after `memcpy` (`MemcpyNextB.keepsNext`, `hret1_19`), or the prologue's `saved_next` on the empty path.
- **Why.** Aborts: the size check (`handle_error`; refuted from `Fits` through `CloneB.chk_ok`), the two bounds checks (`values[0]`, `values[1]`; refuted from `1 < len`), `alloc`'s null (pruned by `AllocPost`'s block above `NEXT`).
- **Claims.** Both `midB` and `total` run at the default heartbeats although the originals carry `2000000` (measured: the copy with `200000` passes).
- **Evidence.** `lean-check.sh Rv64mc/Proof/Bus/TryMapB.lean` -> `time 10.86 s, peak 4147000 KB`; at `200000` (`scratchpad/tm200.lean`): `time 11.09 s`, no message.

### D5. `Vec<E>` `from_iter` over `verify_layer`'s products (143, `FromIterEB`)

- **What.** `fieBudget = 64 n + 160`, `n = count s e`; `PreB = PreT ∧ e ≤ 1600 ∧ 64 ≤ v.len ∧ Fits ∧ Placed array`. `loopB` = `FromIterET.loop` with `X = 1600` (`hX16`), `e ≤ 1600`, `64 ≤ v.len`; `tailB` refutes `tail`'s `X := s` branch (`1600 < s < e ≤ 1600`).
- **Why.** The loop's two `panic_bounds_check`s (`X = i`, the index at the bound `1600`; `i & 63 ≥ v.len`) are refuted from the invariant's `i < e ≤ 1600` and `i & 63 ≤ 63 < 64 ≤ v.len`. The size check (`16 n` fits an `isize`) needs no budget: `n ≤ e ≤ 1600`. `alloc` and `reserve` as D3. At the one call site (`VerifyLayer` 385) `e = BITS = 1600` and `v = eq_z` of `64` elements (`crates/verifier/src/keccak.rs:196`).
- **Claims.** (a) The new goals are picked by `unfold_in allocBudget`, `unfold_in reserveBudget` and `target_mul_lt` (`GoalB`): `show` on them hit `maximum recursion depth` (an exception `try` does not catch). Without the `target_mul_lt` alternative the proof fails (checked). (b) `loopB` and `total` keep `2000000` as the originals (`200000` fails at both); `tailB` needs none (passes at `200000`, option removed).
- **Evidence.** `lean-check.sh Rv64mc/Proof/Runtime/FromIterEB.lean` -> `time 51.22 s, peak 6882884 KB`, no message. At `200000` (`scratchpad/fe200.lean`): `timeout at whnf` at line 68 (`loopB`) and 215 (`total`), none at `tailB`.

### D6. `from_elem::<Form>` (159, `FromElemFormB`)

- **What.** `fefBudget = 512`; `PreB = PreT ∧ Fits`. `tailB` = `tail` without `hstop`, the length check's failure refuted (`230584300921369395 < 0`, `decide`).
- **Why.** The total contract is for an empty element (the one call site's, `VerifyBusBalance` 421), so the clones allocate nothing; the budget is `alloc(72) + 7 = 79` plus `reserve`'s charge for `3` with capacity `3`, `(6 + 0 + 3 + 8) 24 + 7 = 415`: `494 ≤ 512`.
- **Evidence.** `lean-check.sh Rv64mc/Proof/Layout/FromElemFormB.lean` -> `time 6.19 s, peak 3584676 KB`, no message; no heartbeat option.

### D7. Item 2: a size measure for the `Form` builders (`FormSizeB`)

- **What.** `monoBudget m q = 8 len + 7`; `termsBudget m q n = Σ_{t<n} monoBudget (q + 40 t)`; `formBudget m a = 40 len + 7 + termsBudget (ptr) len`; `formsBudget m q n = Σ_{i<n} formBudget (q + 24 i)`; `cloneFormsBudget regs m = 24 a2 + 7 + formsBudget m a1 a2`; step lemmas `termsBudget_succ`, `formsBudget_succ`. Defined over memory exactly as `FormReprT.FormT`/`FormsT` read a `Form`, so every quantity is the source's own lengths: "terms times monomial lengths", with `alloc`'s rounding per block.
- **Proposed budgets** (not proved): 168 `<Vec<Form>>::clone`: `cloneFormsBudget`; 160 `from_elem::<Vec<Form>>` (`vec![v; k]`): `24 k + 7 + reserve's charge (3 k + 8) 24 + 7 + (k - 1) (24 len(v) + 7 + formsBudget v)`; 202 `spec_extend` of `Form`s: `reserve`'s charge plus `formsBudget` of the source slice; 199 `concat` of three `&[Form]`: `alloc` of the sum plus each slice's 202 budget, chained through `CapB`-style capacity bounds as D2; 176 `extend_trusted` of `BusBlock`s: `reserve`'s charge plus each block's coordinates' `24 len + 7 + formsBudget`.
- **The layout fact P5 must state** for the callers (`build_layout`, `verify_bus_balance`) to discharge `Fits`: for the constant `tables()`, a numeric bound on `formsBudget` of every flush's coordinates (`table.flushes.push`/`pull`, `count_columns`' `vec![col(local, 0)]`) and of every constraint `Form`; equivalently bounds `T` on terms per `Form`, `D` on a monomial's length and `K` on `Form`s per coordinates vector, giving `formBudget ≤ 40 T + 7 + T (8 D + 7)` and `formsBudget ≤ K` times that.
- **Why not proved.** `CloneFormsT` is 1032 lines over three nested invariants (`OInv`, `IInv`, `JInv`) with no heap accounting; each would need `NEXT ≤ NEXT₀ + 24 n + 7 + formsBudget(done) + termsBudget(done terms)` threaded through, and its allocation sites under `allocW` and `CloneB.within`. Not started in this budget.

## New `Pre` conjuncts: which call-site fact discharges each

(Callers from `python3 campaign/scripts/sites2.py <field>` and, per R1-6, from every link field naming the callee's `Idx`: `grep -rn "⟨Idx.<callee>," Rv64mc/Gen/Link/`. Owed by the callers' second contracts, tracks T2 to T9.)

- **183** (`next`, `BuildLayout` 15 and 17, the shunt at `sp + 0x148` and `sp + 0xd8`): `it + 24 ≤ sret` (`0x160 ≤ 0x188`, `0xf0 ≤ 0x1a0`); the residual `sp + 0x138` apart from the count (`0x140 ≤ 0x158`; `0xf0 ≤ 0x138`); `RoomB`: `offsets` is `stack(&kappas)`'s `vec![None; kappas.len()]` (`layout.rs:613`), the enumeration's count plus the slice's remaining elements is `kappas.len()`, so `count < len` before each read; `4 < len` from `column_kappas`' length (T5's layout facts); the slice is `kappas`' buffer, below `NEXT`.
- **106** (`specExtend`, the two `concat`s 110 and 87, each twice or per slice): `reserve`'s bound and `Fits` of `seBudget`, from `concat`'s budget (D8).
- **141** (`VerifyLayer` 201, `VerifyGkrGrandProducts` 106): `Fits` of `96 n + 224`; the source a vector's buffer (`Placed`, below `NEXT`).
- **153** (`VerifyBusBalance` 177, the closure at `sp + 0x3d0`): `1 < values.len` (the values vector of the bus's two columns) and `Fits` of two point clones.
- **143** (`VerifyLayer` 385, the iterator at `sp + 0x248`): `e = 1600`, `v.len = 64` (`eq_z`, `keccak.rs:196`), `Fits`, the array `lane_weights` in the caller's frame (`Placed.of_stack`).
- **159** (`VerifyBusBalance` 421): `Fits` of `512`.

## New `Post` conjuncts: which caller uses each

- `PlacementNextB.PostB`'s count increment: `build_layout`'s `collect` loop (T5), to keep `RoomB`.
- `SpecExtendB.PostB`'s `CapB`: the second `spec_extend` of each `concat` (110, 87), to bound its `seBudget`.
- Every `...W`'s `NEXT' ≤ NEXT + B`: the callers' heap accounting (as `TryMapB.total` uses `allocW`'s and `keepsNext`'s for `midB`'s `hfit`).

## Evidence (final)

```
campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Layout.FormSizeB Rv64mc.Proof.Layout.PlacementNextB Rv64mc.Proof.Runtime.SpecExtendB Rv64mc.Proof.Runtime.FromIterOptB Rv64mc.Proof.Bus.TryMapB Rv64mc.Proof.Runtime.FromIterEB Rv64mc.Proof.Layout.FromElemFormB Rv64mc.Proof.Runtime.GoalB Rv64mc.Table.BoolB1a4
-> Build completed successfully (5396 jobs).
```

Per file (`lean-check.sh`, no message from any): `FormSizeB` 2.16 s, `GoalB` 1.70 s, `Table/BoolB1a4` 2.35 s, the others as in D1 to D6. No warning from these modules (the only one in the log is the pre-existing `Proof/Field/Reverse.lean` module-system note). `grep -nE "sorry|admit|native_decide|bv_decide|implemented_by|^axiom|run_tac"` over the new files: empty. No line over 120 characters (Python `len`), no em-dash or en-dash. Every `Table` theorem (12) and every `total` carries `#guard_msgs in #print axioms` pinning `[propext, Classical.choice, Quot.sound]`. `git status` clean.

## Not done

- **142 `try_from_fn` (Keccak lane weights).** Obstacle: the two shifted-lane bounds checks index `eq_lane` at `x10`, `x11`, computed from the lane `x22` and a second counter `x21` (`x21 & 0xff`, a multiply-high by the static word `d_c8_e5d50e4a`, a division by 5). `TryFromFnT.LInv` does not track `x21`; refuting the checks needs `x21 = x22` added to the invariant (both start at `0` and step by `1`, labels 58, 59, 118, 120) and a per-lane fact `∀ l < 25, idx(l) < 25` over the data word's value (`decide +kernel` over 25 cases), with `25 ≤ eq_lane.len` in the precondition. Feasible; not reached in this budget.
- **212, 171, 172, 64.** Obstacle: their callees have only abort-allowing contracts: `next_scalar` (212; `NextScalarT.specT`, `AbortStop` from `Sponge::absorb`), `next_scalars` (171), `multilinear_eval::<E>` (172; `alloc`, `reserve`, `Scaler`, bounds checks), `on_stack` (64; a column past the placements, `stack_point`). Their no-abort contracts are tracks T3, T2 and T6's; a no-abort contract here takes the callee's as a hypothesis, which cannot be stated before the callee's precondition is.
- **110 `concat` of two `Vec<E>`, 87 `concat` of `&[E]` slices.** Obstacle: the cut invariants (`Inv72`, `Inv90`; `ConcatSliceET`'s loop) carry no heap accounting; each `spec_extend`'s `Fits` needs `NEXT` bounded since the entry (`alloc`'s `allocW`, the first extend's `SpecExtendB.within`) and its `seBudget` needs the capacity after the first extend, which D2's `CapB` now gives (`cap' ≤ 2 n + 8`, so a budget `144 n + 544` for 110). Not started past that.
- **160, 168, 176, 202, 199 (item 2).** Measure proposed and defined (D7); none proved, for the reason given there.

## Where to look hardest

1. `PlacementNextB`'s apartness conjuncts and `PostB`: that they hold at both call sites (offsets above), and that the count increment is right on the `None` path (labels 57 to 59 store `count + 1` at `it + 16` before the residual's error).
2. `SpecExtendB`: `ResRoom`/`res_sealed` (the sealed definition unfolds to exactly `ReservePreB`'s last two conjuncts, `unfold ResRoom; exact h`), and `CapB` through both exits (`hcb.keep hvc`).
3. `TryMapB.total`'s `hfit` for `midB` on the copy path: `NEXT m1 ≤ NEXT m2 ≤ NEXT m + 16 n + 7` (`keepsNext`, `allocW`), so `NEXT m1 + 16 n + 7 ≤ NEXT m + tmBudget`.
4. `FromIterEB.loopB`'s `hX16`: `tailB` reaches `loopB` only with `X = 1600#64`; the `X := s` branch is refuted, not routed to `loopB`.
5. `GoalB`'s selectors decide which goals the new closers see; a closer that also closed an original goal shifted the original `on_goal` index (`FromIterOptB`'s `on_goal 10`), which the build checks.

## Coordinator note (merge)

Review R2-6: the fact asked of P5 is a numeric shape bound over memory, kept through the `Form` builders (`n ≤ K` forms, at most `T` terms per form, monomials at most `D` long), with a `FormSizeB` lemma turning it into `formsBudget ≤ K (40 T + 7 + T (8 D + 7))`; a bound on the Model alone would not reach memory. R2-4: `sites2.py` misses guillemet field names such as `«next»`.
