# Defence: wave 8, track B1b (MainSpecB: field and multilinear leaves), batch 1

- Worktree `/home/devops/leanEthereum/leanVM-t8`, branch `formal/rv64mc-boolb-b1b`.
- Base `50d5fdb15` (B0 merged). Head `9d5680512`.
- Commits (oldest first):
  - `15ccbd01f` feat: non-allocating field leaves with no abort: `Scaled::mul`, `Scaler::mul`, `dot`, `eq_eval` (+ `within` corollaries of `poly_eval`, `index_mle`, `padding_weight`, `ring_psi`)
  - `48394bf45` feat: `eq_kernel`, `Scaled::new`, `Scaler::new` with no abort under a heap budget, over `from_elem`'s stated contract
  - `272787715` feat: the `E::sum`s 31, 30, 29 with no abort
  - `56d423a1c` feat: `selector_point` with no abort under a heap budget
  - `0f47ae82c` feat: `Placement::eq_above` with no abort
  - `46be45764` feat: `multilinear_eval::<K>` with no abort
  - `97aa9ab6b` docs: status rows, README, the stepping note
  - `9d5680512` feat: `multilinear_eval::<E>` with no abort (+ its row)

Paths are relative to `formal/rv64mc/`.

## Summary

Second contracts with no stopping set (B0's recipe, `notes/total-correctness.md`), each proved by copying the total proof, with a `Table` theorem and a `within` corollary (heap use):

| # | function | proof | budget (`Fits`) | `Table` theorems |
| --- | --- | --- | --- | --- |
| 95 | `Scaled::mul` | `Proof/Field/ScaledMulB.total` | 0 | `BoolB1b.scaledMulB`, `scaledMulW` |
| 94 | `Scaler::mul` | `Proof/Multilinear/ScalerMulB.total`, `.safe` | 0 | `BoolB1b.scalerMulB`, `scalerMulSafeB`, `scalerMulSafeW` |
| 28 | `dot` | `Proof/Multilinear/DotB.total`, `.safeB`, `.sliceB` | 0 | `BoolB1b.dotB`, `dotW`, `dotSafeB`, `dotSafeW`, `dotSliceB`, `dotSliceW` |
| 98 | `eq_eval` | `Proof/Multilinear/EqEvalB.total`, `.safeB` | 0 | `BoolB1b.eqEvalB`, `eqEvalW`, `eqEvalSafeB`, `eqEvalSafeW` |
| 108, 156, 164, 135 | `poly_eval`, `index_mle`, `padding_weight`, `ring_psi` | their `*OwnT` contracts already have no stop | 0 | `BoolB1b.polyEvalW`, `indexMleW`, `paddingWeightW`, `ringPsiW` |
| 31, 30, 29 | `E::sum`s (round-constant bits, embedding bits, RMFE projection) | `Proof/Field/ESumRcBitsB`, `ESumEmbedBitsB`, `ESumProjectB` (`.total`) | 0 | `BoolB1b.eSum{RcBits,EmbedBits,Project}{B,W}` |
| 96 | `Scaled::new` | `Proof/Field/ScaledNewB.total` | `scaledBudget = 64*1408+160` | `BoolB1b2.scaledNewB`, `scaledNewW` |
| 93 | `Scaler::new` | `Proof/Multilinear/ScalerNewB.safe` | `scaledBudget` | `BoolB1b2.scalerNewB`, `scalerNewW` |
| 137 | `eq_kernel` | `Proof/Multilinear/EqKernelB.total` | `64 2^len + 160 + len scaledBudget` | `BoolB1b2.eqKernelB`, `eqKernelW` |
| 102 | `selector_point` | `Proof/Multilinear/SelectorPointB.total` | `64 n + 160` | `BoolB1b2.selectorPointB`, `selectorPointW` |
| 101 | `Placement::eq_above` | `Proof/Multilinear/EqAboveB.total` | `64 len + 160` | `BoolB1b2.eqAboveB`, `eqAboveW` |
| 59 | `multilinear_eval::<K>` | `Proof/Multilinear/MultilinearEvalKB.total` | `39 + 231 + scaledBudget` | `BoolB1b2.multilinearEvalKB`, `multilinearEvalKW` |
| 90 | `multilinear_eval::<E>` | `Proof/Multilinear/MultilinearEvalEB.total` | `64 N + 160 + k scaledBudget` | `BoolB1b2.multilinearEvalEB`, `multilinearEvalEW` |

Not done (below): `stack_point` 131, `powers` 53, the `E::sum`s 26, 33, 32, 24, 27, 23.

## Decisions

### D1. `from_elem::<E>`'s second contract stated in a module of mine (`Proof/Runtime/FromElemStatedB`)

- **What.** `fromElemBudget regs _ = 64 * n + 160` (`n = a2`), `FromElemPreB = FromElemT.FromElemPreT ∧ Fits fromElemBudget`, `FromElemSpecB` (post `CloneT.ClonePostT env 16`, out `SretVecOut`, no stop), `FromElemSpecBW` (with heap use), `preB_lower`.
- **Why.** The brief: where a B1a leaf is needed before it lands, state its exact statement once in a small module and say so. Namespace `FromElemStatedB` so that it cannot clash with whatever B1a names its proof module; at the merge B1a's theorem must give `FromElemStatedB.FromElemSpecB` (or the coordinator adds a one-line `mono`).
- **Claims.** (a) The budget covers `from_elem`'s real use: the block `16 n + 7` (`allocBudget`) and `reserve(n)` at capacity `n`, length `0`: `ReserveB.reserveBudget 16 = (2n + 0 + n + 8) 16 + 7 = 48 n + 135`; total `64 n + 142 ≤ 64 n + 160`. (b) `Fits` makes `16 n < 2^63` (the capacity-overflow `handle_error` is unreachable), since `NEXT + 64 n + 160 ≤ heapEnd < 2^64`. (c) The slot needs no extra `Placed`: `FromElemPreT`'s `SretPre` is `Owned` at the stack pointer, which gives it (`preB_lower`).
- **Coordination.** `Vec<E>::reserve` (`ReserveB.ReserveSpecB`, B0's statement) is used as is; `Table/BoolB1b2` takes both as hypotheses `hfe`, `hres` over every `env` whose `NEXT` is the allocator's (the form `BoolB0.allocB` has), so the merge substitutes B1a's `Table` theorems.

### D2. Leaves with a panic site: refute it from a length fact (`ScaledMulB`, `DotB`, `EqEvalB`, the three `E::sum`s)

- **What/Why.** Each adds the one fact that makes its check pass: `Scaled::mul` a table of `1408` entries (every index is a 6-bit window above a multiple of 64 below 1408, `ScaledMul.idx_lt`, as word `idx_lt_len`); `dot`/`eq_eval` `xs.length = ys.length`; `E::sum` 31 the range's end at most the weights' length, 30 at most `24`, 29 at most `16` and `mu`'s length. The proofs are the total proofs with the abort goals (now `False`, since the stop is empty) closed from the fact.
- **Claims.** `rv_symT` already refutes some abort paths by itself (e.g. `ESumProjectB`'s and `MultilinearEvalEB.fin_ok`'s), so the explicit closers are only where it does not. Safety forms keep the existing callers' shapes: `DotB.safeB` (`DotSafeT.PreS`), `DotB.sliceB` (`DotSliceSafeT.PreO`, `zero` restated with no stop), `EqEvalB.safeB` (two `OwnSlice`s plus `a3 = a1`), `ScalerMulB.safe` (`SafePreB = SafePre ∧ Placed slot 24`).
- **Placed.** `Proof/Multilinear/OwnSliceB`: an `Owned` object (at the stack pointer, which is at least `stackLimit`) or a `Live` one is `Placed`; `OwnSliceB.lower`. `ScalerMulB.SafePreB` and the `E::sum`s add `Placed` conjuncts for pointers whose precondition only has `InWin` (the scaler slot; the iterator, its referents and the table): at the call sites these are frame objects or buffers allocated earlier.

### D3. Heap budgets and `within`

- **What.** Allocating functions ask `Fits env B` with `B` loose over the arguments; non-allocating ones get `within` with budget `0`. `Table` theorems avoid `hend` (they use `BoolB0.allocB` through `allocW`, a `within` wrapper of it, and the stated contracts).
- `eq_kernel`'s budget uses `2^len` as a `Nat` (not `1 << (len & 63)`), so that `Fits` gives `len < 26` (`EqKernelB.len_small`: `64 2^len ≤ heapEnd ≤ 0x78000000`), hence `1 << (len & 63) = 2^len`, every coordinate `i < len` passes `2 << i ≤ N`, and `i ≠ 63`; the `slice_index_fail`/`panic_fmt` paths close against the loop facts.
- `Scaler::new`'s precondition asks `Fits scaledBudget` even when it stores `Plain` (uses at most 255): simpler than a case split at every caller; it costs `multilinear_eval::<K>` a `scaledBudget` it never uses (the margin is more than 25 times, scoping report 1.2).
- **Claims.** Every `Fits` at a call inside these proofs is derived from the entry's `Fits` and the earlier callees' heap use (`HoldsT.within`'s posts taken as hypotheses: `allocW`, `ReserveSpecBW`, `FromElemSpecBW`, `scalerNewW`, `scalerMulSafeW`). Budgets: `selector_point` `16 n + 7 + 48 n + 135 ≤ 64 n + 160`; `multilinear_eval::<K>` `39 + 231` (`(2*2 + 0 + 2 + 8) 16 + 7 = 231`) then `scaledBudget`; `eq_above` `spBudget(len - variables) ≤ 64 len + 160`.

### D4. Carrying `NEXT` through loops: the transport `hT` and `PLift`

- **What.** A hypothesis bounding `NEXT` of the current memory in the context while `rv_symT` steps pushed `EqKernelB.inner` past 200000 heartbeats (bisected: `clear` of that hypothesis restores the time; a structure wrapper or `R`-free form did not help). Each part therefore obtains the bound from its invariant, states a transport `hT : ∀ M', next M' ≤ next M (+ c) → bound M'` (or packs it in `PLift`, as `MultilinearEvalET` already packs `Mem`), clears it, steps, and re-applies it with the callees' heap use (`EqKernelB.pass_next`, `next_heap`). No `maxHeartbeats` raised anywhere (`grep maxHeartbeats` over my files: empty). Recorded in `notes/total-correctness.md`.
- Likewise `rv_autoT` over a precondition with several `Placed` conjuncts on loaded pointers timed out (`ESumRcBitsB`): `total_raw` over the smaller precondition, weakened to `SumPreB` by `TContract.mono`; `MultilinearEvalEB` puts the slices' `Placed` in a separate `PreBP` used only by its `within` corollary (`totalP`).

### D5. `multilinear_eval::<E>`'s final read (`MultilinearEvalEB`)

- **What.** The total proof's `FInv` only had the length at most the capacity; the final `cur[0]` read panics on length `0`. New: `pow_of_sizes` (the sizes check `point.len() < 64 && mle.len() == 1 << point.len()` passed gives `N = 2^k`), and invariants `BInvB` (length `2^k` with `k` coordinates left), `IInvB`/`OInvB` (new length `2^(k-1)`), `FInvB` (length `1`). The heap: room `NEXT + scaledBudget * (coordinates left)` in each invariant, `CInvB`/`AInvB` with `k0 = point.len()`.
- **Why.** A precondition "table length a power of two" is not needed: the function checks the sizes itself and returns `Err` otherwise.

## Call sites: which fact discharges each new `Pre` conjunct, and who uses each `Post`

(`python3 campaign/scripts/sites2.py <link field>`; the facts below are owed by the callers' second contracts, tracks T6-T9, unless said otherwise.)

- `Scaled::mul` (only from `Scaler::mul`, a tail call): `tabs.length = 1408` from `ScalerOk`'s table case (`vecLen = 1408`, what `Scaled::new` leaves): discharged inside `ScalerMulB.mulPreB_of_safePre`.
- `Scaler::mul` (`eq_kernel` instruction 74 region, `multilinear_eval` E and K): `SafePreB` = `SafePre` (as the T contract) and the slot `Placed`: the slot is the caller's frame (`top - 128` in `eq_kernel`, `top - 128`/`-120` in `multilinear_eval`), closed by `rv_symT` from `stackLimit ≤ slot` inside my proofs. Post `True`; heap use (`+ 0`) used by `EqKernelB.inner`/`pass_next` and `MultilinearEvalEB.inner_ok`.
- `dot` (`table_sumcheck` 371, 432; `verify_bus_balance` 330; `verify_keccak` and the bus closure through `DotSafeT`/`DotSliceSafeT`; `ESumLaneT` with "any lengths"): `xs.length = ys.length` owed at each site by the protocol's equal lengths (scoping 1.2: `N_CONSTRAINTS = constraints().len()`, a placement's variables against the point). `table_sumcheck` passes them unchecked (`DotSafe2T`'s note), so its B contract must carry the equality; `ESumLaneT`'s `dotAny` likewise. Post: callers use `Dot.Post`'s value or nothing.
- `eq_eval` (`eq_above` tail 28: discharged by `EqAboveB` (both `len - variables`); `StackWeight::evaluate` 47 and `GluedWeight::evaluate` 23: owed, the point lengths).
- `selector_point` (`eq_above` 14: discharged by `EqAboveB`, `Fits` from `eqAboveBudget`; `stack_point` 14: not done).
- `eq_above` (`verify_bus_balance` 540, 592; `StackWeight::evaluate` 55): `variables ≤ point.len()` and `Fits` owed (the placement's `variables` within the point, scoping 1.2 "stack_point/eq_above: variables ≤ stack_log / point.len"); the point `OwnSlice` as in the T contract.
- `eq_kernel` (`verify_bus_balance` 324, `Bytecode::evaluate` 27 and 32, `open` 78 and 85, `verify_keccak` 113/167/237, ...): `Fits eqBudget` (the caller's heap accounting) and the point `Placed` (each point is a vector allocated earlier or a frame slice). Post `PostT` as the T contract; heap use `eqBudget` for the caller's accounting.
- `Scaled::new` (only `Scaler::new`'s tail call): `Fits scaledBudget` from `ScalerNewB.PreB`.
- `Scaler::new` (`eq_kernel` outer loop, `multilinear_eval` E body, K `mid_ok`): `Fits scaledBudget` discharged inside my proofs from their budgets.
- `multilinear_eval::<E>` (`verify_keccak` 522; `verify_whir` closure 857; the `GenericShunt` 19): `Fits mleBudget` and (for `within`) the slices `Placed` owed by the callers.
- `multilinear_eval::<K>` (`walk` 436, 484): `Fits mlkBudget` owed by `walk`'s B contract (T9).
- `from_elem::<E>`, `Vec<E>::reserve`: their preconditions at my call sites are discharged inside my proofs (`Fits` from the budgets; `ReservePreB`'s `VecT` of the header in the frame, the bound `(3n + 8) 16 < 2^63` from `Fits`).

## Evidence

- `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Multilinear.OwnSliceB Rv64mc.Proof.Field.ScaledMulB Rv64mc.Proof.Multilinear.ScalerMulB Rv64mc.Proof.Multilinear.DotB Rv64mc.Proof.Multilinear.EqEvalB Rv64mc.Proof.Field.ESumRcBitsB Rv64mc.Proof.Field.ESumEmbedBitsB Rv64mc.Proof.Field.ESumProjectB Rv64mc.Proof.Runtime.FromElemStatedB Rv64mc.Proof.Field.ScaledNewB Rv64mc.Proof.Multilinear.ScalerNewB Rv64mc.Proof.Multilinear.EqKernelB Rv64mc.Proof.Multilinear.SelectorPointB Rv64mc.Proof.Multilinear.EqAboveB Rv64mc.Proof.Multilinear.MultilinearEvalKB Rv64mc.Proof.Multilinear.MultilinearEvalEB Rv64mc.Table.BoolB1b Rv64mc.Table.BoolB1b2` -> `Build completed successfully (5498 jobs).`; the log grepped for warnings from these modules: empty.
- `#guard_msgs` pins `[propext, Classical.choice, Quot.sound]` on every `Proof/*B.total` (and `ScalerMulB.safe`, `DotB.sliceB`, `EqEvalB.safeB`, `ScalerNewB.safe`) and on every `Table` theorem in `BoolB1b`, `BoolB1b2` (except the lemma `reservePreB_lower`, not a contract).
- `grep -rn "sorry\|admit\|native_decide\|bv_decide\|implemented_by\|^axiom\|maxHeartbeats"` over the new files: empty. No line over 120 columns (`awk 'length > 120'`: empty); no em- or en-dash.
- `git diff 50d5fdb15..HEAD --stat`: only new `.lean` files, `README.md` (two bullets), `notes/total-status.md` (a new section "No-abort contracts"), `notes/total-correctness.md` (one bullet). No existing statement or proof changed.

## Not done

- **`stack_point` 131**: its only callee besides `selector_point` is `<[&[E]]>::concat` (`ConcatSliceET`, a T1 monomorph of B1a's list); it needs a stated second contract for `concat` (budget over the two slices' total, its `reserve`s). Not started (time); the shape is `EqAboveB`'s plus that stated contract.
- **`powers` 53**: needs `grow_one`'s second contract (B1a item 2) for `Vec<E>`, stated; and a loop invariant with `NEXT` (the vector doubles). Not started (time).
- **`E::sum` 32** (`verify_layer`'s projected term): composes 29 (done); needs `product`'s length at least `PRODUCT_BITS = 47` and `mu`'s at least `16`, and the inner iterator in its frame `Placed`. Not started (time); estimated one hour.
- **`E::sum`s 26, 24, 23** (`Bytecode::evaluate`'s sums): the index facts are data in memory (each `u16` position below `low_weights`' length, from `Bytecode::new`'s validation, T4's `BytecodeOk`); a precondition "every `u16` between pointer and end is below the length" is needed and the loop must read it through the loads. Not started.
- **`E::sum` 33** (`Form::evaluate`): monomial indices below the column's length, a fact about the constant `tables()` (T5's `LayoutOk`). Not started.
- **`E::sum` 27** (`verify_layer`'s lane sum): over `dot` with slices of one length (`DotB`); needs the chunk size equal to `eq_z`'s length. Not started.
- `NovelBasisB`'s `Table` instance and `allocB`'s `within` wrapper were B1a's (I added `BoolB1b2.allocW` locally for my own instances; if B1a's lands with the same statement the merge can keep one).

## Where to look hardest

1. `EqKernelB.len_small` and `eqBudget`: that `Fits` really forces `len < 26` (uses `Windows.heapEnd_le`), and that the outer loop's checks close for every `i < len`.
2. `MultilinearEvalEB.pow_of_sizes` and the power-of-two invariants: that the "no pair" branch of `body_ok` is refuted, not skipped, and `fin_ok`'s panic path closes from `FInvB`.
3. The `hT` transports (`EqKernelB.inner`/`outer`, `MultilinearEvalEB`): that each re-application uses the callee's heap use for the memory it is applied to.
4. `FromElemStatedB.fromElemBudget` against what B1a will prove (`64 n + 160` with `reserve`'s stated budget); `Scaler::new`'s unconditional `Fits scaledBudget`.
5. `Table/BoolB1b2`'s hypotheses `hfe`, `hres`: over every `env` with the allocator's `NEXT`, as B1a's `Table` theorems will be; no `hend` anywhere in `BoolB1b*`.
