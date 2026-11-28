# Scoping `MainSpecB`: is it true, how would it be proved, what does it cost

Branch `formal/rv64mc-safety` at `95018714d`. Research only. No tracked file was edited and no `lake build` was run. Paths are relative to the repo root unless they start with `Rv64mc/`, which means `formal/rv64mc/Rv64mc/`.

## 0. The target, restated

`Rv64mc/Final/MainSpecB.lean:30-38`: for every `words` with `words.length < maxInputWords` (`2^16`, `Rv64mc/EndStatement.lean:229`),

`HoldsT env p main need (MainPre env words) MainPostT (Stop := fun _ _ r' _ => r'.x10 = 2 ∧ decodeInput words = none)`.

`MainPre` (`Rv64mc/Final/MainSpec.lean:25-28`) fixes `NEXT = heapStart = 0x20000000`. `MainPostT` (`Rv64mc/Final/MainSpecT.lean:22-24`) is `a0 = 0 ∨ a0 = 1`. `decodeInput` (`Rv64mc/EndStatement.lean:150-208`) runs `readInput`: `readList readK`, `readDigest`, `readList readScalar`, `readList (readList readOpening)`, then requires that nothing is left over. A count is a whole word (`readCount`, `.toNat`), and `readMany` fails when the input runs out.

**Caveat on `env`.** `MainSpecB` is stated over an arbitrary `env`, and `rv64_boolVerdict` (`Rv64mc/Final/Headline.lean:53-58`) is generic in it. The statement is only true for an `env` whose `heapEnd` leaves room: with `heapEnd = heapStart` every allocation aborts. The proof therefore targets `MainSpecB Rv64mc.env …`, where `heapEnd = 0x78000000` is one of the environment facts already discharged by `rfl` (`notes/total-status.md`, legend). This changes nothing for `BoolVerdict image`, but the docstring should not suggest that `MainSpecB` holds for every `env`.

## 1. Is `MainSpecB` true of the binary?

**Verdict: true, with high confidence, at the level of the Rust source the image was built from.** The image (`formal/rv64mc/image.sha256`, last changed in `6cc2846e6`, 2026-11-20 18:36) postdates the last change to `crates/verifier` (`1135c5255`, 2026-11-20 14:55, "verifier: drop the expects on the verification path"). The guest profile has no `overflow-checks` and no `debug-assertions` (`formal/rv64mc/guest/Cargo.toml`, `[profile.release]`; `guest/.cargo/config.toml` builds `core`/`alloc` with `build-std` under the same profile). Arithmetic therefore wraps and `debug_assert`/`ub_checks` are compiled out. I found no counterexample class. The residual doubt is stated in 1.6.

### 1.1 Every abort path from `main`

In the call graph (`formal/rv64mc/campaign/cg.json`, 229 functions, 20,878 instructions), **178 functions reach `halt`** (17,806 instructions). Removing the 12 always-aborting leaves leaves **166 functions, 17,763 instructions (85%)** with an abort path to rule out. The leaves are listed below.

| abort | where | callers (cg.json) |
| --- | --- | --- |
| `main`'s own `halt(ABORT)` | input exhausted in `Input::word` (`guest/src/main.rs:98`) and `Input::words` (`:104`); input left over (`:151`) | `main` 7, `Input::digest` 5 |
| allocator out of heap | `Bump::alloc` (`guest/src/main.rs:65-74`, `HEAP_END = 0x78000000`, `:28`) | 74 direct callers, 136 functions reach it |
| `handle_error` → `capacity_overflow` → `panic_fmt` | `Vec::with_capacity`/growth with `size·elem > isize::MAX` | 72 direct callers |
| `handle_error` → `panic_nounwind_fmt` | the alloc-failure branch (`handle_alloc_error`), taken only if `alloc` returns null | the 23 callers of `panic_nounwind_fmt` (derive_config, the layout builders, `group_by_word`, ...). `Bump::alloc` never returns null: it returns or halts, so this branch is dead. A local fact from `AllocSpecT`. |
| `panic_bounds_check` | slice/array indexing | 38 functions |
| `slice_index_fail` | range slicing | 13 functions |
| `assert_failed::<usize,usize>` | `dot`, `eq_eval` (`crates/verifier/src/multilinear.rs:71,80`), `linear_transpose` (`keccak.rs:94`), `fold_row` (`whir.rs:183`), `ring_weight` (`ring_switch.rs:56`) | 5 |
| `panic_fmt` (`assert!`) | `Sponge::absorb` (`transcript.rs:63`, "a grind is followed by a challenge"), `novel_basis` (`whir.rs:152`), `eq_kernel` (`multilinear.rs:8`, the `1 << len` buffer), `ring_switch`, `walk` | 11 |
| `Vec::remove` / `split_off` asserts | `subspace_roots` (`whir.rs:112`), `bus_layout` (`bus.rs:97`) | 1 each |
| `box_new_uninit` | `walk` (its panic is the alloc-failure one) | 1 |

### 1.2 Each path on an input that decodes

**`main`'s decoder** (`guest/src/main.rs:125-151`) reads, in the same order and with the same widths, what `readInput` reads (`EndStatement.lean:196-201`): the count and that many bytecode words, the 4 digest words, the count and `2n` scalar words, the phase count, and for each path `leaf_index`, `l`, `l` words, `h`, and `4h` words. Every abort of `Input::word`/`words` fires at a point where `readMany` would also run out, and the leftover check matches `decodeInput`'s `| some (value, []) =>`. So on a decodable input none of `main`'s own aborts fires.

`Bytecode::new` returning `Err` gives `return REJECT` (`:128-130`), which is 1 and allowed.

**`collect`/capacity in `main`.** `(0..n).map(..).collect()` over a `Range<u64>` reserves `n` elements before reading (`:133`, `:144`, `:136-149`). On an input that decodes, every count is bounded by the words its items consume: a scalar takes 2, a digest 4, a path at least 3, a phase at least 1. So `n < 2^16` and the reservation is at most 2 MiB. With a huge count the input cannot decode, and the abort is allowed. `notes/total-correctness.md:7` already says this.

**The verifier on a malformed but decodable proof.** The proof's only structure is the stream's length, the openings' counts and shapes, and the `leaf_index` values. Every other size the verifier uses is derived from:

- the announced sizes, which are range-checked before use: `lib.rs:285-300` checks the high limbs, `log_inv_rate ∈ [1,4]` and `stack_log ∈ [16,30]`; `build_layout` (`layout.rs:634-645`) checks `log_memory ∈ [1,30]`, `rows ≤ 2^30` and `log_bytecode ∈ [4,34]`;
- the validated bytecode (`bytecode.rs:142-161`, short-circuit `&&` before any index);
- the constant protocol tables.

Each read that could fail is a `Result`:

- `Transcript::next` returns `StreamExhausted` (`transcript.rs:144-152`).
- `Transcript::merkle` checks the phase is present, every path's leaf length and height, and the positions, before hashing (`transcript.rs:183-212`).
- `finish` checks that everything was consumed.
- `multilinear_eval`, `Bytecode::evaluate`, `induced_weight`, `derive_config` and `verify_keccak` (`keccak.rs:250-253`, "the contract is an error and never a panic") return `Err` on a size mismatch.

I checked every panic site in 1.1 against the protocol-derived sizes:

- **`Sponge::absorb`'s assert.** Only grinds with nonzero bits set `ground`. Every sumcheck grind is `grinding_bits(n ≤ 8) = 0`, and so are the bus combiner/`y` grinds and Keccak's `grinding_bits(2)`. The nonzero ones are:
  - OOD, 15 bits: followed by `samples(vars)` with `vars = stack_log ≥ 16`, or `mu ≥ 6` at a non-final WHIR level.
  - The bus fingerprint: followed by `samples(16)`.
  - `xi`, Keccak's `s`, ring switch and WHIR fold: each followed by a `sample`.
  - WHIR query: followed by `sample_queries` with count ≥ 14.

  None of these is followed by an absorb or a second grind before a sample.
- **`sumcheck_round_poly`'s `count - 2`** (`transcript.rs:226`). Every caller passes a count of at least 3 (3, 4, `2^step + 1`).
- **`novel_basis`'s assert** needs `2^(mu+1) ≥ 2^mu + fold_count` at WHIR's final level. `derive_config` (`whir.rs:58-80`) leaves `mu ∈ [2,5]` there, since the loop runs while `remaining > 5` and folds by 4, and `fold_count = 4`. At `mu = 2` the inequality is tight (8 ≥ 8). At non-final levels `fold_count ≤ 6` and `mu ≥ 6`.
- **`fold_row`'s assert.** The lanes are `2^fold_count` by the Merkle shape check (`leaf_words` is 64 at level 0, `2·2^fold` below it), and there is one round per lane bit.
- **`subspace_roots`' `layer.remove(0)`.** The layer keeps at least one element in every iteration.
- **`bus_layout`'s `split_off(3)`.** The vector has at least 3 elements.
- **`dot`/`eq_eval`/`ring_weight` asserts.** Each is applied to equal protocol lengths:
  - the claim points against their placements' `variables`: memory and bytecode claims on `memory_low`/`bytecode_low`, table claims on `point[..height]`, `QKECCAK` on `[instance, slot]` (`log_steps + 6`), the public point;
  - the OOD point against `x[fold_start..]` (`mu`);
  - the ring weight's `r` (`log_steps + 6`) against `x[..variables of QKECCAK]`.
- **Indexing.**
  - `KECCAK_RC[12(m+1) - step - 1] ∈ [0,23]`.
  - Keccak's `slots[25(first+m)+l] < 64`, `eq_lane[along(..)/64] < 25`, and `segments[m]` with at most 2 segments.
  - The bus `point[..log_memory]`/`[..log_bytecode]`/`[..log_rows]` are within the push depth, since the push stacking contains all of them and every table pushes (`Flushes::pair`, `layout.rs:152`).
  - `table_sumcheck`'s `equality_point[variable]`, `variable < max height ≤ push depth`.
  - `Scaled::mul`'s index is masked below 1408.
  - `what[mu]` is in range because `Subspace::at` returns `mu+1` values.
  - `Form::evaluate`'s `column[index]` and `side_weights[slot]` depend on facts about the constant `tables()`: monomial columns below the width, at most 16 tuple slots, count blocks of one slot against `&[ONE]`.
  - `N_CONSTRAINTS` equals `constraints().len()`, which a Rust test pins (`layout.rs:695-703`).
- **Integer wrap.** The worst cases are `1 << (mu + rate) ≤ 2^34` and the stack sum `≤ ~2^43` with kappas up to 36 before the `stack_log` check. All fit in 64 bits, and none feeds an index unchecked.

**Heap.** The heap holds `0x58000000` bytes (1.375 GiB), and the allocator never frees, so every temporary counts. On a decodable input of fewer than `2^16` words:

- **Decoding**: at most about 5 MiB. The phase headers take at most `2^16·24` bytes, the paths `2^16/3·56`, the stream `2^15·16`, and siblings plus leaves at most `2^16·8`.
- **`Bytecode::new`**: at most about 12 MiB. The bytecode has at most `2^15` words, a power of two times 16 that must fit with its count. For each of at most 2 blocks of `2^14`: `group_by_word`'s 8 counting-sort passes copy a 256 KiB array each, `members` grows with doubling, the `Vec<u16>` positions take at least 8 bytes each, and `block_members` adds a sort with `2^14+1` keys. The IV preimage grows by doubling to at most 512 KiB.
- **`walk`**: a few MiB, because the verifier is succinct. Loop counts are at most 6 WHIR levels, 230 queries, 12 Keccak layers and a bus GKR depth of about 40. Single allocations are at most 1600·16 bytes (Keccak weights), `2^14·16` (`Bytecode::evaluate`'s eq table), and 22.5 KiB per `Scaled::new` (at most 6 of them). Nothing is sized by the stream length or the number of extra paths: the Merkle checks hash only after the count equals the query count.

The total is below about 50 MiB, a margin of more than 25× under 1.375 GiB. The argument is a bound on cumulative allocation, `NEXT_end ≤ NEXT_start + B(sizes)`, which is affine in the input length plus a constant. Because the margin is large, the per-function budgets in the proof can be very loose.

### 1.3 `decodeInput` against what the guest and verifier assume

`decodeInput` checks only the framing. The verifier's own validation turns everything else into `Err`, which becomes `REJECT`:

- the bytecode encoding (`Bytecode::new`);
- the announced sizes;
- the stream length (`StreamExhausted`/`StreamNotConsumed`);
- the number of phases and paths, leaf lengths, heights and positions (`MerkleOpening*`);
- the stacked claim count (`StackedClaims`, `lib.rs:179`).

`MainSpecB` does not need `decodeInput` to check any of these, because the verifier never panics on them.

### 1.4 Supporting evidence (not proof)

`notes/total-correctness.md:7` reports an abort study: runs of the verifier on generated and mutated proofs reached neither the allocator's abort nor a panic. `replay_unchecked`'s documented contract (`lib.rs:218`) and the `keccak.rs:248-249` comment state that panic-freedom on malformed proofs is a design goal. The aggregation relies on it for children.

### 1.5 Counterexample classes

None found. The near-misses checked above:

- `novel_basis` at `mu = 2` is tight but holds.
- `count - 2` is never reached with `count < 2`.
- The `ground` assert is unreachable because every nonzero grind is immediately followed by a sample.
- `with_capacity(n)` before reading is reachable only on non-decodable inputs.

### 1.6 Residual doubt

- **Compiled code.** Some code exists in the binary but not as a source-level check: the alloc-failure `panic_nounwind_fmt` branches, and `extend_trusted`'s "capacity overflow". Both are dead given `AllocSpecT`, but the proof must show it at each site.
- **Facts about the constant `tables()`.** I read them in the source but did not re-derive them: monomial columns below the width, slot counts at most 16, every table having push flushes.
- **The guest/`readInput` correspondence** is checked by reading only, as `notes/total-correctness.md:7` says.

None of these looks likely to fail.

## 2. How the proof would go

### 2.1 Why the existing contracts do not compose to it

Every total contract on the path to `halt` has `Stop := AbortStop`, `a0 = 2` (`Rv64mc/Core/AbortStop.lean`). Their preconditions are memory windows and vector headers only. For example, `fold_row`'s `PreT` (`Rv64mc/Proof/Whir/FoldRowT.lean:37-44`) asks for a `VecT` and a rounds window, says nothing of the row's length, and has `Post := True`. `HoldsT.call` (`Rv64mc/Core/HoldsT.lean:240-255`) requires the caller's `Q` at every callee stop, so one `AbortStop` callee forces `AbortStop` on every ancestor.

Only `alloc` has a finer stop already: `AllocStop`, "heap exhausted for this request" (`Rv64mc/Proof/Runtime/AllocT.lean:34-39`).

### 2.2 A second contract per function

Yes: these compose bottom-up exactly as `MainSpecT`'s do. The proposed vocabulary:

- **`BudgetStop env B`**: `fun regs m r' _ => r'.x10 = 2 ∧ env.heapEnd < env.next m + B regs m`. This is "abort only when the heap at entry cannot hold this call's budget", the generalization of `AllocStop`.
  - At a call it composes by accounting. The callee's stop at entry state `m₁` implies the caller's if `next m₁ - next m₀ + B_callee ≤ B_caller`.
  - It weakens to `AbortStop` by `mono_stop`, so the old `T` contracts stay valid as corollaries.
  - A function that does not allocate gets `Stop := False`.
- **Shape preconditions and postconditions**: lengths of the `Vec`s passed and returned, small integers (layout sizes, `mu`, fold counts), and the transcript invariant (`ground = none` at entry and exit, `stream_offset ≤ stream.len`). The postcondition also gives `next m' ≤ next m + B regs m`.
- **`main`**: `Stop := MainStopB words`. This needs one functional invariant of `main`'s parsing loops: after the guest has consumed `k` words, the rest is what `readInput` would have left after the same prefix, so a read on an exhausted slice implies `readInput.run words = none`. Combined with "decodable ⇒ every count < 2^16 ⇒ every reservation fits", this discharges the decoder's aborts. Below `main`, `verify_execution` and `Bytecode::new` are called only after decoding succeeded, so their preconditions may assume the bounds a decodable input gives (`bytecode.len ≤ 2^15`, `Bytecode` validated). That makes every function below them `Stop := False` or `BudgetStop`.

**A cheaper alternative route worth prototyping first.** Today's `HoldsT.of_holds`/`and_contract` (`Rv64mc/Core/HoldsTOfHolds.lean:44-56`, `Rv64mc/Total/Combine.lean:209-225`) combine a total and a partial contract but keep the total's `Stop`.

A new combinator `TContract.narrow_stop` would take a partial `Contract` in a context `noAbortCtx`, where a halting `ECALL` with `a0 = 2` is neither a step nor an accept. Such a partial contract proves the abort halt is unreachable under its precondition. Combined with the existing `T` contract, it yields `Stop := AbortStop ∧ False`. The combinator is about 100 to 200 lines beside `and_contract`.

The no-abort proofs would then be **partial**: no termination measures and no `WinOk`, reusing the `T` contracts for both. They could also be the same proofs as `MainSpec`'s functional partial contracts, with the shape and heap conjuncts added. The decisive point for merging is that every verifier function is called only on decodable inputs, so `MainSpec`'s contracts lose nothing by assuming the no-abort preconditions.

### 2.3 Which functions, and what each needs to know

All 166 non-leaf functions that reach `halt`. The 12 leaves keep their `NoReturn` contracts, and callers show that they are not called. The 63 functions that do not reach `halt` need nothing. Below, by track (instructions, loops):

| track | functions (cg idx) | instr | loops | value information needed |
| --- | --- | --- | --- | --- |
| T1 alloc/iter monomorphs | 3, 37, 41, 63, 40, 154, 183, 142, 222, 39, 55, 92, 153, 62, 221, 91, 201, 147, 125, 65, 166, 81, 118, 165, 129, 124, 168, 115, 169, 173, 178, 38, 117, 84, 106, 58, 160, 176, 143, 159, 212, 202, 141, 110, 87, 199, 171, 172, 64 (49) | 2312 | 28 | `Vec` header: len, cap, ptr. `size·elem ≤ isize::MAX` (no capacity overflow). Growth: new cap = `max(2cap, cap+1, 4)`, and bytes leaked ≤ 2·final cap·elem. `GenericShunt`/`SpecFromIter`: result len = n on `Ok`, budget ≤ 2n·elem + c. Mostly parametric in the element size; the 14 `grow_one` and 7 `reserve` monomorphs share code shapes. |
| T2 field and multilinear | 95, 30, 26, 29, 33, 31, 98, 32, 28, 94, 24, 27, 53, 23, 102, 96, 101, 131, 93, 59, 137, 90 (22) | 1586 | 34 | `eq_kernel` returns `2^len` (budget `16·2^len` plus one 22.5 KiB `Scaled` table per variable with at least 2^8 uses). `dot`/`eq_eval`: equal lengths in the precondition, `Stop := False`. `Scaled::mul`: the masked index. `E::sum` closures: index ranges, e.g. bytecode positions `< 2^min(14, log len)` from `Bytecode::new`. `stack_point`/`eq_above`: `variables ≤ stack_log`/`point.len`. No field values. |
| T3 transcript and Merkle | 113, 112, 52, 109, 149, 120, 51, 132, 44, 119, 107, 78, 85 (13) | 1012 | 13 | `TranscriptOk`: `ground` none or some, as the protocol dictates. `next_scalars`/`samples` lengths. `sumcheck_round_poly` count ≥ 2. `merkle` returns `queries.len()` slices of `leaf_words`. `hash_leaf`/`root` budget in `leaf.len()`. |
| T4 bytecode | 216, 220, 219, 218, 217, 215, 161 (7) | 1057 | 19 | `BytecodeOk`: `len = 16n`, `n` a power of two at most `2^15` (from the input bound), blocks and positions in range. Budget linear in `len`. `evaluate` returns `Err` on a length mismatch. |
| T5 layout | 167, 177, 180, 49, 148, 162, 146, 174, 145, 179, 192, 200, 163, 150, 193, 194, 181, 186, 205, 204, 207, 182, 211, 203, 198, 209, 195, 210, 197, 196, 187, 189, 190, 191, 188, 175, 45 (37) | 4006 | 51 | **Integer-level functional correctness.** `tables()` is a constant: monomial columns below the width, at most 16 slots, owners below 6, padding length = width. `build_layout` gives `LayoutOk`: every placement's `variables ≤ stack_log`, column claims' kappas, keccak shape (`log_steps ∈ [9,30]`, depth 12, 2 segments). `stack_offsets`/`bus_layout`: push depth ≥ `log_memory`, `log_bytecode` and every block's `log_rows`, and `< 64`. The Model has pieces of this (`Rv64mc/Model/Walk.lean:162` `buildLayoutRust_bounds`, `LayoutBounds`), but the binary-to-Model link for this family is still class C/D in `notes/status.md`. |
| T6 WHIR and ring switch | 103, 83, 100, 79, 77, 75, 134, 82, 116, 126, 133, 76, 61, 80, 86, 97, 99, 88, 89, 74, 66 (21) | 2772 | 53 | `derive_config`'s output exactly, which gives `mu ∈ [2,5]` at the last level, `fold ≤ 2^mu` and levels ≤ 6. `Subspace` sizes `mu+1`. `novel_basis` count ≤ `2^len what`. `fold_row` lanes = `2^rounds`. **`StackClaimsOk`: every stacked claim's point has length `stack_log`.** This is a representation predicate over a `Vec<(StackWeight, E)>` of enums with `Vec` payloads, built in bus, table, Keccak and public-input phases and consumed in closure 74. |
| T7 Keccak | 36, 140, 138, 139, 60 (5) | 1643 | 38 | Shape: `claim.point` length `log_steps - 4 + 1`, `mu` 16, weights 1600, `KECCAK_RC` range. |
| T8 bus | 155, 158, 130, 54, 152, 48 (6) | 2170 | 45 | GKR depth and step shapes, the forms' owners and slots, `n_constraints` consistency, column-claim point length = placement `variables` (feeds T6's `StackClaimsOk`). |
| T9 top | 4, 5, 47, 42, 214, 7 (6) | 1205 | 23 | `walk`: its own checks (`stack_log`, rate) are local. `main`: the decoder invariant against `readInput`, "decodable ⇒ counts < 2^16", and the heap total. |

### 2.4 Does it need `MainSpec`-style functional correctness?

**Partly.** It needs no field-value correctness: not of `E`/`K` arithmetic, Keccak-f, hashes, eq or sumcheck values. It does need:

- **Shape correctness everywhere**: the lengths of every `Vec` crossing a call, and the transcript's `ground` state.
- **Integer functional correctness** of the layout family, `derive_config` and `bus_layout`. Their outputs index everything else.
- **`main`'s parsing** against `readInput`.

The first two are exactly the parts of `MainSpec`'s campaign that are still class D for the layout family. So `MainSpecB` and `MainSpec` share their hardest prerequisite.

## 3. Estimate

- **Size**: 166 functions, 17,763 of 20,878 instructions (85%), 304 loops. 49 functions (8,567 instructions) contain a direct panic site. 136 functions (15,995 instructions) allocate, directly or through callees. The largest:

  | function | instructions | loops |
  | --- | --- | --- |
  | `verify_bus_balance` 48 | 949 | 16 |
  | `verify_whir` closure 74 | 928 | 15 |
  | `walk` 42 | 762 | 16 |
  | `verify_keccak` 60 | 626 | 24 |
  | `table_sumcheck` 54 | 517 | 16 |
  | `build_layout` 45 | 509 | 11 |
  | `verify_layer` 138 | 481 | 4 |
  | `verify_gkr_grand_products` 152 | 462 | 13 |
  | `flushes_keccak` 187 | 370 | 7 |
  | `main` 7 | 287 | 7 |
  | `is_valid_encoding` 216 | 287 | 2 |

- **Effort, standalone total-contract route**: roughly 0.8 to 1.2× the `MainSpecT` campaign, which took 272 `*T` modules and about 83k lines over 2026-11-20 to 11-28 with parallel workers. The symbolic stepping (`rv_auto`) and loop skeletons are reused, but every loop invariant gains shape and `NEXT` conjuncts and every call site gains obligations. On top of that come the T5 integer functional specs and `main`'s decoder invariant. The partial `noAbortCtx` route is cheaper per function (no measures, no `WinOk`) and is best merged into `MainSpec`'s campaign; its increment over `MainSpec` is mainly the heap budget.
- **The hardest pieces**:
  1. T5's `LayoutOk` from `tables()`/`build_layout` (4k instructions, 51 loops, a constant heap structure of `Form`s).
  2. `StackClaimsOk` across bus, table, Keccak and WHIR (enum-with-`Vec` representation).
  3. Heap accounting through the generic `Vec`/iterator monomorphs with leaked growth.
  4. `main`'s decoder invariant.
  5. Re-stepping the four largest functions with richer invariants (`verify_bus_balance` already needed 69 s and extra heartbeats in the sweep, `notes/proof-cost.md`).

### Proposed waves and tracks (in the style of `campaign/PARALLEL.md`)

| wave | track | functions, in order | first steps / waits |
| --- | --- | --- | --- |
| **B0 design** (coordinator plus 1 worker) | vocabulary | `BudgetStop`, its call lemma (budget accounting) and `mono_stop` to `AbortStop`; `VecLen`; `TranscriptOk`; `BytecodeOk`; `LayoutOk` and `StackClaimsOk` as Model-level predicates; `readInput` progress lemmas (Lean only); optionally `noAbortCtx` and `TContract.narrow_stop` | **Prototype on `fold_row` 83, `novel_basis` 116 and `eq_kernel` 137 under both routes and pick one** before any track starts. Fix the `env` docstring caveat. |
| **B1 leaves** (5 tracks at once) | T1 alloc/iter (49, 2312) | `try_allocate_in` 3, 37, `finish_grow` 41, `grow_amortized` 40, the `grow_one`s, the `reserve`s, `from_elem`s, `clone`s, `concat`s, `GenericShunt`s, `extend`s | independent; everything else waits on 37/40/41 and the `grow_one`s |
| | T2 field/multilinear (22, 1586) | `Scaled::new` 96, `mul` 95, `E::sum`s, `dot` 28, `eq_eval` 98, `powers` 53, `selector_point` 102, `stack_point` 131, `eq_above` 101, `eq_kernel` 137, `multilinear_eval` 59, 90 | needs T1's `from_elem`/`collect` |
| | T3 transcript/Merkle (13, 1012) | `Sponge::absorb` 112, `duplex` 113, `sample` 52, `absorb_nonce` 149, `next_scalar` 109, `grind_check` 51, `samples` 132, `next_scalars` 44, `hash_leaf` 120, `root` 119, `sumcheck_round_poly` 107, `merkle` 78, `sumcheck` 85 | **85 first among the mid-level waits** (as in the T campaign) |
| | T4 bytecode (7, 1057) | 216, 220, 219, 218, 217, `Bytecode::new` 215, `evaluate` 161 | 161 waits on T2's 137 |
| | T5 layout (37, 4006) | `Form` term/add/add_scaled/evaluate/sum, `Flushes::*`, `flushes_*`, `tables` 175, `column_kappas` 181, `stacked_blocks` 186, `stack_offsets` 174, `stack` 182, `bus_layout` 150, `build_layout` 45 | the longest track; start it first; coordinate with `MainSpec`'s layout work |
| **B2 mid** (3 tracks) | T6 WHIR/ring (21, 2772) | `derive_config` 75, `sample_queries` 77, `subspace_*` 126, 76, 79, `novel_*` 116, 80, `fold_row` 83, `ext_row` 82, `ring_*` 103, 133, 134, 61, `induced_weight` 97, `GluedWeight` 89, `StackWeight` 99, closures 86, 88, `verify_whir` closure 74, `verify_stacked_opening` 66 | needs T3 and `StackClaimsOk` |
| | T7 Keccak (5, 1643) | `linear_transpose` 36, `instance_weights` 140, `verify_layer` 138, `open` 139, `verify_keccak` 60 | needs T2's 137, T3's 85 |
| | T8 bus (6, 2170) | closures 155, 158, `on_stack` 130, `table_sumcheck` 54, `verify_gkr` 152, `verify_bus_balance` 48 | needs T5's `LayoutOk`, T3's 85, T4's 161 |
| **B3 top** (sequential) | T9 (6, 1205) | `Input::word` 4, `digest` 5, `read_ood` 47, `walk` 42, `verify_execution` 214, `main` 7; then `Final/MainSpecBProof.lean` and the image `Table` instances | needs everything |

Batches of 4 to 12 functions per worker session, with a review per batch, as in `PARALLEL.md`. The critical path is T5 → T8 → T9, and T3 → T6 → T9.

### Top three risks

1. **T5's integer functional correctness (`LayoutOk`).** It is the deepest value-level prerequisite, still class D in the partial campaign, and every downstream shape fact (bus depth, claim point lengths, Keccak shape) hangs on it.
2. **The heap budget.** `NEXT` bounds must be added to every loop invariant of 136 allocating functions, including generic iterator and `Vec`-growth monomorphs whose allocation depends on `size_hint` and leaks under a bump allocator. It is true with a 25× margin, but it touches the most proofs.
3. **Cross-cutting representation invariants threaded through big functions.** These are `StackClaimsOk` (enums with `Vec` payloads, from four producers to one consumer), `TranscriptOk.ground`, and `main`'s decoder invariant against `readInput`. They are proved in the largest, most path-heavy functions (`verify_bus_balance`, closure 74, `walk`), where the T campaign already hit heartbeat and path-explosion limits.

**An option only the user can decide**: a weaker `MainStopB` that also allows `a0 = 2` when the heap is exhausted would remove risk 2 entirely. That would cut perhaps 30 to 40% of the work, but it gives up "no out-of-heap", which the statement explicitly promises.
