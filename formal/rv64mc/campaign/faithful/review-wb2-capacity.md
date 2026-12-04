# Review of wave B2's capacity conjuncts (`22789a30ed`)

Scope: the capacity conjuncts `22789a30ed` added to `FromElemFormPost`, `FromElemFormsPost`, `BusLayoutPost`, `SelectorsPost`, `FrameworkPost` and `TableSumcheckPost` (rows, points), and the two copies in `Bus/Pending.lean`. Read-only on Lean. Worktree `leanVM-t12`, branch `formal/rv64mc-faithful-wb2`.

**Verdict: every conjunct added is true of the image and on the right word, and both copies are verbatim. One major gap: the only capacities a caller grows afterwards, the inner `Form.terms` capacities of `forms`, are not pinned by `FromElemFormsPost`, and `verify_bus_balance`'s budget assumes them. One list to change, below.**

## What was checked

- **Copies.** `OptPlacementAtH` in `Bus/Pending.lean` against `1dca852de3:Shared/Repr/Layout.lean`, and `HdrH` to `AddScaledC` against `38d1d2d2d4:Shared/Contracts/Layout.lean`: extracted both ranges and `diff`ed them, 11 and 57 lines, no difference. `Shared/Repr/Layout.lean` is the same file at both commits, and `38d1d2d2d4` is the last commit of `formal/rv64mc-faithful-wl1b` touching either file.
- **Rust and std.** `crates/verifier/src/bus.rs` (`bus_layout`, the `framework` closure, the selectors' `collect`, `table_sumcheck`) against the image's toolchain, `nightly-2026-10-03` (`guest/rust-toolchain.toml`), whose `library/alloc/src/vec/mod.rs` I read for `split_off`.
- **Representation.** `VecAtH` (`Shared/Repr/Vec.lean:51`) has the capacity existential, `< 2^64`, with `BufH` on `sz * cap`; each new conjunct fixes the header word, so it determines that existential where the right side is below `2^64`, which each `Pre` or `VecAtH` itself gives.
- **Fuzz.** The committed logs match the commit message (`run_fuzz_b2_*_9731.log`: 2000 runs each, 0 failures, covering `fw=0 nb=0`, `fw=0 nb>0`, `fw=3 nb=0`, `n=0` for selectors and `from_elem_forms`, element capacities above the length; `b2-cap-off` 270/300). I reran `from_elem_forms` in a scratch copy of the harness with one more check (finding R1).
- **Build.** The six `Defs.olean` and `Pending.olean` are newer than their sources; nothing rebuilt.

## Per conjunct

| Conjunct | Code | Empty and edge paths | Verdict |
| --- | --- | --- | --- |
| `FromElemFormPost`: cap `3` (`FromElemForm/Defs.lean:49`) | `vec![Form::default(); 3]`: `with_capacity(3)`, then `extend_with` | `n` is constant-folded, no empty path | true |
| `FromElemFormsPost`: rows' cap `= a2` (`FromElemForms/Defs.lean:61`) | `with_capacity(n)` | `n = 0`: cap `0`, element dropped | true |
| `FromElemFormsPost`: row `j`'s cap, `fs.length` for a clone, the element's entry word for the last (`:62` to `:65`) | `<[Form]>::to_vec`: `with_capacity(len)`; the last row is the element moved | `fs = []` with element cap above `0`: clones `0`, last the element's; `n = 0` vacuous | true |
| `BusLayoutPost`: `framework` cap `fl.length + bl.length`, `tables` cap `bl.length` (`BusLayout/Defs.lean:82` to `:85`) | the `collect` over `Zip` is `TrustedLen`, not in place (`Zip`'s `SourceIter` is its first half, a slice iterator; and 16 bytes against 8): `with_capacity(n)`; `split_off(k)`: `with_capacity(n - k)`, `self` keeps `n` | `n = 0`: both `0`; `k = n`: `tables` `0`; `k = 0 < n` (the count side): `framework` is empty with cap `n` and owns a block, which `PVecAtH` allows and `busLayoutP` charges | true |
| `SelectorsPost`: cap `pls.length` (`Selectors/Defs.lean:80`) | `slice::Iter.map(..).collect()`, `TrustedLen` | `pls = []`: `(0, 8, 0)` | true |
| `FrameworkPost`: cap `3` (`Framework/Defs.lean:76`) | `vec![a, b, c]`: a boxed array of three | returns only where the Model does | true |
| `TableSumcheckPost`: rows' cap `tables.length` (`TableSumcheck/Defs.lean:169`) | `Vec::with_capacity(tables.len())`, `push` at most `min(tables, heights)` times: no growth | `tables = []`: cap `0`; fewer heights: cap stays `tables.length` | true (capture only, 6 tables each time) |
| `TableSumcheckPost`: row `k`'s point cap `rows[k].1.length` (`:170` to `:172`) | `point[..height].to_vec()`: exact | `height = 0`: cap `0` | true (capture only) |

Each is on the capacity word of the returned `Vec` (`Vec.cap = 0`, the header's first word, or the element header inside the returned buffer), not on a length, and none constrains a capacity-0 pointer (`WFcommon.md`, "Never constrain an empty buffer's pointer").

## Findings

### R1 (major) The capacities the caller grows are the ones left unpinned: `forms[k][side].terms`

- **Where:** `Rv64mcFaithful/ProofF/Bus/FromElemForms/Defs.lean:56` to `:65` (`FromElemFormsPost`); consumer `Rv64mcFaithful/ProofF/Bus/VerifyBusBalance/Defs.lean:235` and `:187` to `:203` (untracked draft).
- **Issue:** `WFcommon.md`'s rule (in `leanVM-t11`'s copy, line 58; this worktree's `WFcommon.md` predates it) is that a caller summing the peaks of repeated calls on one `Vec` needs its exact capacity. In `verify_bus_balance` the vectors that are grown afterwards are not the rows (`cap = n`) nor a row's `Vec<Form>` (`cap = 3`), which are only indexed and dropped: they are each form's `terms`, through `forms[block.owner][side].add_scaled(..)` (`bus.rs:231`). `AddScaledC`'s peak is `addScaledP f g (memNat m a0)`, a function of the entry capacity, and its post chains `capTo` from it. The draft budget starts that chain at zero: `vbbP`'s `fc0` is `List.replicate l.tables.length (List.replicate 3 0)`. `FromElemFormsPost` says nothing of those words.
- **Not derivable:** for `FromElemFormPost` it is: with `be = []` the blocks are `[b]`, so every element owns nothing and `BufH ptr (40 * cap) []` gives `cap = 0`. For `FromElemFormsPost` it is not: `FreshBufs live be bs live'` lets `bs` hold any number of new blocks, so a state where a cloned form has `len = 0`, `cap = 4` and owns a fresh 160-byte block satisfies the post (the code never produces it). `growsP` is not monotone in the entry capacity (`growsP sz 3 5` is `alignSize (6 sz)`, `growsP sz 0 5` is `alignSize (4 sz) + alignSize (8 sz)`), so `vbbP` cannot be proved an upper bound from an unknown capacity either.
- **True of the code:** `Form::clone` is `terms.to_vec()`, `with_capacity(0)` for a form with no term whatever the source's capacity; the last row is the element's buffer, untouched. Checked on the image: scratch copy of the harness with the check "form `i` of row `j` has capacity `0` for `j + 1 < n`, the element's form `i`'s entry capacity for `j + 1 = n`": `fuzz_b2.py genF.elf from_elem_forms 2000 9731`, 0 failures (the generator gives element forms capacities `0`, `1`, `2`); with the reference forced to `0` for the last row too, 152 of 600 fail, so the check bites.
- **Fix:** add to `FromElemFormsPost`, for `j < a2` and `i < fs.length`, with `rj := m'.getMem (m'.getMem (a0 + Vec.ptr) + 24 j + Vec.ptr)`: `m'.getMem (rj + ofNat (Form.byteSize * i) + ofNat (Form.terms + Vec.cap)) = if j + 1 = a2 then m.getMem (m.getMem (a1 + Vec.ptr) + ofNat (Form.byteSize * i) + ofNat (Form.terms + Vec.cap)) else 0`, with its Python mirror in `FromElemFormsC.post` (`snap` already reads the element). For symmetry state the same in `FromElemFormPost` (forms 0 and 1 capacity `0`, form 2 the element's entry capacity), so that the caller's `fc0` follows from two posts and not from a block-counting argument.

### R2 (minor) `BusLayoutPost`'s comment describes a `split_off` the toolchain does not have

- **Where:** `Rv64mcFaithful/ProofF/Bus/BusLayout/Defs.lean:80` to `:81`.
- **Issue:** "at `k = 0`, `split_off` hands the whole vector over and gives `framework` a new one of capacity `n`" is the `at == 0` special case that std removed; `nightly-2026-10-03`'s `split_off` always allocates `other` with `with_capacity(len - at)` and leaves `self` its buffer. The numbers in the conjunct are the same either way, and the module docstring (line 10, "the framework's keeps the whole capacity") is right; only the comment would mislead the proof's author about which buffer is the new one.
- **Fix:** drop the parenthesis, or say "at `k = 0` both have capacity `n`: `framework` keeps the buffer, empty".

### R3 (minor) `TableSumcheckPost`'s capacities rest on capture alone, and the evaluations' is still open

- **Where:** `Rv64mcFaithful/ProofF/Bus/TableSumcheck/Defs.lean:169` to `:172`; `contracts/bus_b2.py`, `TableSumcheckC.post`.
- **Issue:** the two conjuncts are right by the source, but the only runs are the fixtures' 23 calls, all with six tables and six heights: `tables = []`, fewer heights than tables and a height of `0` are never exercised (`table_sumcheck` has no `fuzz_b2` mode; `status.md` already lists the contract as `frozen`, not `fuzzed`). The evaluations' capacity (`rows[k].2`) is left unpinned, as the commit says. Nothing grows these vectors (`walk` reads and drops them), so neither blocks a caller.
- **Fix:** none needed before the proof; when `NextScalarsC` pins its capacity, add the evaluations' as the last of `collectCaps width` (`0` for width `0`). Note in the status line that the rows' and points' capacities are capture-checked only.

### R4 (nit) Two shapes for an element's capacity word

- **Where:** `FromElemForms/Defs.lean:63` to `:64` adds `ofNat (24 j)` then `ofNat Vec.cap`, as `VecAtH`'s element address does; `TableSumcheck/Defs.lean:170` to `:171` folds `48 k + f0 + cap` into one `ofNat`.
- **Fix:** write the second as `ptr + ofNat (VecEVecE.byteSize * k) + ofNat VecEVecE.f0 + ofNat Vec.cap`, so that it rewrites against `RowsAtH`'s and `RowAtH`'s addresses without `BitVec` arithmetic.

## Not findings

- `FrameworkPost`'s `GenF.Layouts.Vec.cap` beside the module's own `def cap` (the capture word): the qualified name resolves to the layout's; the module's olean is fresh.
- `BusLayoutPost` at `k = 0 < n`: an empty `framework` owning a block is what the code leaves, `PVecAtH` represents it (`BufH` on `16 n`), and `busLayoutP`'s last term charges the second buffer.
- B1's `Claim`, `ClaimsFrom` and `TryMap` capacities, left to the proof track by the commit: out of this review's scope.

## To change

1. R1: pin the inner `Form.terms` capacities in `FromElemFormsPost` (and `FromElemFormPost`), with the mirror.
2. R2: correct the `split_off` comment in `BusLayoutPost`.
3. R3, R4: optional (a status note; one address shape).

## Round 2 (`f45e17bd01`)

Scope: R1's fix, R2 and R4, and the re-copied `StackOffsetsPre`.

- **R1, fixed, true, on the right words.** `FromElemFormsPost` (`FromElemForms/Defs.lean:67` to `:77`): for `j < a2`, `i < fs.length`, the word at row `j`'s pointer (`m'` at the rows' pointer `+ 24 j + Vec.ptr`) `+ Form.byteSize * i + (Form.terms + Vec.cap)` is `0` for a clone and, for `j + 1 = a2`, the entry word at the element's pointer (`m` at `a1 + Vec.ptr`) with the same offsets. That is form `i`'s `terms` capacity in each row, and the element's own at entry. `FromElemFormPost` (`FromElemForm/Defs.lean:50` to `:54`): forms 0 and 1 are `0`, form 2 the entry word at `a1 + Form.terms + Vec.cap`, the element being a `Form` at `a1`. The earlier rows' conjunct is now parenthesised, so the new `∀` is a separate conjunct. These are the statements my scratch check of round 1 ran (2000 runs, 0 failures).
- **Mirror.** `FromElemFormsC.snap` reads the element's forms' capacities at entry and `post` compares every row's against `0` or them. `FromElemFormC.post` already asked forms 0 and 1 `cap = 0`, `len = 0` and form 2 equal to the element's three entry words; its fuzz gives the element capacities `0`, `1`, `3` (`run_fuzz_b2_from_elem_form_9741.log`: 457 at zero, 485 above, 0 failures). `run_fuzz_b2_from_elem_forms_9741.log`: 2000 runs, 0 failures.
- **`b2-terms-cap` is real.** It asks the last row's capacities to be `0` as the clones'; it fails exactly where the element has a form of capacity above `0` and `n ≥ 1`: 136 of 600 (`run_fuzz_b2_from_elem_forms_mutation_b2-terms-cap_9742.log`), the same share my own mutation had (152 of 600 on another seed). The passes are the runs with `n = 0`, no form, or all capacities zero.
- **R2, R4: done as stated.** `BusLayout/Defs.lean:80` to `:81` now says `framework` keeps the buffer and `split_off` gives `tables` a new one. `TableSumcheck/Defs.lean:170` to `:172` adds `48 k`, `f0` and `Vec.cap` separately.
- **`StackOffsetsPre`.** The definition and its docstring in `Bus/Pending.lean` against `3c23e7f477:Shared/Contracts/Multilinear.lean`: 11 lines, no difference. Its fifth conjunct at `bus_layout`'s call holds without anything from `BusLayoutPre`: in the template (`GenF/Tmpl/Verifier/Bus/BusLayout.lean`, the call to `L.stackOffsets`) `a0` is `bus_layout`'s `sp`, `a1` is `x18`, the pointer `allocate_first_fit` returned for the `sizes` buffer, and `a2` is `n`. It is `sizes` that is passed, never the `fl` slice, so the `KeptH` input plays no part. For `n = 0` the first disjunct holds. Otherwise the buffer is a block in use of `alignSize (8 n) ≥ 8 n` bytes at `a1`, so `a1 + 8 n ≤ b.stop ≤ l.hi ≤ alloc.top` (`Canon.stop_le_hi`, `Canon.hi_le_top`), `alloc.top ≤ staticLo ≤ staticHi ≤ stackLimit` (`EnvH.layout`), and `stackLimit ≤ sp` at the call (`HoldsH.pre`'s `stackLimit + need ≤ top`, the callee's `need` below `bus_layout`'s frame, the same bound `HoldsH.call` asks as `hstack`): the third disjunct. A stack frame cannot meet a heap block in any `EnvH`.
- The six oleans touched are newer than their sources; nothing was rebuilt here.

Still open, neither blocking: R3 (`TableSumcheckPost`'s capacities capture-checked only, the evaluations' unpinned), now noted in `status.md`.

B2 capacities fit
