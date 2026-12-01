# Adversarial review of batch H0 (a provable heap bound for llff)

Reviewed: `formal/rv64mc/Rv64mc/Heap/{Llff,Canon,Bound}.lean` at `c6dcbd696` (and `7d0950803`) in `leanVM-t7`, the brief, `review-s0.md` finding C1, the defence, and the harnesses in `scratchpad/runH0/`. Nothing in the worktree was edited or built. My scratch work is in `scratchpad/review/h0/` (`diff/`: a differential test of the Lean model against the real crate; `build/`: scratch copies of the three Lean files, compiled with probes; `loopsearch.py`, `exh.py`: searches on the sort loop). Nothing is left running.

## Verdict

**H0 is sound as research and its Lean base holds up. No critical finding. The headline total (1,248.7 MB) is not yet what anyone is proving, and four major points must be settled before F1 fixes its contract shape.**

- The model is a faithful transcription of llff 0.10.6, and I closed the one evidence gap the defence admits: the committed Lean definitions now agree with the real crate on 320,800 random operations.
- The Lean statements are non-vacuous, carry no hidden hypotheses that matter, and depend only on `propext`, `Classical.choice`, `Quot.sound`. A scratch build of the three files is clean (rc 0 each).
- I could not beat the two-slot bound `τ + 2056 + 2S`. Exhaustive search on scaled-down instances and hill climbing at the real constants both land exactly on it, with no creep over 40 passes.
- The numbers fit `H` at `2S` (margin about 228 MB) and at `3S` (margin about 119 MB, not the defence's 124). At `4S` the margin is about 10 MB, not 19.

## Major

### M1. The headline bound rests on a lemma that is unproved, and the lemma being proved now is a weaker one

- The defence states that `τ + 2056 + 2S` is not proved. The uncommitted `Heap/SortLoop.lean` in the worktree targets `τ + 3S + 2072` for `S ≥ 2056` instead (a window invariant), so the total the campaign will actually have is the `3S` one.
- At `3S` I get 1,357.3 to 1,357.7 MB (verify counted as 8 MB or 8 MiB), 92.0% of `H`, margin about 119 MB. The extra is 416 nonzero blocks times 262,144 = 109,051,904 bytes. The defence's 1,353 MB and 124 MB do not follow from its own figures. At `4S` it is about 1,466.6 MB, margin about 10 MB (defence: 1,457 and 19).
- Two shape gaps between the proved copy loop and the real loop, both easy but both needed:
  - `copyLoop_hi` assumes `x.size = S`. In the first pass the old copy is the `Filter` collect's buffer, `16 * cap` bytes with `cap` a power of two, not `16m`. The lemma must take `x.size ≥ S` (it then suits `S`, since both are multiples of 16).
  - `S ≥ 2056` excludes blocks with fewer than 129 nonzero words. They need their own (pure vtop) bound; it is small, at most `8 * (2056 + S)` per block.
- The three-line proof sketch for `2S` is incomplete: "the top then falls back" needs an invariant, not just the two observations given. The `3S` window route is the right call.
- Evidence for `2S + 2056` (mine, independent of `loopsearch.rs`):
  - exhaustive, scaled: starts size 24 and 40, `S` from 16 to 96, up to 3 holes of every size up to `2S + ST + 32`, `x` in every position and adjacency, `x.size` in `{S, S+16, 2S}`, 12 passes (3.9M states); and 4 holes at `ST = 24, S = 32` (2.4M states). Maximum is exactly `ST + 2S`, never above.
  - hill climbing at 2056 with `S` from 16 to 262,144, 8 and 40 passes: exactly `2056 + 2S` for `S ≥ 2048`, and only `2056 + S` for `S ≤ 1536`. The top alternates between `S` and `2S` above `τ` afterwards, no creep.

### M2. 1,038.9 MB is bound E evaluated on one trace, and a uniform per-block constant does not fit

- `abs_e` computes E from the events of a given input. The figure is `keccak-19`'s, not a maximum derived over all valid bytecodes. I rederived it by hand and agree with every term (free block 3,278,680; one-value block 1,247,400; total `32 * (8 * 3,278,680 + 5 * 1,247,400)`), and I believe all-KECCAK, all-distinct is the maximizer to within kilobytes, but that argument is nowhere written.
- The pilot target "`block_members` at `D = 3,278,862` per free block" cannot be the only contract: 512 blocks at that constant is 1,678.8 MB, above `H`. The 1,038.9 MB needs three block classes read off `is_valid_encoding_of_a_leanisa_program`: slots 0 to 2 are zero (`D = 0`), slots 3 and 12 to 15 hold few distinct values, slots 4 to 11 are free. So `block_members` needs a bound parametric in the nonzero count `m` and the distinct count `d`, and `Bytecode::new`'s proof must derive the classes from validity. This is a proof obligation the defence does not list.
- Slot 3 is not a one-value slot. It may hold any `1 << op`, so up to `OP_KECCAK + 1` distinct values per block. The effect on E is tiny (about 1 KB per block if a few instructions differ, and mixing ops costs more in the free slots than it gains), but the class bound must be stated for `d ≤ OP_KECCAK + 1`, not `d = 1`.
- The parametric bound needs two amortized lemmas about `Vec` growth under vtop, where nothing pops during the grouping loop: an inner `Vec<u16>` with `c` positions allocates at most `16c` bytes in total over its reallocations (I checked: `2^(k+2) + 16` for `c` in `(2^(k-1), 2^k]`), and `members` at most `64 * cap(d)`.
- The closed form in the defence sums to 3,278,872, not 3,278,862.
- Not in the figure: the outer `blocks` vector (12,288 bytes, live throughout) and the IV preimage (67.1 MB, allocated once and freed before the blocks, so a transient peak only). Harmless, but F1 must cover both.

### M3. `verify_execution` at 8 MB is measured, not argued site by site

- No per-site derivation exists in the defence or in `verify/`. The evidence is a harness: the verifier with value checks turned into passes, an all-zero stream, random announced shapes. 16,000 runs in `rand*.out`, of which 7,037 run to `StreamNotConsumed`; the largest sum of rounded allocation sizes is 2,476,320 bytes. The rest stop at `CommittedSize` after 200,032 bytes.
- I read the allocation sites and found nothing sized by the stream or the openings ahead of a check:
  - `Transcript::merkle` collects `queries.len()` slices only after the path count and shapes are checked against the protocol's;
  - every `eq_kernel` in `keccak.rs` is over at most 5 (segments), 6, or 10 (slots) variables;
  - `Bytecode::evaluate` allocates `2^14` and `2^9` entries plus 7 `Scaled` tables of 22,528 bytes; `k ≤ 23` holds only because of the `2^24` input bound, which is fine but must be a hypothesis of that contract;
  - `Scaler` allocates by use count (shape), not by value.
- So I expect the true worst case to be a few MB and 8 MB to hold. But it replaces a proved 974 MB. What is missing is scope: `wB` is referenced from about 20 proof modules, and tightening it means re-deriving each site's constant. The arithmetic does not depend on 8 MB: anything up to about 236 MB fits at `2S`, about 127 MB at `3S`. Recommend choosing a deliberately loose target (say 64 MB) that the existing `WalkB` proofs reach with the fewest changed sites.
- Limits of the harness to record: table heights are powers of two or within 3 below; the stream is zero; the bytecode is zero with validity skipped.

### M4. The F1 contract shape is too coarse in three places

- **A `(P_f, D_f)` summary of `counting_sort` loses the loop lemma.** Composed by vtop, eight passes give `8 * (2056 + S)`. The loop lemma is about the exact first-fit placements across eight calls and the caller's drops in between. So the functions inside it need the exact ghost transition (the model's `allocate` and `deallocate` applied in order), and the `(P, D)` summary starts at `group_by_word`. The defence's list ("`counting_sort`'s pass", then "the loop lemma") suggests this is intended; the contract shape should say so.
- **"Entry blocks unchanged" is false for any `&mut Vec` that grows** (`at.push`, `members.push`, `claims.push`): realloc frees a caller's block. State the post-state as an exact live set: `live' = (live minus freed) plus new`, every new block ending at most `τ + D_f`. Exactness also gives "no leaks", without which `hi ≤ τ + D_f` on return does not follow.
- **Decoding can exhaust the heap on a non-decodable input.** `main` builds the stream with `(0..n).map(..).collect()`, which allocates `16n` bytes for the announced `n` before reading. With `n` near `2^26` and a short input the allocation fails and the guest halts with `ABORT` from the allocator, not from `Input::word`. The no-exhaustion claim is therefore only for decodable inputs (as the brief says), and the allocation contract must allow the abort outcome, with `alloc_ok` used only under decodability.

Otherwise the shape is sound and compositional: the vtop rules hold from any canonical state, so nothing depends on holes below the entry top, which is what the non-monotonicity counterexample requires. Sum accounting for decoding (24 bytes a word, which I rechecked case by case: an empty phase is the worst) and for verify composes with it directly.

## Nits

- **N1.** The defence says a Rust copy of the model reproduces the crate on 8.4M events. `sim/src/llff.rs` is the abstract `suits` model, not a transcription. The chain is still good: the Lean definitions are tied to that abstract form by proof (`firstFit_spec`, `deallocate_free` with `Canon`), and the abstract form to the crate by the traces. The traces carry no alignment (the harness records `maxalign = 8`).
- **N2.** No lemma is stated at `LHeap`, `galloc`, `gdealloc` or `grealloc`, and nothing about `used`. `HolesAt` is unused and does not cover `first.size`, `bottom`, `top` or `used` in memory.
- **N3.** `firstFit_spec` carries an unused hypothesis `hmin` (the proof says so).
- **N4.** `canon_init` is not instantiated at the guest's heap. It does hold there (`by decide` for both side conditions, checked in my scratch copy).
- **N5.** `#guard_msgs` pins are missing on `Canon.alloc_spec`, `Canon.copy_pass`, `copyLoop_inv`, `Canon.addr_le_hi`, `Canon.hi_le_top`, `Canon.hole_eq`. I printed the first four: standard axioms only.
- **N6.** 11 lines exceed 120 characters (9 in `Canon.lean`, 2 in `Bound.lean`).
- **N7.** All figures come from a native x86-64 `std` build of a `std` copy of the verifier, not from the RV64 image. The sizes agree by type layout, but the allocation sequence depends on the toolchain (for example the preimage is one allocation only because `flat_map` over arrays has an exact size hint).

## Confirmed

- **Fidelity to 0.10.6**, read against `~/.cargo/registry/.../linked_list_allocator-0.10.6/src/{hole,lib}.rs`:
  - `split_current`: the size test, the front padding at `align_up(addr + 16, align)`, the end test, the back padding refused unless `align_up(end, 8) + 16 ≤ hole_end`, the back hole's size taken as the raw difference. All match `splitHole`.
  - `allocate_first_fit` and `align_layout`: size at least 16, rounded up to 8, alignment kept as requested.
  - `deallocate`: the empty list, `try_insert_back` with `n = 1`, the `try_insert_after` walk with both `assert!`s and `n = 2`, `try_merge_next_n` (a merge does not advance; `check_merge_top` only where no next remains). `debug_assert`s are absent in release.
  - `check_merge_top`, `check_merge_bottom`, `Heap::init` for an 8-aligned bottom, `Heap::used`.
  - The wrapper: the prototype's `heap.rs` and the real `guest/src/main.rs` in `leanVM-t11` are the same (`Heap::empty`, `init` in `main`, `Err` to `halt(ABORT)`, no `realloc` override), with `Cargo.lock` at 0.10.6.
  - No heap type has alignment above 8 (`E` is two `u64`; `u128` appears only in locals).
- **Differential test.** The definitions of `Llff.lean` at `c6dcbd696`, copied verbatim and run with `lean --run`, against the real crate: 800 random scripts of 400 operations, heaps of 64 to 40,002 bytes, alignments up to 8 and up to 64, 38,279 failed allocations. Addresses, failures and `used` agree on all 320,800 lines.
- **Lean.** Scratch copies of the three files compile with rc 0, including every `#guard_msgs`. `Canon` is the right invariant: it determines the hole list from the live set, `init` establishes it, and allocation and a legal free keep it. `hi`, `alloc_hi`, `dealloc_hi`, `hi_le`, `alloc_le_suits`, `freed_suits`, `alloc_ok` and `copyLoop_hi` say what the defence says. `copyLoop` evaluated on a small heap gives exactly `τ + S`, so the bound is tight and the hypotheses satisfiable.
- **Decoding** is at most 24 bytes an input word, and the total is largest at a `2^23`-word bytecode because E costs about 124 bytes a word.
- **Other heap users.** `main` allocates only in decoding. Drop glue only frees (`dealloc_hi`, and `deallocate_canon` rules out llff's panics given ownership). `realloc` is the default alloc, copy, free in guest, harness and model alike.

## Reproduce

```sh
R=/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/h0
# differential test (run from formal/rv64mc of the main checkout, for Mathlib)
$R/diff/target/release/lldiff 400 400 6 > $R/diff/t64.txt
lake env lean --run $R/diff/Replay.lean $R/diff/t8.txt $R/diff/t64.txt
# sort loop: starts size, passes, iterations, S...
python3 $R/loopsearch.py 2056 40 30000 2064 4112 32768
python3 $R/exh.py 24 4 12 32          # starts size, max holes, passes, S...
```
