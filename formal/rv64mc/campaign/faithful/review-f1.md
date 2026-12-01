# Adversarial review of batch F1 (the heap framework's design)

Reviewed: `leanVM-t7`, branch `formal/rv64mc-heap-h0`, commits `75ef9c215` to `a3471c805` over `a462f3cd3`: `Rv64mc/Heap/{Llff,Canon,Bound,SortLoop,Frame,Budget}.lean`, `campaign/faithful/heap-framework.md`, `campaign/briefs/taskP0.md`, `campaign/faithful/h0-defence.md` (F1 section), `review-h0.md`. Read against `crates/verifier/src/bytecode.rs`, the faithful guest's `main.rs` (`leanVM-t11/formal/rv64mc/guest/src/main.rs`), `Rv64mc/Core/{Env,Holds,HoldsT,HoldsB}.lean` and `Rv64mc/EndStatement.lean`. Nothing in the worktree was edited or built; `git status` there is clean. Scratch work is in `scratchpad/review/f1/` (copies of the six modules compiled out of tree, `budget.py`). Nothing is left running.

## Verdict

**The budget is sound and I could not break it. The contract shape is not ready to be built on: three major findings, all in `Frame.lean` and section 5, plus one on the pilot's scope. No critical finding. Not clean.**

- The headline number holds. I rederived `blockBound` from the Rust source (not from the traces), the three block classes from `is_valid_encoding_of_a_leanisa_program`, and the total independently in Python: 1,427,069,568 at `k = 19`, margin 49,325,440, maximum over `k < 20` at `k = 19`. Every heap user of `main` is counted.
- The contract definitions are sound (nothing false can be derived from them) but too weak in one place (M1), unprovable as templated in another (M2), and their composability is shown only for the easy half (M3).
- All three majors are cheap to fix now and expensive to fix after phase P starts.

## Major

### R1-1 (major). `FrameH` drops the frame for everything that is not a heap block

- `Frame.lean`, `FrameH`: `∀ a, Prot live own a.toNat → ¬ stack → ¬ out a → m'.getMem a = m.getMem a`. Only words inside a live, unowned heap block are kept. Its docstring says so: "It may write ... (anything not protected)".
- Today's `Env.Frame` (`Core/Env.lean:72`) keeps every word outside `MayWrite`, and proofs use that for non-heap memory: `Frame.keeps_above` (`Core/Repr.lean:91`, the caller's stack objects at or above the callee's stack top), the static data, and the input.
- Lost with `FrameH` as written:
  - the caller's stack frame above `top` (every local that lives across a call);
  - the input region at `0x10000000`. The faithful `main` passes `input.words(n)` to `Bytecode::new` as a slice of input memory and keeps reading the input through every decoding call, so each call there needs the input kept;
  - statics outside `env.Static`'s range.
- `HoldsT` cannot stay "unchanged in form" either. `Holds.post` (`Core/Holds.lean:57`) embeds `env.Frame`, `Holds.pre` embeds `NEXT ≤ heapEnd`, `Windows` has three `NEXT` fields. Under llff a free writes a hole header anywhere in the heap and every allocation writes the statics, so the embedded `env.Frame` is false for any allocating callee unless `Out` swallows the whole heap. Section 5.4 says the built-in frame "becomes `FrameH` with the ghost `live`/`own`" while 5.2 conjoins `FrameH` into `Post`; neither says what keeps non-heap memory, and `HoldsT` has no ghost parameters for the first reading.
- Fix: define the frame as "kept unless in the callee's stack, `out`, the allocator's statics, or the heap region `[ae.bottom, ae.top)` minus `Prot`", so that outside the heap it is today's `Env.Frame`. `FrameH.trans` goes through unchanged. State the new `Holds.pre/post` (the `Env` variant) in `Frame.lean` or the framework note, not only as P0 deliverable 1. `AllocEnv` also needs the facts that the static `ALLOCATOR` lies outside the heap, the stack and `Static`'s range.

### R1-2 (major). The `(P, D)` template of 5.2 is not provable for anything containing the sort loop

Three linked gaps, all at `sortLoop_hi` (`SortLoop.lean:246`):

- **The post's bound needs room that the pre does not give.** 5.2 has `Pre ∧ HeapPre` (no room), `Stop = HeapStop`, and an unconditional `HeapPost ... D_f`. `HoldsT` must give `Post` on every returning run. `sortLoop_hi` has `hroom : τ + 3S + 4200 ≤ l.top`. On a run where room fails and no allocation happens to fail, the function returns and `new`'s `τ + blockBound` bound has no proof (only `sortLoop_vtop`'s `τ + 8 (2056 + S)`). This hits `Bytecode::new`, the pilot's main target.
- **No progress lemma.** `sortLoop_hi` and `Canon.sort_pass` assume all four operations succeeded (`ha₁ ha₂ hd₃ hd₄`). "No abort under room" needs `∃ r, sortLoop ... = some r`. By `alloc_ok` and vtop the copy's allocation needs `l₁.hi + S + 16 ≤ top` with only `l₁.hi ≤ l.hi + 2056` known, i.e. room `τ + 4S + 4144`, not `3S + 4200`. Section 4.4 and 5.2 ("`Canon.alloc_ok` is the step that turns room into success") do not hold inside the loop as the lemmas stand.
- **`P ≠ D`.** Room is `3S + 4200`, the bound `3S + 2072`. With `P = blockBound` the room hypothesis is met only because the terms after the loop happen to sum to at least 2,296 for `m ≥ 129` (checked in `budget.py`). 5.3 gives `block_members` one number for both.

Fix, any of:
- put room in the precondition (`τ + P_f + minSize ≤ ae.top`, today's `Fits` pattern) and keep `HeapStop` only for the contract without it; or guard `HeapPost`'s bound by room;
- prove the progress lemma (split `sort_pass` so `l₁.hi ≤ τ + 3S + 2072` follows from `ha₁` alone), or set `P_block = blockBound + 16m + 2144` and use plain `alloc_ok`. The budget absorbs either: the extra is needed once, at the last block, against 49 MB.

### R1-3 (major). Composability is shown for the top and the frame, not for the live set

- The defence: "Two lemmas show the pieces compose: `HeapPost.hi_le` and `FrameH.trans`." Neither composes two `HeapPost`s. A caller that makes two calls (or an allocation and a call) must produce its own `live'.Perm (new ++ live.filter (· ∉ freed))` from the callees'. That is the bookkeeping exactness was introduced for, and it is the hard part: transients (in `new₁`, freed by step 2) must cancel, and `freed ⊆ own` must be re-established against the caller's `own`.
- One trap to design for: `freed`/`new` are not canonical. A block freed and reallocated at the same address and size may be reported in both lists or in neither, so a `spec freed new` such as "the returned buffer is the one block of `new`" can be true of one witness and false of another. State `spec` so that it is stable under that.
- Fix: state and prove `HeapPost.trans` (sequential composition, with the cancellation) in `Frame.lean` before the pilot, plus the two one-step instances (`allocate`, `deallocate` as `HeapPost`). If it does not go through cleanly, the shape changes, and that should be found on the model, not on 951 instructions.

### R1-4 (major). The pilot does not test `AllocAt`, and its large function is the easiest one

- `taskP0.md` deliverable 2 takes every allocator contract as a hypothesis. So no machine proof in P0 touches `AllocAt`/`HolesAt`/`AllocEnv`: the offsets, whether `used` and the headers are as stated, whether the code reads anything `AllocAt` does not pin (`first.size`, `pending_extend`; in 0.10.6's release code I believe neither is read outside `extend`, but that is my reading, not a proof). If the shape is wrong, everything P0 proves sits on false hypotheses. Add `allocate_first_fit` (79 instructions, a leaf) to P0, or run F2's first function before P0's deliverable 4.
- `ring_switch` was chosen for "the fewest back-edges of the four" (8, against 29 to 38). The projection "per instruction and per back-edge" to 45,007 instructions and 587 back-edges then rests on `Bytecode::new` alone for loops. Say so in the report, or time-box one loop-heavy region of `verify_stacked_opening` as a second data point.
- Not covered and risky: `main`'s decoding under `HeapStop` (the `16n` allocation before any read) and its link to `BoolVerdict`'s `v = 2 ∧ decodeInput words = none`. It is small; ask for the statement (not the proof) in P0 so the `Stop` shape is fixed: a disjunction of `HeapStop` and the input-exhaustion stop, with `P` a `Nat` function of the announced counts.
- The brief should carry R1-1 to R1-3 as deliverable 0, and deliverable 3 should state the room hypothesis and `m = 0`'s peak (N1).

## Nits

- **N1. `m = 0` peak.** `Budget.lean`'s header and framework 3.1 say a zero block's peak is `8 (L + 2)`. The eight `counting_sort` passes each allocate `starts` (2,056 bytes) even with no pairs, so the peak is `max 2056 (8 (L + 2))`, larger for `L ≤ 254`. No valid bytecode has such a block (a short bytecode is one block containing slot 3), so `newBound` is unaffected, but P0's `blockMembersT` theorem quantifies over any block.
- **N2. Position-vector text.** 3.1 item 4: "16, 32, 48 for `c = 1, 2, 3..4`" should be 16, 32, 32 (capacities 1, 4, 8, ...), and the closed form `2^(k+2) + 16` gives 24 at `c = 2` where the truth is 32. The bound `min (16c) (8c + 24)` is right for all `c` (checked to 70,000).
- **N3. `total_le_heap`'s docstring** says "every valid input fits". The theorem is arithmetic over `k`; nothing in Lean links `slotDMax` to `validEncodingRust` yet (P0 deliverable 3). Say "the bound's maximum fits".
- **N4. `preimage_le`** proves `preimage 19 ≤ heapSize`, which nothing needs. What `Bytecode::new`'s peak needs is `preimage k ≤ outerBound k + newBound k` (true, by `decide`). The single exact allocation relies on `Chain<Copied, FlatMap<_, [u8; 8], _>>` being `TrustedLen` in the pinned nightly; if it were not, the transient would be about 200 MB on the fresh heap, still harmless.
- **N5. The trace check is one-sided.** It asserts peak and drift at most `blockBound` per block. For large blocks the real peak is far below the vtop sum, so a missing term would not show. Compare each block's sum of allocation sizes outside the loop with the formula's non-loop terms instead; they should agree nearly exactly. I did not rerun `paramall.sh`.
- **N6. 4.3, "every allowance function stays a valid vtop allowance".** The bump allocator charges the raw size (`guest-legacy/src/main.rs:67`); llff charges `alignSize` (at least 16). Any allowance that counts an allocation under 16 bytes at its raw size undercounts by up to 8 bytes each. Harmless at 64 MiB against 2.5 MB measured, but the tightened formulas (for example `bSe = 64 * 4 + 160`) must use `alignSize`.
- **N7. `HeapStop` and other aborts.** `with_capacity` beyond `isize::MAX` panics (capacity overflow) rather than failing in the allocator; it still satisfies `HeapStop` if `P` is computed in `Nat`. Deliverable 2's `RawVec` contracts should say so.
- **N8. `AllocAt`.** No lemma that memory determines `h` (needed to expose `h` for the exact contracts of 5.3); `first.size` and `pending_extend` unpinned (see R1-4).
- **N9. Defence form.** The F1 section has no base/head header, no commands with results, and no table of which caller uses which conjunct (`REVIEW.md` section 1). The `blBud 6`, `gk 63` evaluations and "34 traces, closest 16,848" are unverified claims.

## Confirmed

- **Classes** (`bytecode.rs:147-166`, `layout.rs:374-379`, `Model/Bytecode.lean:64`): slots 0 to 2 zero; slot 3 is `1 << op`, `op ≤ OP_KECCAK = 5`, six values; slots 12 to 15 are zero (`zero_from(7)` or `(9)`) or, for `KECCAK`, in `{0, 1}`, so one nonzero value; slots 4 to 11 treated as free is an over-approximation. `n` a power of two, `len = 16n`.
- **`blockBound` against the code.** `Filter` collect: first allocation at capacity `max(4, 0 + 1)`, then doubling by default `realloc` (alloc, copy, free): `32 cap(m) - 64`. Eight passes of `vec![0; 257]` and `to_vec` (`16m`, exact). `members`: `grow_one` from 0 to 4 then doubling, 32-byte elements: `64 cap(d) - 128`. `vec![position]` is 2 bytes (16), then capacities 4, 8, ... `order` is `TrustedLen` (`8d`), `starts` `8 (L + 2)`, `sorted` `8d`, the result `32d` (no in-place collect: 8-byte source, 32-byte target). Drop order as stated. I found no allocation the formula misses.
- **Monotone** in `m` and `d` (brute force at `L = 16, 300, 16384`, and by inspection of each term).
- **Maximum.** `budget.py` reproduces the table for every `k < 20`: `(1427069568, 1158621968)` at `k = 19`; `k = 18` leaves 528 MB. Partial blocks (`k < 10`, one block of `16 * 2^k` words) and blocks spanning slots (`10 ≤ k < 14`) are handled by `blockLen` and `overlap`.
- **Heap users.** The bytecode is a slice of input memory, never copied; `Bytecode::new` runs first, on the fresh heap; `keccak_hash` allocates nothing; the preimage is freed before `blocks`. Decoding: stream 8 bytes a word, an empty phase exactly 24, a path at most 18.7 with the 16-byte minimum on a one-word leaf. Drop glue only frees. `verify_execution`: shapes are checked before they size anything (`Transcript::merkle` checks leaf and sibling lengths before collecting; the `eq_kernel` sites I spot-checked are bounded by constants). I did not re-audit all 167 sites; the 64 MiB plan is sound as a plan, with N6.
- **Rounding.** Every term is already a multiple of 8 and at least 16, or wrapped in `alignSize`; llff has no per-block header. The margin needs `minSize` once (`alloc_ok`) and R1-2's extra once.
- **`HeapStop` and `BoolVerdict`.** Compatible: with `P` in the announced counts, `decodeInput words = some _` and fewer than `2^24` words give `P ≤ totalBound`, so `total_le_heap` refutes the room condition. An invalid bytecode returns `REJECT` before any allocation.
- **Statement changes.** `firstFit_spec` lost `hmin` (unused); `copyLoop_hi` takes `suits x.size S`; `sortLoop_hi` lost `hx`; `sort_pass` and `sortLoop_inv` take `x.size = S ∨ x.stop ≤ τ`. All weaken hypotheses only; callers updated.
- **Hygiene.** The six modules compile out of tree, rc 0 each, including every `#guard_msgs` (`Budget` 6.2 s). No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`, `maxHeartbeats`. Budget theorems depend on no axioms. No line over 120 characters (the 10 that `awk` reports are byte counts). No em or en dashes in the new files.

## Reproduce

```sh
R=/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/f1
python3 -I $R/budget.py          # the table, the three block figures, monotonicity, f(c), the post-loop remainder
ls $R/*.log $R/out/Rv64mc/Heap/  # the out-of-tree compiles (src/ holds the copies)
```
