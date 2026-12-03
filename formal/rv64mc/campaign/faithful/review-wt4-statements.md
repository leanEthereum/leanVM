# Review of wave T3's statements (wt4), round 1

- **Worktree / branch:** `leanVM-t7`, `formal/rv64mc-faithful-wt4`, commits `2c4ca03d4b` (VecRuntime contracts) and `7bdf1dd6e7` (TranscriptStep).
- **Scope:** (A) `Shared/Contracts/VecRuntime.lean`: `BoxNewUninitC`, `CloneEC`, `FromElemEC`, `RingWeightAtH` with `RingWeightDropC`, `Frobenius8C`. (B) `Shared/Lemmas/TranscriptStep.lean`, lighter.
- **Method:** read-only. Each contract read against `out/genF.elf`'s disassembly (`llvm-objdump` of the image toolchain), `crates/verifier`, the toolchain's `library/alloc` source (nightly-2026-10-03) and every rule of `WFcommon.md`. `wt3.py` re-run at the committed seeds and one new seed. Three extra random-state checks run from a scratch copy (`scratchpad/review/py/extra.py`): the `n = 0` leak of `clone`, the stops of `clone` and `from_elem`, a header inside its own buffer for the drop. No Lean build was run (track T builds in t7).

## Verdict

No critical or major finding. All five contracts are true as far as the disassembly and the runs show, and usable by their callers. Six minor findings, none of which changes a statement's meaning; M1 and M2 are fuzz coverage the rules ask for (I ran both, they pass), M3 to M6 are text and ledger.

| contract | verdict |
| --- | --- |
| `BoxNewUninitC` | fits |
| `CloneEC` | fits (M1, M2, M3: coverage and docstring, no statement change) |
| `FromElemEC` | fits (M2) |
| `RingWeightAtH`, `RingWeightDropC` | fits (M4: docstring) |
| `Frobenius8C` | fits |
| `TranscriptStep` lemmas | fit (M6) |

## The flagged point: `CloneEC` allocates for `n = 0`

**Confirmed against the code.** `clone` (`0x8002b6d0`, 43 instructions) computes `s3 = a2 << 4` and calls `allocate_first_fit(sp + 8, self, 8, s3)` with no branch before it; then `used += size`, `sd n, 0(sret)`, `sd ptr, 8(sret)`, `memcpy(ptr, src, 16 n)` unconditionally, `sd n, 16(sret)`. For `n = 0` the allocator rounds the size up to `alignSize 0 = 16`, so a 16-byte block is taken and the header says capacity `0`.

**Why the test is missing (the docstring should say it).** The toolchain's `RawVecInner::try_allocate_in` has the test (`library/alloc/src/raw_vec/mod.rs:480`, "Don't allocate here because `Drop` will not deallocate when `capacity` is 0"), and `to_vec` guards its copy with `if len > 0` (`slice.rs:449`). The image has one call site of this symbol, `walk` at `0x800083d0` (`public_point.clone()`, `lib.rs:355`), and it sits after `public_point[0] = …`'s bounds check (`0x80008340: beq s10, zero, <panic>`). LLVM propagated `len ≠ 0` from the only call site into the local function and deleted both tests; the missing `capacity_overflow` check comes from `Vec::len`'s `assume(len <= MAX_SLICE_LEN)` (`vec/mod.rs:3129`). So `n = 0` is not behaviour of the Rust: it is what this machine code does on an input the program never passes. The contract describes the machine code there, which is the right choice for a contract about the image, and it is strictly stronger than one with `xs ≠ []` in `Pre`.

**Checked by a run.** 2000 random states with `n = 0` (junk source pointer, `sret` on the stack or in a block in use): in all, `used` grew by 16, the 16 bytes at the returned pointer were free before and not after, the free bytes fell by exactly 16, header `(0, ptr, 0)`, pointer 8-aligned. The post's `live'.Perm (b :: live) ∧ b ∉ live ∧ b.size = alignSize 0 ∧ ptr word = b.addr ∧ EVecAtH … []` holds there.

**What the caller needs.**

- Provenance: for `xs ≠ []` the post gives `EVecAtH m' sret … [b]` with `b ∉ live` and `b ∈ live'` (from the `Perm`), so `walk` can free it or hand it on. `InHeapB b` is not stated, as in `FreshEVec`; it follows from the post's `AllocAt` by `InHeapB.of_canon` (`Shared/Lemmas/Transcript.lean:330`), so nothing is missing.
- Live set: `live' ~ b :: live` exactly, in both cases. For `n = 0` the block is in `live'` and owned by no representation, so a scoped caller could never return `live' = live`; `walk` never reaches it (the bounds check stops the run first), and must use that `n ≠ 0` fact to rewrite the `if`. That fact is what `walk`'s cut before the call has to carry.
- Drift: `D = P = alignSize (16 n)` in both cases, equal to the block taken. Correct.
- Source: `walk` passes `from_elem`'s buffer (a block in use, so `OffFree` by `OffFree.of_block`, 8-aligned and in the window by `InHeapB.of_canon`), `sret = sp + 0x390` on its stack, so `Apart` and `SretOk` hold. `capture.py` saw `Pre` hold at all 40 calls.
- `ring_switch` and `verify_stacked_opening` do not call this symbol: their `to_vec`s are inlined (the image has exactly one call of it).

Keeping `n = 0` costs the proof one extra straight-line path and costs callers nothing. An alternative, `xs ≠ []` in `Pre`, would be simpler and equally usable; I do not ask for it.

## Findings

### M1 (minor, coverage). `wt3.py clone` does not check that the `n = 0` block is in use

`wt3.py:226-229` (`t_clone`): for `n = 0` it checks the header, that `[ptr, ptr + 16)` is in the heap and off the blocks in use, and the frame. It never compares the hole list or `used` before and after, so a `clone` that returned a heap address without allocating would pass. `capture.py` checks `bufs` against the shadow heap, but all 40 captured calls have `n ≥ 1` (one site, `walk`). The conjunct the author flags is therefore the one conjunct no committed run reaches (`WFcommon` section 3, "a Python check must cover every Lean conjunct"). **Not a false claim:** my run above confirms it. **Fix:** in `t_clone`, for every `n`, require `holes()` after to be `holes()` before minus `[ptr, ptr + alignSize (16 n))` (as `t_box`'s docstring promises) and `used` to grow by `alignSize (16 n)`.

### M2 (minor, coverage). The stops of `CloneEC` and `FromElemEC` are never reached, and no mutation touches a stop

`wt3.py` builds a full heap only in `t_box` (`wt3.py:155-157`); `t_clone` and `t_fromelem` always have room, and the fixtures never exhaust the heap. So `stop_exact` in `t3.py` (`CloneEC.stop`, `FromElemEC.stop`) has no visit. The four `MUT=1` mutations and the four capture mutations all alter a post reference; `badargs` is the `Pre` control; nothing mutates a stop (`WFcommon`: "at least one mutation touches a `Pre`, a stop and an error cut"). **Checked by a run:** 3000 cases a function on heaps of 16 to 160 bytes, `n` 0 to 7: `clone` stopped 1022 times, `from_elem` 989, always with `a0 = 2` and without `Room` at `P`; 293 and 274 returns without `Room` (allowed: `HeapStop` is one-way, and `Room` keeps `minSize` spare). A mutated `P` (32 bytes low) gives 554 failures; note that 16 bytes low gives none, because of that spare, so a stop mutation must move `P` by more than `minSize`. **Fix:** add a small-heap branch to `t_clone` and `t_fromelem`, and a stop mutation, with their logs.

### M3 (minor, text). `CloneEC`'s docstrings do not say why the code has no zero-size test

`VecRuntime.lean:10-13` and `:50-53`, `wt4-defence.md` ("the legacy image's had one"). A reader comparing with the std source finds the test and may take the contract for wrong. **Fix:** one clause: the test and the `len > 0` guard of the copy were removed because the only call site (`walk`) has `len ≠ 0`; `n = 0` is the machine code's behaviour, not the Rust's.

### M4 (minor, text). `RingWeightDropC` is documented as "never stopping" but its stop is `HeapStop τ 0`

`VecRuntime.lean:84-93`. As a `ContractTH` its stop is `a0 = 2 ∧ ¬ Room τ 0`, not `False`. The code has no halt, and `ClaimDropC` (`Drop/DropGlueClaimDefs.lean:61`) has the same shape, derived from a `ClaimDropT` over plain `HoldsTH` with no stop. This is harmless for callers (`HeapStop.mono`), but the image theorem should be the no-stop `HoldsTH` form with the `ContractTH` derived from it, as `ClaimDropT.toC` does, or the docstring should say "stop: `HeapStop` at peak 0, which the code never takes".

### M5 (minor, ledger). `status.md` rows not updated

`campaign/faithful/status.md:32-37`: the five rows still read `todo` with an empty `contract` column, while the commit title says "frozen, for review" (`WFcommon` section 10). Set `contract` and `state` (`fuzzed` once M1 and M2 are in).

### M6 (minor, `TranscriptStep`). `layout_offsets` does not pin every literal the statements use

`TranscriptStep.lean:188-203`. `elem` reads the stream pointer at `M[a + 328] + 8` (`Proof.stream + Vec.ptr`), and `of_duplex`, `setCursor` rely on `Sponge.byteSize = 328` and `Transcript.byteSize = 360`; none of the three is in `layout_offsets`. Each lemma is proved from the `GenF.Layouts` names, so a layout change breaks the build regardless; this only concerns the docstring's claim that the literals are pinned there. Also `:482-484` has a hard-wrapped docstring line. **Fix:** add the three equations.

## Per contract

### `BoxNewUninitC` (fits)

Code (`0x8002a7e8`, 24 instructions): `allocate_first_fit(sp + 8, self, 8, 0x50)`, on `Err` `halt` (which sets `a0 = 2` itself), else `used += size`, the block in `a0`. The std's `box_new_uninit(layout)` (`boxed.rs:250`) with the layout constant-propagated from its one caller (`walk`, `0x8000867c`, which then stores ten words into it).

- Post: one new block, `b.addr = a0`, `b.size = alignSize 80`, `InHeapB`, `live' ~ b :: live`, `b ∉ live`. Correct; provenance clause present.
- `Out = False`, `P = D = alignSize 80`, stop `HeapStop`. Correct; `wt3 box` reaches the stop (143 of 3000) and checks it is exact.
- Nothing to align or keep in `Pre` (no argument). Python covers each conjunct (`t3.py` alignment and `bufs`; `wt3 box` bounds, apartness, frame, stop).

### `CloneEC` (fits)

See the section above. Rule by rule: `ESliceH` gives the source's alignment and window only in the nonempty case (empty pointer unconstrained, tested with junk pointers); `OffFree` on the source (read by `memcpy` after the allocation) and on `sret`, both excluding the allocator's static; `DstOk` and alignment on `sret`; `sret` apart from the source inside `xs = [] ∨ …` (needed: the header's first two stores precede the copy; `badargs` breaks 202 of 202 without it); the size bound keeps `n << 4` from wrapping and gives `a2.toNat = xs.length`; capacity word pinned (`= xs.length`); `Out` is `sret`'s 24 bytes; the post is chainable (the source is outside the write set, so the caller keeps its representation by the frame).

### `FromElemEC` (fits)

Code (`0x800044e4`, 67 instructions): the overflow test is `n >> 60 ≠ 0 ∨ 16 n > 2^63 - 8`, which is exactly the negation of `Pre`'s `16 n ≤ 2^63 - 1`; for `16 n = 0` the header `(0, 8, 0)` and no allocation; else one allocation of `16 n`, `memset` of `16 n - 16` bytes when `n ≥ 2`, two `sd zero` for the last element, header `(n, ptr, n)`. This is the std's generic `from_elem` (`with_capacity` then `extend_with`, `spec_from_elem.rs:13`), with `E::ZERO` constant-propagated, so the function takes no element. The one caller is `walk` (`0x80008334`).

- Post: `FreshEVec` of `n` zeros (`bufs = []` forced for `n = 0` by `BufH`), capacity word `= a1`. Correct, capacity pinned, empty pointer unconstrained (the code writes `8`, the post does not say so).
- `P = D = allocP (16 n)`: `0` for `n = 0`. Correct.
- `SretOk` only; no input to keep. `badargs` shows `OffFree` on `sret` is needed (198 of 198).
- Owed by `walk`: `16 · variables ≤ 2^63 - 1` at the call, from the layout's bounds.

### `RingWeightAtH`, `RingWeightDropC` (fits)

Code (`0x80001d30`, 34 instructions): load the capacity at `0(a0)`; if nonzero, `deallocate(self, 8(a0), 8, cap << 4)` and `used -= size`; the same at `0x18(a0)`, `0x20(a0)`. Offsets match `GenF.Layouts.RingWeight` (`point = 0`, `coefficients = 24`) and `Vec` (`cap`, `ptr`, `len`).

- **`HdrAtN` is a window** for the four loads: 8-aligned, and either `sp ≤ a ∧ a + 48 ≤ 0xc0000000` (the stack window, since `stackLimit ≥ 0xa0000000` by `WindowsH`) or inside a block in use (in the heap window by the ghost's canonical form). It is not `KeptH`'s shape. It also keeps the header across the first free (the second pair of loads follows it): a stack word at or above `sp`, or a block that is not freed.
- `(bp ++ bc).Nodup` and `∀ b, b ∈ own`: present. `EVecAtH`'s `BufH` gives the block at the pointer with `alignSize (16 cap)` bytes exactly when the capacity is nonzero, which is the code's test, so a capacity-0 `Vec`'s pointer is never read. `ptr + 16 cap < 2^64` in `VecAtH` keeps `cap << 4` from wrapping.
- Post `DropPost live (bp ++ bc)`, `P = D = 0`, `Out = False`. Correct.
- `b ∉ B` in `HdrAtN` is stronger than the code needs (300 runs with the header inside its own point buffer still freed both blocks cleanly, because the hole header overwrites only words already read), but it is the shape the existing drops use and the proof wants; `walk` passes `sp + 0x3c0`.
- Fuzz: never reached on the fixtures (the call is on `walk`'s error path); `wt3 rwdrop` covers 0, 1 and 2 buffers, header on the stack or in a block in use; mutation caught 274 of 300.

### `Frobenius8C` (fits)

Code (`0x80014df4`, 123 instructions, a leaf): `beq a2, zero, ret`; `a2 <<= 3`; a bottom-tested loop of `8 p` squarings guarded by that first test, so `p = 0` reads nothing; one load of the mask from static data; no store, no frame, only `a` and `t` registers.

- `Pre`'s `8 p < 2^64` keeps the shift from wrapping against the Model's `8 * p` in `ℕ`. `ring_switch` passes `1` and `p ≤ 7` (`0x80017474`, `0x800174b0`); capture saw `p` from 0 to 7 at 224 calls.
- Post two-sided (a plain value, total Model), default stop `False`, `W` in `StackW env sp (fun _ => False)`'s exact form (`call_keep`).
- The mask's static word is an environment fact of the image theorem, as the defence says.

## (B) `TranscriptStep.lean`

- **True:** every lemma is proved (no `sorry`, no heartbeat raise, axiom pins on each); the `.olean` in t7 is newer than the source. I did not rebuild.
- **Stated over `TranscriptAtH env M a t bs`** throughout, with `hbs` (the proof's blocks apart from the transcript) in `Nat` form; the defence states the conversion callers need.
- **Usable, and the steps match the code's order:** cursor store of the loaded value plus one (`nextScalar_cursor`), ground test (`ground_cases` with `run_grounded` gives the Model's failure for the panic, so the stop is exact), `duplex` when the count is 4 (`nextScalar_duplex`, whose frame hypothesis is `DuplexC`'s write set verbatim, the sponge being the transcript's field at offset 0), else `nextScalar_noDuplex`, then `nextScalar_push` (which also returns the Model's `run`). The record shapes chain (`{t with streamOffset := o}` then `…, sponge := base t.sponge`). Both polarities of the exhaustion branch have a lemma (`elem` for `<`, `stream_none` and `nextScalar_exhausted` for `≥`); `elem` gives the stream pointer's alignment and heap bounds for the load's window. `sample` has its three steps (`sample_take`, `take_none`, `sample_squeeze`).
- `of_inside` asks the `checked` word (not only its byte) to be kept; stronger than needed, satisfied by every store these callers make.
- Only M6.

## Re-runs

- `wt3.py` at seed 931, 3000 cases a mode: identical to the committed logs (`frob` 3000 ok; `box` 2857 ok, 143 stops; `clone` 1939 + 1061; `fromelem` 1989 + 1011; `rwdrop` 250/1271/1479). `badargs` 932: 202 and 198 broken. `MUT=1` at 933: 252, 188, 197, 274 failures of 300. New seed 20261203: 0 failures in `box`, `clone`, `fromelem`, `rwdrop`.
- `capture.py` (549 s in the log) not re-run; its log's summary line matches the defence.
- Mutations: a `Pre` is touched only by `badargs` (a control, not a mutation of the predicate), posts by all eight mutations, a stop by none (M2), an error path by none (the drop's site is `walk`'s error path, reached only by `wt3 rwdrop`).

## Owed

- A Lean build of `VecRuntime.lean` was not re-run by me (the commit reports rc 0; the `.olean` exists).
- M1 and M2's checks exist only in my scratch script, not in the tree.
