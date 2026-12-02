# Review of wave T2's frozen shared contracts (statements only), round 1

Worktree `/home/devops/leanEthereum/leanVM-t7`, branch `formal/rv64mc-faithful-wt2`. Reviewed through `git show`: `83ef89f20`, `b61a333554` (the brief), then `f56df37aac`, `b5234b5c2e` (slice unification) and `79f233999c` (alignment and `OffFree`), which the coordinator added while the review ran. The verdict is on the statements at `79f233999c`. Nothing in the worktree was edited; no build was run there.

## Verdict

Not yet fit to build on at `79f233999c`: three statement changes are still needed, each one line and free at every real call site.

| contract | state at `79f233999c` |
| --- | --- |
| `DuplexC`, `SampleC` | fit |
| `TranscriptAtH`, `ProofAtH`, `PathAtH`, `PhaseAtH`, `proofAddr` | fit as statements (alignment fixed); no lemmas shipped (R1-6) |
| `NextScalarC`, `GrindCheckC` | true now, but a caller cannot make a second call on the transcript (R1-5) |
| `NextScalarsC` | the same (R1-5), and `OffFree` admits the allocator's static (R1-4) |
| `ConcatVecEC` | false at an unaligned `a1` (R1-2); R1-4 |
| `FromElemOptEC` | false at an unaligned `a1` (R1-2) and at `a1` in the allocator's static (R1-4, concrete) |
| `ConcatSliceEC` | false at `ss = []` (R1-3) and at an unaligned `a1` (R1-2); R1-4 |

Tracks W and B can start now on `DuplexC` and `SampleC`. For the rest they should wait for one more commit carrying R1-2 to R1-5; none of those changes the contracts' shape or anything a caller must prove beyond a fact it already has.

Two of my findings were found independently by the author and fixed in `79f233999c` before this report: the unaligned stream buffer (R1-1 a) and the slot in a free hole (R1-1 b). They are recorded as fixed, with my kernel checks.

## What was checked and held

- **Offsets.** `Rv64mc/Gen/Layouts.lean` and `Rv64mc/GenF/Layouts.lean` agree on `Sponge`, `Transcript`, `Proof`, `OptionE`, `ResultE`, `ResultUnit`, `E` (each namespace `diff`s identical), so the legacy `SpongeAt`, `ResultEAt`, `boolByte` are the faithful image's. The disassembly uses them: ground tag `0x0`, state `0x18`, pending `0xe0` in 24-byte slots with the tag at `+16`, `n_pending 0x140`, proof `0x148`, `stream_offset 0x150`, `checked 0x160` (`lbu`).
- **`DuplexC`** is W1's statement verbatim (`formal/rv64mc-faithful-ww1:…/Whir/Pending.lean`). Its one panic (`bgeu n_pending, 5`) is excluded by `SpongeRust.Inv`.
- **`SampleC`.** 19 instructions: read the tag and limbs, store `None`, return the ground challenge or call `duplex` and return `state[0], state[1]` in `a0`, `a1`. `r.sample` exactly; no panic.
- **`NextScalarC`, `GrindCheckC`: two-sided, exact stop.** Each has two panic sites: `panic_fmt` at `absorb`'s assertion (`bnez` on the ground tag, after the stream bound check) and a `panic_bounds_check` on `pending[n_pending]` that `Inv` makes unreachable. The `Err`s return (`ResultE` tag 1, payload 2; `grind_check` `a0 = 2` for `StreamExhausted`, `3` for `GrindingNonce`: returns, not stops). The mask (`sltiu 64`, `sll`, `not`) is `powMask`; `checked = 0` skips the test. `nextScalarFail` and `grindFail` are exactly the Model's failure by `absorb`; each `none` post carries `¬ Fail` and each `some` post implies it.
- **`NextScalarsC`.** `count = 0` writes `(0, 8, 0)` without allocating. Otherwise 64 bytes (capacity 4) are allocated after the first scalar is absorbed, growth is `do_reserve_and_handle(len, 1)` (doubling), and an `Err` writes `(-1, 2)` and frees the buffer. So `collectCaps` is the capacities' sequence and `collectP` bounds the top's rise and the final buffer's end; it is monotone in the prefix, which the exact stop needs. `nextScalarsFail` is the Model's failure by assertion at some step.
- **`ConcatVecEC`.** Lengths at `a1 + 16`, `a1 + 40`; `capacity_overflow` exactly past `isize::MAX`; no allocation for zero bytes; both `do_reserve` branches dead under `Pre`; `a2` unused (specialized to two). `P = D = allocP` of the lengths in memory.
- **`FromElemOptEC`.** The constant at `0xa0000388` is `0x555555555555555 = (2^63 - 1) / 24`, the `Pre`'s bound. `n = 0` writes `(0, 8, 0)`; `n = 1` copies three words; `n ≥ 2` writes tag 0, or tag 1 and the limbs, `n - 1` times, then copies. Capacity `n`.
- **`ConcatSliceEC` at `b5234b5c2e` and after.** The unification is right: one slice predicate, alignment and window only when nonempty, `ss.flatten.map Model.limbs` in the post. Lengths summed without wrap under `Pre`, no allocation for zero bytes, empty slices' pointers loaded but never used, `do_reserve` dead, `P` and `D` right.
- **Empty proof and stream.** `ProofAtH` and `PathAtH` go through `VecAtH`: nothing is said of a capacity-0 pointer. `ProofAtH.parts` is `EVecAtH` and `VecAtH`, so its constructor is the bridge.
- **"The proof's blocks apart from the transcript" at real callers.** Provable: the transcript is a local of `verify_execution`/`replay_unchecked` (`lib.rs:263`, `286`), every call site passes it `sp`-relative or in a saved register, the blocks are `InHeapB`, and `EnvH.layout` puts the heap below the stack. Every `sret` at the call sites is `sp`-relative (one `concat` forwards its own).

## Findings

### R1-1 (critical, fixed in `79f233999c`). Unaligned stream buffer; slot, transcript or input in a free hole

- **(a)** `InHeapB` had no alignment, so `NextScalarC` and `GrindCheckC` (plain `HoldsTH`, no live set to get `Canon.block` from) admitted a stream buffer whose `ld`s at `800106ac`, `80010558` have no step. Kernel-checked: `ReviewWT2.evec_misaligned` (an `EVecAtH` whose block was `InHeapB` and whose pointer is `bottom + 1`). Fixed: `InHeapB` adds `b.addr % 8 = 0`.
- **(b)** `SretOk` and `NextScalarsC` asked the slot `DstOk` and apart from every block in use, which in the heap means inside a hole; the inputs were `ReadOk` only. Kernel-checked: `ReviewWT2.no_allocAt_of_slot_at_bottom` (with `live = []`, a word below `minSize` at `bottom + sizeOff` leaves no `AllocAt`, so `from_elem` at `n = 0` with `sret = bottom` has no `HeapPost`). Fixed by `OffFree`, but see R1-4.

### R1-2 (critical, open). The input pointer `a1` of the three runtime contracts is loaded from without alignment

The first instance of the "unaligned typed read" pattern that `79f233999c` did not reach. `ConcatVecEC` loads `0x10(a1)`, `0x28(a1)` (`8002a874`), `ConcatSliceEC` `0x8(a1 + 16 k)` (`8002aa44`), `FromElemOptEC` `0x0(a1)` (`8000442c`). Their `Pre`s give `ReadOk` (doublewords in a window, off the stack: no alignment) and `getMem` equations, but no `(regs .x11).toNat % 8 = 0`. With zero memory and an odd `a1` on the caller's stack, `ConcatVecEC`'s `Pre` holds (`xs = ys = []`, `OffFree` by "outside the heap") and the first `ld` has no step. Fix: add `(regs .x11).toNat % 8 = 0` to each `Pre`; every call site passes `sp + const`.

Sweep of the other typed reads at `79f233999c`: sponge (`SpongeAt.aligned`), transcript (`TranscriptAtH.aligned`), `Proof` (`ProofAtH.aligned`), stream and opening buffers (`InHeapB`), slots (`% 8` stated), `ConcatVecEC`'s buffers (copied by `memcpy`, and in `live`), slices (`ESliceH`): all covered. `KeccakH`'s `data` is `ReadOk` with no alignment; it predates this wave and was not re-derived here, so its proof (T2) should confirm the code reads it bytewise.

### R1-3 (critical, open). `ConcatSliceEC` is false for no slices

Both loops are do-while: `8002aa44: ld a2, 0(a0); addi a0, 16; add s4; bne a0, a1` with `a1 = a0 + 16 count`. At `count = 0` the first iteration loads `0x8(a1)` and the exit test does not hold. The `Pre` at `ss = []` asks `ReadOk … 0` and `OffFree … 0` (both true of any `a1`), so `a1 = 0` gives a load outside every window. Every call on the fixtures has count 2 or 3. Fix: add `ss ≠ []`.

### R1-4 (critical for `FromElemOptEC`, major for the others, open). `OffFree` admits the allocator's static

`OffFree`'s "outside the heap" (`a + n ≤ bottom ∨ top ≤ a`) includes `[alloc.heap, alloc.heap + statSize)`, which every allocating callee writes (`HeapW.static`) and which the image places above the heap (`0xa0002008`), in a window and below `stackLimit`, so `ReadOk` holds there too. Kernel-checked: `ReviewWT2.offFree_alloc_static`. This is the second pattern's remaining instance.

Concrete for `FromElemOptEC`: fresh heap, `a1 = alloc.heap + usedOff` (aligned; the word is `used = 0`, so `OptEAtH m a1 none`), `n = 2`, `sret` on the stack. Every `Pre` conjunct holds. The code adds 48 to `used` (`80004410`), then reads the tag at `0(a1)` (`8000442c`), finds 48, writes tag 1 to element 0 and copies tag 48 to element 1: not `replicate 2 none`. The execution half is read from the disassembly, not run. For `ConcatVecEC`, `ConcatSliceEC` and `NextScalarsC` I have no concrete state, but their proofs cannot show the input kept across the allocator call.

Fix (as `NewPre` in `BytecodeNew/Cut.lean` already does): the outside-the-heap case of `OffFree` also asks `a + n ≤ alloc.heap ∨ alloc.heap + statSize ≤ a`. Free at every call site (`AllocEnv.Ok` puts the static below `stackLimit`). The uncommitted `MerkleC` and `SumcheckC` take `OffFree` through `TranscSlotPre` and `InputOk` and inherit the fix.

### R1-5 (major, open). The transcript posts do not let a caller make the next call

`NextScalarC`, `GrindCheckC` and `NextScalarsC` have the whole transcript in `Out`, the `proof` word at `+328` included, and their `some` post is `TranscriptAtH env m' a t' bs`: a `Proof` sits at `proofAddr m' a`, but nothing says this is `proofAddr m a`. The next call's `TranscPre` needs `ReadOk env sp (proofAddr m' a) 48`, and the slot `Apart` from it and (now) `OffFree` of it: none follows from the post or the frame. `verify_bus_balance` (B) and `sumcheck` (T4) call these back to back on one transcript. The fact is true and the author's `Transcript/NextScalar/Repr.lean` proves it internally. Fix: add `proofAddr m' a = proofAddr m a` to each `some` post, or narrow `Out` to the sponge and `stream_offset`.

### R1-6 (major, open, not a statement defect). `Repr/Transcript.lean` ships no lemma

Every consumer holds a transcript across calls that do not touch it and across `DuplexC`/`SampleC`, which speak of the sponge alone. Missing: `ProofAtH.keep` and `TranscriptAtH.keep` under a `FrameW` that misses the 360 bytes, the 48 bytes and the blocks; a `VecAtH.keep` for elements owning blocks (the openings); `TranscriptAtH.of_sponge` (rebuild after only the sponge changed); `TranscPre` from a caller's `sp` to a callee's; `OffFree` and `InHeapB` from `Canon.block` and `b ∈ live`. Without them B, K, W and E each write their own (`WFcommon.md` section 7). Ship them in `Shared/Lemmas/Transcript.lean` with the next commit.

### R1-7 (nit). Fuzz against the Lean

- `transc_pre` checks the stream buffer only: not the openings' blocks, not that each buffer is a shadow-heap block of `alignSize (size * cap)` bytes (`BufH`), not `nodup`, `opening_le` or the `Proof`'s alignment. `ProofAtH` as `main` builds it is not yet confirmed by a run.
- The posts compare the sponge and `stream_offset`, not `opening_offset`, `checked` or the `proof` word, all inside `Out` (R1-5's fact would be checked for free).
- No run reaches `count = 0`, `n = 0`, `ss = []`, an odd `a1`, or an input in the allocator's static: R1-2 to R1-4 are exactly the cases the fixtures never produce. The new `wt2.py` negative controls (`unaligned`, `sretfree`) are the right tool; add these three.
- **The peak claim** is tested at every call (`capture.py`: `f.peak > f.tau + con.P(c)`), and mutation 852 was caught at `ConcatSliceEC` (332 calls). It is not exercised for `ConcatVecEC` (568 calls, the top never rose) nor for `NextScalarsC`'s sum over the growth (mutation 822 not caught). Both are upper bounds I confirmed from the code, so nothing is unsound; a fresh-heap unit case would make both mutations fail.

### R1-8 (nit). Small things

- `Shared.Apart` duplicates `Spec.Transcript.Apart`, and `TranscriptAtH.proof_apart` spells it out again. `OffFree` belongs beside `ReadOk`/`DstOk` in `Contracts/Mem.lean`, not in `Contracts/Transcript.lean`.
- Literal offsets where `GenF.Layouts` has names: `ConcatSliceEC`'s `16 * k`, `16 * k + 8`; `ConcatVecEC`'s `24#64`, `16#64`, `40#64`.
- The `Err` posts say nothing of the transcript: correct (the Rust leaves it half-advanced on `GrindingNonce`), but say so in the docstrings.
- `GrindCheckC`'s `a1 < 2^32` excludes a `u32` with bit 31 set (sign-extended by the ABI). Harmless: `grinding_bits` is at most 128.
- `SretOk` now lets `sret` lie inside an input's own block (`ConcatVecEC`'s `bx`). True as stated (the header is written last), only surprising.

## Are the T2 contracts usable without an `EVecAtH` to `SliceEAt` bridge?

Yes. Only `ConcatSliceEC` takes slices, and since `b5234b5c2e` `SliceEAt` is `ESliceH` of the slice's two words, so `ESliceH.of_eVecAtH` is the bridge for a whole heap `Vec`, its `hheap` hypothesis from `Canon.block` and `bs ⊆ live`, which also gives the new `OffFree`. Two small lemmas are still missing for L and B: `ESliceH` of a sub-slice (`&v[1..]`), and `ESliceH` kept across the stores that build the slice table.

## Evidence

- Kernel checks: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/wt2c/Cex.lean`, run with `lean-slot.sh --timeout 600 lake env lean` from `leanVM-t11/formal/rv64mc` (the faithful base's built library, read only), rc 0. `evec_misaligned`: `[propext, Classical.choice, Quot.sound]`; `no_allocAt_of_slot_at_bottom`: `[propext, Quot.sound]`; `offFree_alloc_static`: `[propext]`. The file inlines `InHeapB` as of `83ef89f20` and `OffFree` as of `79f233999c`.
- Disassembly: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/wt2c/genF.dis` (`llvm-objdump -d out/genF.elf`).
- Not machine-checked: the execution halves of R1-2, R1-3 and R1-4 (read from the disassembly) and R1-5 (argued from the definitions). The uncommitted `Contracts/Merkle.lean` and `Contracts/Sumcheck.lean` were not reviewed beyond noting that they inherit `OffFree`. `f0428e0257` (the proofs of `duplex` and `sample`) touches no shared statement and was not reviewed. Nothing is left running.

# Round 2

Reviewed through `git show`: `a162425533` (the fixes for R1-2 to R1-5 and R1-8) and `7936c16f4e` (`MerkleC`, `SumcheckC`, new), under `WFcommon.md` at `809c8ccdac`. Nothing edited.

## Verdict per contract

| contract | verdict at `7936c16f4e` |
| --- | --- |
| `DuplexC`, `SampleC` | fit to build on |
| `TranscriptAtH`, `ProofAtH`, `PathAtH`, `PhaseAtH`, `proofAddr`, `InHeapB`, `OffFree` | fit to build on |
| `NextScalarC`, `GrindCheckC`, `NextScalarsC` | fit to build on |
| `ConcatVecEC`, `ConcatSliceEC`, `FromElemOptEC` | fit to build on |
| `MerkleC` | not yet: R2-1, R2-2, R2-3 (three one-line changes), then fit |
| `SumcheckC` | not yet: R2-1, R2-2 (two one-line changes), then fit |

W, B and L can start now on the first four rows. Do not freeze `MerkleC` and `SumcheckC` as committed.

## `a162425533`: disposition of the round 1 findings

| finding | disposition | what I checked |
| --- | --- | --- |
| R1-1 (a), (b) | resolved (`79f233999c`) | `InHeapB` aligned; `SretOk` and `NextScalarsC` use `OffFree` |
| R1-2 | resolved | `(regs .x11).toNat % 8 = 0` in all three runtime `Pre`s |
| R1-3 | resolved | `ss ≠ []` in `ConcatSliceEC`'s `Pre` |
| R1-4 | resolved | `OffFree`'s outside-the-heap case also asks `a + n ≤ alloc.heap ∨ alloc.heap + statSize ≤ a`; now in `Contracts/Mem.lean` |
| R1-5 | resolved for the three T2 contracts | `proofAddr m' a = proofAddr m a` in each `some` post; not carried into `MerkleC`/`SumcheckC` (R2-1) |
| R1-6 | deferred | see below |
| R1-7 | partly resolved | the posts now compare the proof reference (seed 772); `badargs` and fresh-heap `peak` unit modes added, and the peak mutations are now caught (167 of 200). Still open: `transc_pre` does not check the openings' blocks, `nodup` or `opening_le`, and the posts do not compare `opening_offset` or `checked` |
| R1-8 | resolved | `Apart` is the legacy one, exported; layout names (`vecB`, `sliceB`, `sliceLen`, `eB`, `concatBytes`: offsets 16 and 40 as before); the `Err` posts' silence documented |

**Nothing new introduced.** I reread each changed `Pre` and post against the disassembly. The new `OffFree` holds at every real site: a slot or input on the caller's stack is above `stackLimit`, which `AllocEnv.Ok` puts above the allocator's static; an input in the static data is disjoint from it by the same fact; a region in a block in use takes the third disjunct. `OffFree` is monotone in `live`, so it survives a call that only adds blocks.

**The round 1 counterexamples against the new statements.** `wt2c/Cex2.lean` imports the committed `Contracts/Runtime.lean` (read-only, t7's own built library, rc 0) and proves each excluded:

- `not_inHeapB_misaligned`: the block at `bottom + 1` of `evec_misaligned` is not `InHeapB` (R1-1 a).
- `not_sretOk_hole`: a slot in the heap inside no block in use is not `SretOk` (R1-1 b, the state of `no_allocAt_of_slot_at_bottom`).
- `not_offFree_static`: a region meeting the allocator's static is not `OffFree`, the blocks in use lying in the heap (R1-4, the `used`-word input).
- R1-2 and R1-3 are excluded by the new conjuncts read directly (`a1 % 8 = 0`, `ss ≠ []`).

Axioms: `[propext, Quot.sound]` each.

**Is deferring R1-6 acceptable?** Yes for starting. It is proof work and changes no statement, and L does not use the transcript at all. The condition: the follow-up lands before a W, B or K worker reaches its first call that holds a transcript across another call, which is early (every `verify_*` does it in its first part). To stop private copies in the meantime, announce the lemmas' names and statements now, even unproved in a branch: `ProofAtH.keep`, `TranscriptAtH.keep`, `VecAtH.keep` for block-owning elements, `TranscriptAtH.of_sponge`, `TranscPre` at a callee's `sp`, `OffFree.mono` in `live`, `InHeapB`/`OffFree` from `Canon.block`.

## `7936c16f4e`: `MerkleC` and `SumcheckC`

### What held

- **`MerkleC` against the code (381 instructions) and `Model.TM.merkle`.** `block_length & (block_length - 1) ≠ 0` is `Err`; the height comes from a table byte, so `a3 ≠ 0` in `Pre` is right and every caller has it. Then the phase at `opening_offset` (stored back before the checks), every path's leaf length against `a6` and sibling count against the height, the count against `a5`, each `leaf_index` against the query, and in checked mode each root by `memcmp`: the Model's order. The four `Err`s write `(-1, code)`. The result is `(count, ptr, count)` with each slice `(leaf.ptr, leaf.len)`, or `(0, 8, 0)`.
- **`Fail := False` is right.** The function calls no panic stub; its only stop is `halt` after a failed `allocate_first_fit`, and `__rust_alloc`, whose contract stops only without `Room`.
- **`merkleP`, `merkleD`.** One leaf buffer of `8 * leaf.len` bytes (align 1, none for an empty leaf) is allocated and freed per path, only in checked mode and only after the shape and position checks, so `leaf.len = a6` and the count is `a5`. The result's `16 * count` bytes come after the last free. The maximum of the two is the peak; the result is the drift.
- **`SumcheckC` against the code (548 instructions) and `Model.TM.sumcheck`.** `roundPolyFail` follows `sumcheckRoundPoly` step for step, with the same `usizeSub`/`usizeAdd` and grind numerator; `sumcheckFail` folds it with `sumcheckRound`. The panic stubs called are one `panic_fmt` and one `panic_bounds_check` (the inlined `next_scalar`), plus those inside `next_scalars` and `grind_check`; `grow_one` is dead (the capacity is the rounds'). Three cases of the post exhaustive, `¬ Fail` in the `none` case, `Fail` implying the Model's `none`.
- **`sumcheckP`.** Point buffer, then per round the tail's growth (`collectP (count - 2)` or `(count - 1)`, monotone), a head of 16 or 32 bytes, the concatenation of `16 * count`; all three freed before the next round, so the live set returns to the entry's plus the point and `GhostOk.hi_le_of_same` brings the top back. `with_capacity` has no overflow check in the code, but `ReadOk` of `24 * |eqs|` bytes bounds `a6`.
- **`2 ≤ count`** is `Model.Sim.sumcheckRoundPoly`'s hypothesis; sites pass 3, 4, 5.
- **Free holes.** `TranscSlotPre` and `InputOk` take the corrected `OffFree` for the slot, the transcript, the `Proof` and every input; the proof's blocks are in `live`.
- **Loops tested at the bottom.** Every do-while in both functions is guarded by a zero test before it (`beqz t0`, `beqz a5`, `beqz a6`, the siblings' `bnez`).
- **Provenance, empty results, tags.** `bufs` new and in `live'`; an empty result owns nothing; the `Ok` capacity cannot equal the `Err` niche (`VecAtH` bounds it).

### R2-1 (major). `MerkleC` and `SumcheckC` do not carry `proofAddr m' a = proofAddr m a`

Both have the whole transcript in `Out` and a `some` post that ends at `TranscriptAtH env m' a t' bs`. This is R1-5 again, and `WFcommon.md`'s new rule ("Posts must let the caller chain calls") names it. After `sumcheck` or `merkle`, a caller cannot re-establish `ReadOk`, `Apart` or `OffFree` of the `Proof` for the next transcript call, which every consumer makes (`verify_stacked_opening` calls `merkle` twice and `sumcheck` after). Fix: add the equation to both `some` posts, and compare it in `t2b.py` as seed 772 does for the others.

### R2-2 (critical). The queries' and the equalities' pointers are loaded from without alignment

- `MerkleC`: `80010b9c: ld t2, 0x0(a4)` reads each query. `Pre` gives `WordsAt m a4 qs` (`getMem` equations and no wrap) and `InputOk` (`ReadOk`, `OffFree`, `Apart`): no alignment of `a4`.
- `SumcheckC`: `80012c64: ld s0, 0x0(s10)` reads each equality's tag, `s10 = a5 + 24 k`. `Pre` gives `OptEAtH` and `InputOk`: no alignment of `a5`.

An odd pointer with the same words satisfies either `Pre`, and the load has no step: the pattern of R1-1 a and R1-2, and `WFcommon.md`'s "Typed reads need alignment". The root is read by `memcmp` only, so it needs none. Fix, inside the nonempty case as the empty-buffer rule asks: `qs = [] ∨ (regs .x14).toNat % 8 = 0` and `eqs = [] ∨ (regs .x15).toNat % 8 = 0` (both loops are skipped at length 0). Add the odd-pointer case to `wt2b.py`'s negative controls. Not machine-checked: read from the disassembly.

### R2-3 (major). `KSliceAtH` gives a consumer no alignment for the leaf it will read

`KSliceAtH bs M a row` says the row's words lie inside one block of `bs` (`b.addr ≤ ptr ∧ ptr + 8 |row| ≤ b.addr + b.size`), not that `ptr` is the block's address nor that it is 8-aligned. W reads the returned leaves with doubleword loads, so its `Pre` or its proof needs `ptr % 8 = 0`, and `InHeapB` aligns only `b.addr`. The code copies `leaf.ptr`, which is the block's address. Fix: in the nonempty case state `ptr.toNat = b.addr` (the strongest, and what `KVecAtH`'s `BufH` gives) or add `ptr.toNat % 8 = 0`. With it, also ship the bridge to whatever slice predicate W's readers take, empty case included.

### R2-4 (nit). `InputOk` constrains an empty input's pointer

At `n = 0`, `ReadOk` and `OffFree` hold of any pointer but `Apart x 0 a 360` does not: it forbids an empty slice whose pointer lies strictly inside the transcript. No real site does that (an empty `&[]` is `8`), but it is the empty-buffer rule; write `n = 0 ∨ Apart …`.

### R2-5 (nit). Small things

- `NextScalarsC`'s `Pre` is `TranscSlotPre` at 24 bytes written out; state it by `TranscSlotPre` (moved to `Contracts/Transcript.lean`) so that the three heap-using transcript contracts share one predicate and one re-establishment lemma.
- `MerkleC`'s `none` post is silent on the transcript although the opening offset was stored; say so in the docstring as the others now do.
- `KSliceAtH` reads `&[K]` through `GenF.Layouts.SliceE`; if `layoutsF.txt` prints `&[K]`, name it.

## Evidence, round 2

- `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/wt2c/Cex2.lean`: `lean-slot.sh --timeout 600 lake env lean` from `leanVM-t7/formal/rv64mc` at `7936c16f4e` (tree clean but for the author's untracked `Transcript/NextScalar/`), rc 0.
- `wt2c/merkle.dis`, `wt2c/sumcheck.dis`: the two functions out of `genF.dis`.
- Not machine-checked: R2-2's execution half; R2-1 and R2-3 are argued from the definitions. The middle of `merkle` (the sibling loop's inlined `hash_pair`, about 160 instructions) was checked only for its calls and loop guards. `wt2b.py` and `t2b.py` were read for what their `Pre`s check, not rerun. Nothing is left running.

# Round 3

Reviewed through `git show`: only the lines `d1befeef4f` changes. Nothing edited, nothing built.

## Verdict

`MerkleC` and `SumcheckC` are fit to freeze and build on. Every round 2 finding is resolved, and the changes introduce nothing new. With rounds 1 and 2, all twelve T2 statements are now fit.

## Disposition

| item | disposition | what I checked |
| --- | --- | --- |
| R2-1 | resolved | both `some` posts end with `proofAddr m' (regs .x11) = proofAddr m (regs .x11)`; the posts now bind `m` |
| R2-2 | resolved | `qs = [] ∨ (regs .x14).toNat % 8 = 0` in `MerkleC`, `eqs = [] ∨ (regs .x15).toNat % 8 = 0` in `SumcheckC`, each inside the nonempty case; the registers are the ones the loads use (`a4`, `a5`) |
| R2-3 | resolved | `KSliceAtH`'s nonempty case is `b.addr = ptr.toNat` with the end inside the block. The block is in `bs`, and the same post's `TranscriptAtH env m' … bs` gives `InHeapB`, so W gets alignment and the window. It is what the code stores (`leaf.ptr`), and `t2b.py` now checks equality |
| R2-4 | resolved | `InputOk`'s third conjunct is `n = 0 ∨ Apart …`; an empty input's pointer is unconstrained |
| R2-5 | resolved | `TranscSlotPre` moved verbatim to `Contracts/Transcript.lean`. `NextScalarsC`'s `Pre` is `own = [] ∧ TranscSlotPre … ResultVecE.byteSize t m`: the same ten conjuncts as before, reordered (blocks in use, `TranscPre`, `DstOk` and alignment of the slot, the slot apart from the transcript, the `Proof` and the proof's blocks, `OffFree` of the slot, the transcript and the `Proof`). `MerkleC`'s `Err` post documented |
| R1-7 | resolved | `transc_pre` now walks every proof block (stream, openings, phases, leaves, siblings) for alignment and distinctness and checks `opening_le`; the posts compare the proof reference, `opening_offset` and `checked`; `off_free` excludes the allocator's static; the queries' and equalities' alignment is in the references. Seed 781: 30,600 calls, 0 failures, `Pre` 0 |
| R1-6 | acceptable as announced | see below |

## The announced lemmas (`Shared/Lemmas/Transcript.lean`'s doc comment)

They are the right ones, and each is true as stated, to the precision a doc comment gives. Checked against the definitions:

- `ProofAtH.keep`, `TranscriptAtH.keep`, `VecAtH.keep`: true. Everything `ProofAtH` reads is the 48 bytes or inside a block of `bs` (`BufH` sizes cover each buffer), and `heap`, `nodup`, `aligned` read no memory. Rounding each block's address down is redundant now that `InHeapB` aligns it, but harmless.
- `TranscriptAtH.of_sponge`: true. `aligned`, `nowrap`, `opening_le` come from `h`; `proof` and `proof_apart` from the agreement on the proof word, the 48 bytes and the blocks; it covers `duplex`, `sample`, `next_scalar` and `grind_check` (for the first two, `o` is the old offset).
- `TranscPre.callee`: true, and `hlim` is not needed: `DstOk`'s stack case and `ReadOk`'s `sp ≤ lo` are both monotone as `sp` goes down.
- `InHeapB.of_canon`: true by `Canon.block` and `GhostOk`'s `bottom`, `top`. `OffFree.of_block`: true by the third disjunct alone.
- `ESliceH.sub`: true, including `k = xs.length` (the empty case asks nothing) and the no-wrap bound.
- `SliceEAt.keep`: true.

Two to add to the list when it lands (neither blocks anything, both are one-liners): `OffFree.mono` (`live ⊆ live'`, needed after every call that adds a block, to re-establish `TranscSlotPre` and `InputOk`), and a `TranscSlotPre` re-establishment lemma bundling `TranscPre.callee`, `OffFree.mono` and the post's `proofAddr` equation, since every consumer of the three heap-using transcript contracts will need exactly that.

## Nits left (no statement change)

- `wt2b.py` has no negative control for an odd queries or equalities pointer; `wt2.py badargs` has the pattern.
- The announced lemmas take the tracks' word until proved: land them with the `next_scalar` proof as planned, before a W, B or K worker's first transcript-holding part merges.

## Evidence, round 3

Read from the diff and the definitions at `d1befeef4f`; the fuzz logs' summaries were read, not rerun. No Lean was run this round: the changes add conjuncts and move one definition, and the commit states every T module rebuilds.
