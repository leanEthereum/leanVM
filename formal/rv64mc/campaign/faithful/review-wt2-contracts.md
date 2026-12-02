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
