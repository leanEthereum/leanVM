module

public import StackOffsetsX64.EntrySetup
public import StackOffsetsX64.Body
public import StackOffsetsX64.DivSteps
public import StackOffsetsX64.PanicPaths
public import StackOffsetsX64.SortEntry
public import StackOffsetsX64.Allocator
public import StackOffsetsX64.AllocatorContracts
public import StackOffsetsX64.BodyCalls
public import StackOffsetsX64.Singleton
public import StackOffsetsX64.Program
public import StackOffsetsX64.RunImage
public import StackOffsetsX64.StockRun
public import StackOffsetsX64.SortContracts
public import StackOffsetsX64.BodySorted
import StackOffsetsX64.FileRangeBinding

/-!
# An x86-64 test image of `stack_offsets`, over Kraken

The proofs are about one linked x86-64 test image that calls leanVM's `verifier::multilinear::stack_offsets`, over
Kraken's x86-64 semantics. `README.md` gives each result with its premises.

## What is proved

- The entry stub (`StackOffsetsX64.Admission`, in `EntrySetup`, `StubFileBinding` and `AdmissionRun`): under the
  host-call premise, the entry loads of `argc`, `argv[1]` and the selector byte, `StockEntryImage`, and a file slice
  that `stockStubOfSlice` accepts, every run of the stub reaches its `fail` label at `0x40050f`, reaches the
  rejection address for the selected case's length (`0x4004fa` or `0x400501`), or reaches `stack_offsets` at
  `0x400120` with RDI `0x405008`, RSI the case's input pointer, RDX its length, RSP `0x10010ff8` and the return
  address `0x400449` at RSP (`stockStubFileEntryOutcome`, `stockFixtureEntryAbi`). Synthetic witnesses show that the
  premises can hold together (`stockEntrySatisfiable`, `stockEntryFileSatisfiable`, `stockEntrySucceeds`).
- The body (`StackOffsetsX64.Body`): the 116 rows of the linked `stack_offsets` are where `bodyText` places them, a
  step at a row's address is that row's step, its jumps and calls go to the linked targets, and the step of its
  `bsr` is given for a zero and a nonzero source.
- The divides (`StackOffsetsX64.DivSteps`): the steps of the three linked divides of `__rust_alloc` and
  `drift::sort`, in any executable that places them, for a nonzero divisor whose quotient fits, and their faults
  otherwise.
- The panic paths (`StackOffsetsX64.PanicPaths`): from the entry of `panic_nounwind_fmt`, `panic_bounds_check` or
  `capacity_overflow`, or from the body's two panic calls, when memory holds the stack bytes that the run writes,
  the run reaches the first `ud2` of `rust_begin_unwind` at `0x400580`.
- The sort entry (`StackOffsetsX64.SortEntry`): from `driftsort_main`, for a length `n` from 1 to 512 with the stack
  bytes below RSP present, a run reaches `drift::sort` and runs through its divide, with RAX `2^62 / n` and RDX
  `2^62 % n` (`sortEntryRunsDivide`).
- The allocator (`StackOffsetsX64.Allocator`): for an arena cursor at most `0x78000000` in `NEXT`, `__rust_alloc`
  with alignment 8 returns the cursor rounded up to 8 and sets `NEXT` to that plus the size, or returns zero; for a
  nonzero such cursor, a size that does not wrap past the rounded cursor (`noWrap`) and, when the block fits,
  `memset`'s address in the GOT slot, `__rust_alloc_zeroed` sets `NEXT` to the rounded cursor plus the size and
  reaches `memset` with the block, zero and the size, or returns zero; `memset` fills an eight-byte aligned
  destination whose length is a multiple of 8; and one state meets the premises of all three.
- The contract of `__rust_alloc_zeroed` (`StackOffsetsX64.AllocatorContracts`): for a request of `8 * count` bytes,
  under explicit premises on `NEXT`, the GOT slot, the return slot and the block's bytes, with the block apart from
  `NEXT`, `__rust_alloc_zeroed` and `memset` together return either the cursor rounded up to 8, which is aligned and
  at or above the cursor, with `NEXT` the end of the block, exactly the block's bytes zero and every byte outside
  the block and `NEXT` unchanged, or, when the block would end above `0x78000000`, null with memory unchanged; and
  one state meets every premise.
- The body's calls of the allocators (`StackOffsetsX64.BodyCalls`): one executable places the body, the three
  allocator functions and the panic rows together. From the call of `__rust_alloc` at `0x40014b`, with a cursor at
  most `0x78000000` in `NEXT` and RSI 8, and from `0x40021b`, the row before the call of `__rust_alloc_zeroed`, for
  any state there with the size `8 * count` in R12, a cursor from `0x20000000` to `0x78000000` in `NEXT` and the
  block's end below `2 ^ 64` (`noWrap`), the run reaches the return address with the callee's result and the return
  address kept at RSP - 8, when the eight bytes below RSP are present and apart from `NEXT` (and, for the zeroed
  call, from the GOT slot and the block) and, for the zeroed call when the block fits, the GOT slot holds `memset`
  and the block's qwords are present; one state meets all these premises. From either return address with RAX zero
  and the 24 bytes below RSP present, the run reaches the first `ud2` at `0x400580`.
- The run for one entry (`StackOffsetsX64.Singleton`): from `0x400120` with RSP `0x10010ff8`, RDI `0x405008`, the length
  1 and an input word holding an exponent `k` below 64, under explicit premises on the stack, the result buffer, `NEXT`,
  the arena and the GOT slot, every run either returns to `0x400449` with RSP and the callee-saved registers restored,
  DF as at the entry (`singletonReturnsKeepsDf`) and the vector of the one offset 0 with log size `k` written through
  RDI, its block aligned, at or above the entry cursor and ending at the new `NEXT`, and every byte outside the stack
  frame, `NEXT` with the result buffer, and the two blocks unchanged, or, when the arena has no room for the two blocks,
  reaches the first `ud2` at `0x400580` (`singletonOutcome`, `singletonReturns`); one state meets the premises for each
  `k` (`singletonPremisesSatisfiable`).
- The run for the empty input (`StackOffsetsX64.Singleton`): from `0x400120` with RSP `0x10010ff8`, RDI `0x405008` and
  the length 0, with the return address at RSP, the 40 bytes below it and the result buffer present, every run returns
  to `0x400449` with RSP eight bytes up, the callee-saved registers and DF as at the entry, the capacity 0, the data
  pointer 8, the length 0 and the log size 0 written through RDI, and every byte outside the five saved registers and
  the result buffer unchanged, `NEXT` included (`emptyReturns`); one state meets the premises
  (`emptyPremisesSatisfiable`).
- The program outside the sort functions (`StackOffsetsX64.Program`): one executable, `programTextWithoutSort`,
  places every row a run executes outside the two sort functions and the routines they call (`memcpy`): the body,
  the stub, the three allocator functions and the panic rows (`programTextWithoutSortAt`). An executable with
  `ProgramWithoutSortAt` has every placement that the stub theorems and the body theorems take
  (`ProgramWithoutSortAt.cliSelection` to `ProgramWithoutSortAt.admission`, and `FixtureAt`), and
  `stockProgramWithoutSortOfSlice` binds it to the stub's bytes in a file (`stockProgramWithoutSortFilePlacements`).
  The rows of the sort functions and `memcpy` are not among them.
- The image of a run for the cases 0 to 2 (`StackOffsetsX64.Admission`, in `RunImage`): `StockSmallCaseRunImage`
  states the image facts that a run from `_start` through the body reads for the cases 0 to 2, at the ranges that
  `FileRanges` names; they give `StockEntryImage` (`StockSmallCaseRunImage.entryImage`) and the loads of `NEXT`, the
  GOT slot of `memset`, the inputs of the cases 0 to 2, the record words and the result buffer
  (`StockSmallCaseRunImage.nextWord` to `StockSmallCaseRunImage.resultPresent`), and a synthetic file meets them
  (`stockSmallCaseRunImageSatisfiable`), which rules out premises that conflict. The data of the cases 3 to 10 and
  the GOT slot of `memcpy` are not among them. `FileRangeBinding` checks that the pinned statements read the file at
  the named ranges.
- The run from `_start` to the stub's comparison for the cases 0 to 2 (`StackOffsetsX64.StockRun`): under the
  host-call premise, the entry loads of `argc`, `argv[1]` and the selector byte, `StockSmallCaseRunImage`, a selector
  byte `0`, `1` or `2` and DF clear at `_start`, in an executable with `ProgramWithoutSortAt` and the admission
  placement, every run from `0x4002f0` reaches `fail` at `0x40050f` in `StockSetupFailed`, because `argc` is not 2
  or a host call of the setup did not return its success value, or reaches the `repz cmpsq` at `0x4004ea` in
  `StockCompareReady`: `stack_offsets` returned, the checks of RSP, the sentinels, the capacity, the length and the
  log size passed, RCX is the case's length, RSI the result's data pointer and RDI the expected offsets pointer, each
  of those qwords at RSI equals the one at RDI, ZF is set and DF clear (`stockSmallCaseRunFailsOrReachesCompare`, and
  `stockFileSmallCaseRunFailsOrReachesCompare` for the executable bound to a file's stub bytes); a synthetic file and
  entry state meet the premises for each of the selector bytes `0`, `1` and `2`
  (`stockSmallCaseRunPremisesSatisfiable`). The run stops at the comparison, which Kraken does not model.
- The contracts of the sort functions (`StackOffsetsX64.SortContracts`, with `StackOffsetsX64.WordArrays`):
  `InsertionSortContract` and `DriftsortMainContract` state, as premises that no theorem proves for the linked code,
  that `insertion_sort_shift_left` and `driftsort_main` return with the array of distinct indices at RDI sorted by
  the key of the linked comparison, `xs.mergeSort (keyLe sizes)`, the callee-saved registers and DF kept and every
  byte outside the array and a named stack window unchanged. Each holds for a step relation that sorts in one step,
  which is not Kraken code, and one state meets its premises (`insertionSortContractSatisfiable`,
  `driftsortMainContractSatisfiable`); no executable is shown to place the body and meet both. The stack windows are
  counted by hand from the frames in the pinned disassembly, and no check derives them from those bytes. A
  `keyLt`-sorted permutation is that result (`eq_mergeSort_of_perm_of_pairwise`).
- The run for 2 to 96 entries under the sort contracts (`StackOffsetsX64.BodySorted`): from `0x400120` for an input
  of 2 to 96 sizes whose blocks total below `2 ^ 64`, under explicit premises on the stack, the result buffer, the
  input, `NEXT`, the arena and the GOT slots (`SortedEntry`), in an executable with `FixtureAt` whose step meets
  `InsertionSortContract` and `DriftsortMainContract`, every run either returns to `0x400449` with RSP, the
  callee-saved registers and DF restored and the offsets and the log size of `stackOffsets`
  (`StackOffsetsX64.StackOffsetsSpec`, the statement's definitions, whose kernel declarations `spec-copy-check.sh`
  compares with the statement's, with `#guard`s on the stub's cases and on four small inputs), written through RDI,
  or, when the arena has no room for the two blocks, reaches the first `ud2` at `0x400580`
  (`stackOffsetsOutcomeUnderSortContracts`, `stackOffsetsReturnsUnderSortContracts`); one state meets `SortedEntry`
  for each length (`sortedPremisesSatisfiable`). The sort functions are assumed through their contracts, not proved,
  so the run says nothing about the linked image: no theorem shows that its sort code meets the contracts.

## What is trusted

Kraken's instruction semantics, its parser, which reads the AT&T text of the modules, and its AT&T printer; GNU as,
which ties each directive to the linked bytes in the encoding replays; and the linkers, GNU ld and LLD, whose
images `replay/check-image.py` checks outside Lean. The host calls of the stub are a premise, not a model of Linux.

## What is not proved

What `stack_offsets` computes for an input `[k]` with `k` of 64 or more, for an input of two or more entries without
the sort contracts, which no theorem proves for the linked code, and for more than 96 entries; the ownership of the
blocks, which needs the runtime's invariant that no live object lies at or above the cursor; a safety property of
every prefix of a run, since each theorem states what a run reaches or what a step gives; page permissions, which
Kraken does not check, and the loader; the stub's comparison `repz cmpsq` at `0x4004ea`, which Kraken does not model,
and the `exit` call after it, so no theorem gives the exit code; the run from `_start` for the cases 3 to 10; the
composition of the body's call of `driftsort_main` with the theorems about the sort entry; the `div %rsi` path of
`__rust_alloc`; `memset`'s byte path; the insertion sort and the rest of the sort code after the divide of
`drift::sort`, and so that they meet their contracts; and a stack bound.

## Checks

The six encoding replays (`replay-body.sh`, `replay-admission.sh`, `replay-div.sh`, `replay-panic.sh`,
`replay-sort-entry.sh` and `replay-allocator-encoding.sh` in `replay/`, through `cli/`) assemble the printed
directives with GNU as and compare them with the linked bytes, and `replay-image-ranges.sh` compares the named ranges
with `check-image.py`'s. The 89 results that `README.md` presents are pinned below, and `check-all.sh` names each of
them in its axiom footprint check, which also checks that every `StackOffsetsX64` declaration depends
on Lean's three standard axioms at most: a deleted or renamed result fails the build and that check.
-/

/-- info: 'StackOffsetsX64.Admission.stockStubFileEntryOutcome' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Admission.stockStubFileEntryOutcome

/-- info: 'StackOffsetsX64.Admission.stockEntryOutcome' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Admission.stockEntryOutcome

/-- info: 'StackOffsetsX64.Admission.stockStubFileAdmissionOutcome' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Admission.stockStubFileAdmissionOutcome

/-- info: 'StackOffsetsX64.Admission.stockAdmissionRunOutcome' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Admission.stockAdmissionRunOutcome

/-- info: 'StackOffsetsX64.Admission.stockStubFilePlacements' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Admission.stockStubFilePlacements

/-- info: 'StackOffsetsX64.Admission.stockStubTextAdmissionAvoidsFixture' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Admission.stockStubTextAdmissionAvoidsFixture

/-- info: 'StackOffsetsX64.Admission.stockFixtureEntryAbi' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Admission.stockFixtureEntryAbi

/-- info: 'StackOffsetsX64.Admission.stockEntrySatisfiable' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Admission.stockEntrySatisfiable

/-- info: 'StackOffsetsX64.Admission.stockEntryFileSatisfiable' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Admission.stockEntryFileSatisfiable

/-- info: 'StackOffsetsX64.Admission.stockEntrySucceeds' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Admission.stockEntrySucceeds

/-- info: 'StackOffsetsX64.Admission.stockHostAtSatisfiable' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Admission.stockHostAtSatisfiable

/-- info: 'StackOffsetsX64.Admission.hostSetupCallSatisfiable' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Admission.hostSetupCallSatisfiable

/-- info: 'StackOffsetsX64.Body.bodyTextAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Body.bodyTextAt

/-- info: 'StackOffsetsX64.Body.bodyStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Body.bodyStep

/-- info: 'StackOffsetsX64.Body.bodyBranchTargets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Body.bodyBranchTargets

/-- info: 'StackOffsetsX64.Body.bodyCallTargets' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Body.bodyCallTargets

/-- info: 'StackOffsetsX64.Body.bodyBsrNonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Body.bodyBsrNonzero

/-- info: 'StackOffsetsX64.Body.bodyBsrZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Body.bodyBsrZero

/-- info: 'StackOffsetsX64.DivSteps.divlEsiStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.DivSteps.divlEsiStep

/-- info: 'StackOffsetsX64.DivSteps.divlEsiFault' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.DivSteps.divlEsiFault

/-- info: 'StackOffsetsX64.DivSteps.divqRsiStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.DivSteps.divqRsiStep

/-- info: 'StackOffsetsX64.DivSteps.divqRsiFault' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.DivSteps.divqRsiFault

/-- info: 'StackOffsetsX64.DivSteps.allocatorDivlCursor' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.DivSteps.allocatorDivlCursor

/-- info: 'StackOffsetsX64.DivSteps.allocatorDivqZeroHigh' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.DivSteps.allocatorDivqZeroHigh

/-- info: 'StackOffsetsX64.DivSteps.sortDivqPow62' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.DivSteps.sortDivqPow62

/-- info: 'StackOffsetsX64.PanicPaths.panicTextAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.PanicPaths.panicTextAt

/-- info: 'StackOffsetsX64.PanicPaths.panicCallTargets' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.PanicPaths.panicCallTargets

/-- info: 'StackOffsetsX64.PanicPaths.panicNounwindFmtReachesUd2' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.PanicPaths.panicNounwindFmtReachesUd2

/-- info: 'StackOffsetsX64.PanicPaths.panicBoundsCheckReachesUd2' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.PanicPaths.panicBoundsCheckReachesUd2

/-- info: 'StackOffsetsX64.PanicPaths.capacityOverflowReachesUd2' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.PanicPaths.capacityOverflowReachesUd2

/-- info: 'StackOffsetsX64.PanicPaths.bodyBoundsCheckCallReachesUd2' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.PanicPaths.bodyBoundsCheckCallReachesUd2

/-- info: 'StackOffsetsX64.PanicPaths.bodyNounwindFmtCallReachesUd2' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.PanicPaths.bodyNounwindFmtCallReachesUd2

/-- info: 'StackOffsetsX64.PanicPaths.bodyPanicTextAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.PanicPaths.bodyPanicTextAt

/-- info: 'StackOffsetsX64.SortEntry.sortEntryTextAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.SortEntry.sortEntryTextAt

/-- info: 'StackOffsetsX64.SortEntry.sortEntryCallTargets' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.SortEntry.sortEntryCallTargets

/-- info: 'StackOffsetsX64.SortEntry.sortEntryBranchTargets' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.SortEntry.sortEntryBranchTargets

/-- info: 'StackOffsetsX64.SortEntry.driftsortMainEntersDriftSort' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.SortEntry.driftsortMainEntersDriftSort

/-- info: 'StackOffsetsX64.SortEntry.driftSortRunsDivide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.SortEntry.driftSortRunsDivide

/-- info: 'StackOffsetsX64.SortEntry.sortEntryRunsDivide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.SortEntry.sortEntryRunsDivide

/-- info: 'StackOffsetsX64.Allocator.rustAllocTextAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Allocator.rustAllocTextAt

/-- info: 'StackOffsetsX64.Allocator.rustAllocZeroedTextAt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Allocator.rustAllocZeroedTextAt

/-- info: 'StackOffsetsX64.Allocator.memsetTextAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Allocator.memsetTextAt

/-- info: 'StackOffsetsX64.Allocator.allocatorBranchTargets' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Allocator.allocatorBranchTargets

/-- info: 'StackOffsetsX64.Allocator.allocatorRipTargets' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Allocator.allocatorRipTargets

/-- info: 'StackOffsetsX64.Allocator.rustAllocReturns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Allocator.rustAllocReturns

/-- info: 'StackOffsetsX64.Allocator.rustAllocZeroedReachesMemsetOrReturnsNull' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Allocator.rustAllocZeroedReachesMemsetOrReturnsNull

/-- info: 'StackOffsetsX64.Allocator.memsetQwordIteration' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Allocator.memsetQwordIteration

/-- info: 'StackOffsetsX64.Allocator.memsetFills' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Allocator.memsetFills

/-- info: 'StackOffsetsX64.Allocator.allocatorTextAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Allocator.allocatorTextAt

/-- info: 'StackOffsetsX64.Allocator.allocatorPremisesSatisfiable' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Allocator.allocatorPremisesSatisfiable

/-- info: 'StackOffsetsX64.Allocator.alignUp8Bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Allocator.alignUp8Bounds

/-- info: 'StackOffsetsX64.Allocator.rustAllocZeroedReturns' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Allocator.rustAllocZeroedReturns

/-- info: 'StackOffsetsX64.Allocator.rustAllocZeroedPremisesSatisfiable' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Allocator.rustAllocZeroedPremisesSatisfiable

/-- info: 'StackOffsetsX64.BodyCalls.fixtureTextAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.BodyCalls.fixtureTextAt

/-- info: 'StackOffsetsX64.BodyCalls.bodyAllocCallReturns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.BodyCalls.bodyAllocCallReturns

/-- info: 'StackOffsetsX64.BodyCalls.bodyZeroedCallReturns' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.BodyCalls.bodyZeroedCallReturns

/-- info: 'StackOffsetsX64.BodyCalls.bodyAllocNullReachesUd2' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.BodyCalls.bodyAllocNullReachesUd2

/-- info: 'StackOffsetsX64.BodyCalls.bodyZeroedNullReachesUd2' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.BodyCalls.bodyZeroedNullReachesUd2

/-- info: 'StackOffsetsX64.BodyCalls.bodyCallPremisesSatisfiable' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.BodyCalls.bodyCallPremisesSatisfiable

/-- info: 'StackOffsetsX64.Singleton.singletonOutcome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Singleton.singletonOutcome

/-- info: 'StackOffsetsX64.Singleton.singletonReturns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Singleton.singletonReturns

/-- info: 'StackOffsetsX64.Singleton.singletonPremisesSatisfiable' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Singleton.singletonPremisesSatisfiable

/-- info: 'StackOffsetsX64.Singleton.singletonReturnsKeepsDf' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Singleton.singletonReturnsKeepsDf

/-- info: 'StackOffsetsX64.Singleton.emptyReturns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Singleton.emptyReturns

/-- info: 'StackOffsetsX64.Singleton.emptyPremisesSatisfiable' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Singleton.emptyPremisesSatisfiable

/-- info: 'StackOffsetsX64.Program.programTextWithoutSortAt' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Program.programTextWithoutSortAt

/-- info: 'StackOffsetsX64.Program.ProgramWithoutSortAt.cliSelection' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Program.ProgramWithoutSortAt.cliSelection

/-- info: 'StackOffsetsX64.Program.ProgramWithoutSortAt.setupChecks' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Program.ProgramWithoutSortAt.setupChecks

/-- info: 'StackOffsetsX64.Program.ProgramWithoutSortAt.stackWindow' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Program.ProgramWithoutSortAt.stackWindow

/-- info: 'StackOffsetsX64.Program.ProgramWithoutSortAt.caseSelection' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Program.ProgramWithoutSortAt.caseSelection

/-- info: 'StackOffsetsX64.Program.ProgramWithoutSortAt.admission' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Program.ProgramWithoutSortAt.admission

/-- info: 'StackOffsetsX64.Program.stockProgramWithoutSortFilePlacements' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Program.stockProgramWithoutSortFilePlacements

/-- info: 'StackOffsetsX64.Admission.StockSmallCaseRunImage.entryImage' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Admission.StockSmallCaseRunImage.entryImage

/-- info: 'StackOffsetsX64.Admission.StockSmallCaseRunImage.nextWord' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Admission.StockSmallCaseRunImage.nextWord

/-- info: 'StackOffsetsX64.Admission.StockSmallCaseRunImage.memsetSlotWord' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Admission.StockSmallCaseRunImage.memsetSlotWord

/-- info: 'StackOffsetsX64.Admission.StockSmallCaseRunImage.smallCaseWord' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Admission.StockSmallCaseRunImage.smallCaseWord

/-- info: 'StackOffsetsX64.Admission.StockSmallCaseRunImage.expectedOffsetsWord' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Admission.StockSmallCaseRunImage.expectedOffsetsWord

/-- info: 'StackOffsetsX64.Admission.StockSmallCaseRunImage.expectedLogWord' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Admission.StockSmallCaseRunImage.expectedLogWord

/-- info: 'StackOffsetsX64.Admission.StockSmallCaseRunImage.resultPresent' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Admission.StockSmallCaseRunImage.resultPresent

/-- info: 'StackOffsetsX64.Admission.stockSmallCaseRunImageSatisfiable' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.Admission.stockSmallCaseRunImageSatisfiable

/-- info: 'StackOffsetsX64.StockRun.stockSmallCaseRunFailsOrReachesCompare' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.StockRun.stockSmallCaseRunFailsOrReachesCompare

/-- info: 'StackOffsetsX64.StockRun.stockFileSmallCaseRunFailsOrReachesCompare' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.StockRun.stockFileSmallCaseRunFailsOrReachesCompare

/-- info: 'StackOffsetsX64.StockRun.stockSmallCaseRunPremisesSatisfiable' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.StockRun.stockSmallCaseRunPremisesSatisfiable

/-- info: 'StackOffsetsX64.WordArrays.eq_mergeSort_of_perm_of_pairwise' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.WordArrays.eq_mergeSort_of_perm_of_pairwise

/-- info: 'StackOffsetsX64.SortContracts.insertionSortContractSatisfiable' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.SortContracts.insertionSortContractSatisfiable

/-- info: 'StackOffsetsX64.SortContracts.driftsortMainContractSatisfiable' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.SortContracts.driftsortMainContractSatisfiable

/-- info: 'StackOffsetsX64.BodySorted.stackOffsetsOutcomeUnderSortContracts' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.BodySorted.stackOffsetsOutcomeUnderSortContracts

/-- info: 'StackOffsetsX64.BodySorted.stackOffsetsReturnsUnderSortContracts' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.BodySorted.stackOffsetsReturnsUnderSortContracts

/-- info: 'StackOffsetsX64.BodySorted.sortedPremisesSatisfiable' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms StackOffsetsX64.BodySorted.sortedPremisesSatisfiable
