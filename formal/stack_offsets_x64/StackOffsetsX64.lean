module

public import StackOffsetsX64.EntrySetup
public import StackOffsetsX64.Body
public import StackOffsetsX64.DivSteps
public import StackOffsetsX64.Allocator

/-!
# An x86-64 test image of `stack_offsets`, over Kraken

Under the host-call premise, the entry loads of `argc`, `argv[1]` and the selector byte, `StockEntryImage`, and a
file slice that `stockStubOfSlice` accepts, every run of the entry stub of a linked x86-64 image reaches the stub's
`fail` label at `0x40050f`, reaches the rejection address for the selected case's length (`0x4004fa` or
`0x400501`), or reaches leanVM's `verifier::multilinear::stack_offsets` at `0x400120` with RDI `0x405008`, RSI the
case's input pointer, RDX its length, RSP `0x10010ff8` and the return address `0x400449` at RSP
(`StackOffsetsX64.Admission.stockStubFileEntryOutcome`, `StackOffsetsX64.Admission.stockFixtureEntryAbi`). That
`stack_offsets` reads its result's address from RDI comes from the pinned build's disassembly, not from these
proofs, which state nothing about the direction flag or the buffer at `0x405008`. The linked `stack_offsets` body
is laid out as Kraken directives (`StackOffsetsX64.Body`), and the three linked divides of `__rust_alloc` and
`drift::sort` as Kraken directive rows with the steps of their instructions (`StackOffsetsX64.DivSteps`). The
linked `__rust_alloc`, `__rust_alloc_zeroed` and `memset` are laid out the same way, with their straight-line runs
under explicit premises on the state (`StackOffsetsX64.Allocator`). The bytes
of each directive rest on the encoding replays: `README.md` says what is proved, assumed and not proved.

The results that `README.md` presents are pinned below, and `check-all.sh` names each of them in its axiom
footprint check, which also checks that every `StackOffsetsX64` declaration depends on Lean's three standard axioms
at most: a deleted or renamed result fails the build and that check.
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
