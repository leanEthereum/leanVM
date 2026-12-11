# stack_offsets_x64

Proofs, over Kraken's x86-64 semantics, about one linked x86-64 test program: a static non-PIE image that calls leanVM's `verifier::multilinear::stack_offsets` (`crates/verifier/src/multilinear.rs`) as rustc compiles it for `x86_64-unknown-none`. The image links the entry object `bare/entry.o`, which `replay/build.sh` builds from leanVM at `2f791a48b7c28a40bd72ae62c634f26eda3ae192` and checks by its SHA-256, with a hand-written entry stub (`replay/start-stack-table.S`), by the linker script `replay/strict.ld`. GNU ld 2.42 and LLD 18.1.3 give the same bytes in every range that the proofs model: the stub, its case records, the stack table, the body, the three divides, and `__rust_alloc`, `__rust_alloc_zeroed` and `memset`.

The proofs cover the stub from `_start` to the call of `stack_offsets`, the layout of the linked `stack_offsets` body as Kraken directives, the steps of the three linked divides of the allocator and the sort, and the straight-line runs of the linked `__rust_alloc`, `__rust_alloc_zeroed` and `memset` under explicit premises on the state. They state nothing about what `stack_offsets` computes. The project requires Kraken alone, not `Statement`, and states no end theorem of `Statement/Theorems.lean`. Its library is `StackOffsetsX64`: the stub in namespace `StackOffsetsX64.Admission`, the body in `StackOffsetsX64.Body`, the divides in `StackOffsetsX64.DivSteps`, the allocator functions in `StackOffsetsX64.Allocator`. Each module's docstring says what it proves and how.

## What is proved

The entry theorems (`stockStubFileEntryOutcome`, `stockEntryOutcome`) are about the runs of `hostSetupStep`, Kraken's `step1` with a host transition at the stub's `syscall` rows, and hold under the premises that [What the proofs assume](#what-the-proofs-assume) lists: the host-call premise, the entry loads of `argc`, `argv[1]` and the selector byte (the hypotheses `argcRead`, `argvRead` and `byteRead`), `StockEntryImage` on the entry memory (`image`), and the placements of the stub's rows in the executable (for `stockStubFileEntryOutcome`, the slice that `stockStubOfSlice` accepts, `accepted`). The admission theorems are about the runs of `step1` from `0x400393` under `StockHostAt`.

Under them, from `_start` at `0x4002f0`, every run of the stub reaches its failure label `fail` (`0x40050f`), or reads `argc = 2` and a selector byte `0` to `:`, sets up its arena and stack, and then, for the selected case's length `n`:

- `n ≤ 96`: the run reaches `stack_offsets` at `0x400120` in the state `stockFixtureEntry`, in which (`stockFixtureEntryAbi`) RDI is `0x405008`, RSI is the case's input pointer, RDX is `n`, RSP is `0x10010ff8`, which is 8 modulo 16, and the eight bytes at RSP hold the return address `0x400449`. That `stack_offsets` takes the address of its result in RDI and its input in RSI and RDX is read from the pinned build's disassembly ([`replay/README.md`](replay/README.md), "The entry ABI of `stack_offsets`"), not proved. Nothing is stated about the direction flag, which keeps its value from the entry state (`StockSetupDone`), or about the bytes at `0x405008`: their number and whether they are writable.
- `n = 97`: the run reaches the budget rejection at `0x4004fa`.
- `n ≥ 98`: the run reaches the range rejection at `0x400501`.

| theorem | module | states |
| --- | --- | --- |
| `stockStubFileEntryOutcome` | `EntrySetup` | the outcome above, from `0x4002f0`, for the executable that `stockStubOfSlice` accepts from the 555 bytes at file offset `0x2f0` |
| `stockEntryOutcome` | `EntrySetup` | the same outcome for any executable with the typed placements of the stub's rows |
| `stockStubFileAdmissionOutcome`, `stockAdmissionRunOutcome` | `StubFileBinding`, `AdmissionRun` | the three-way outcome from the stack-window check at `0x400393`, under `StockHostAt` |
| `stockStubFilePlacements` | `StubFileBinding` | an accepted file slice gives every placement that the admission run needs, and the admission bytes come from the same file |
| `stockStubTextAdmissionAvoidsFixture` | `AdmissionRun` | a rejected run of `stockStubText` never executes `0x400120`, and an admitted run reaches it only as its last state |
| `bodyTextAt`, `bodyStep` | `Body` | the 116 rows of the linked body, `0x400120` to `0x4002e4`, are where `bodyText` places them, and a step at a row's address is that row's step |
| `bodyBranchTargets`, `bodyCallTargets` | `Body` | the body's 15 jumps and 6 calls go to the linked targets |
| `bodyBsrNonzero`, `bodyBsrZero` | `Body` | the step of the body's `bsr %rdx,%rcx`, for a nonzero and for a zero source |
| `divlEsiStep`, `divqRsiStep` | `DivSteps` | the step of `div %esi` and of `div %rsi` at any address, after any size-zero labels, for a nonzero divisor whose quotient fits: the quotient in RAX, the remainder in RDX, every value of the status flags |
| `divlEsiFault`, `divqRsiFault` | `DivSteps` | the same steps raise `.divide_error` for a zero divisor or a quotient that does not fit |
| `allocatorDivlCursor`, `allocatorDivqZeroHigh` | `DivSteps` | the steps of `__rust_alloc`'s `div %esi` at `0x40053e`, with EDX zero, ESI nonzero and EAX a cursor `c` (quotient `c / ESI`), and of its `div %rsi` at `0x400535`, with RDX zero and RSI nonzero |
| `sortDivqPow62` | `DivSteps` | the step of `drift::sort`'s `div %rsi` at `0x400802`, with RDX:RAX `2^62` and RSI a positive `n`: quotient `2^62 / n`, remainder `2^62 % n` |
| `rustAllocTextAt`, `rustAllocZeroedTextAt`, `memsetTextAt` | `Allocator` | the 28 rows of `__rust_alloc` (`0x400520` to `0x400575`), the 20 of `__rust_alloc_zeroed` (`0x400590` to `0x4005d8`) and the 26 of `memset` (`0x400640` to `0x40069e`) are where their executables place them |
| `allocatorBranchTargets`, `allocatorRipTargets` | `Allocator` | the 11 jumps go to the linked targets, the RIP-relative rows reach `NEXT` at `0x405000`, and the tail jump of `__rust_alloc_zeroed` reads the GOT slot at `0x404d10` |
| `rustAllocReturns` | `Allocator` | `__rust_alloc` with alignment 8 and a cursor `c ≤ 0x78000000` in `NEXT` returns: RAX `c` rounded up to 8 and `NEXT` that plus the size when the block ends at or below `0x78000000`, RAX zero and memory unchanged otherwise |
| `rustAllocZeroedReachesMemsetOrReturnsNull` | `Allocator` | `__rust_alloc_zeroed` with a cursor `0 < c ≤ 0x78000000`, the rounded cursor plus the size below `2^64` (`noWrap`: the function does not check it, and Rust's `Layout` keeps the size at most `isize::MAX`) and the GOT slot holding `0x400640` advances `NEXT` and reaches `memset` with RDI the block, RSI zero and RDX the size, or returns zero |
| `memsetQwordIteration`, `memsetFills` | `Allocator` | one iteration of `memset`'s qword loop; and for an eight-byte aligned destination and a length `8 count`, `memset` stores the low byte of RSI, repeated eight times, at each qword (`fillWords`) and returns the destination |
| `allocatorTextAt`, `allocatorPremisesSatisfiable` | `Allocator` | one executable, `allocatorText`, places the body and the three functions together, and with it one machine state meets every premise of `rustAllocReturns`, `rustAllocZeroedReachesMemsetOrReturnsNull` and `memsetFills` at once, on their success branches |

The divide lemmas are stated at instruction level: each takes any executable that holds, at the row's address, size-zero labels and then the row, since the functions around the divides are outside these modules. They do not state that a run reaches a divide, or with which operands.

The allocator runs take an executable that places the function's rows and explicit premises on the state: the eight bytes of `NEXT` hold the cursor, the eight bytes at RSP hold the return address and lie apart from `NEXT` or from the filled range, for `__rust_alloc` the alignment in RSI is 8, for `__rust_alloc_zeroed` the cursor is nonzero and the GOT slot holds `memset`'s address, and for `memset` every qword of the destination is present in memory. The cursor bounds come from the fixture's runtime (`replay/src/runtime.rs`): `NEXT` starts at `HEAP_START`, `0x20000000`, and stays at most `HEAP_END`, `0x78000000`. A cursor below `2^32` selects `__rust_alloc`'s `div %esi` path, so its `div %rsi` path is unreachable under these bounds. Each theorem states that the run reaches an address, not what holds at every step before it. Not covered: the composition of `__rust_alloc_zeroed` with `memset`, since `memsetFills` applies only to a length that is a multiple of 8; `__rust_alloc` with a cursor of `2^32` or more or another alignment; and `memset`'s byte path for an unaligned destination or length.

The premises are consistent, and the success branch is satisfiable: `stockEntrySatisfiable` and `stockEntryFileSatisfiable` give an entry state and a file that satisfy every premise of the entry theorems; `stockEntrySucceeds` gives, for that entry state and the selector `0`, a state `d` with `StockSetupDone stockEntryState 0x30 d` (the state in which a run reaches `0x400393` once its three host calls succeed) from which the admission run of `stockStubText` at `0x400393` reaches `stockFixtureEntry` for case 0; and `hostSetupCallSatisfiable` and `stockHostAtSatisfiable` show that no branch holds vacuously. The witnesses are synthetic: they are not the image that Linux loads.

## What the proofs assume

- **Kraken.** The proofs trust Kraken's `step1` and its instruction models: a theorem about the stub is a theorem about Kraken's model of its instructions. Kraken checks no page permissions. The stub's `syscall` rows are raw bytes, which Kraken's semantics do not execute (`Directive.interp` sends a nonempty byte array to `.unimplemented`). The modules write most directives in AT&T syntax (`⸨dir| ...⸩`), read by Kraken's parser: a reader who trusts that text trusts the parser, while the encoding replays check the parsed directives, not the text.
- **The bytes of each row.** `stockStubOfSlice` compares a file slice with `stockStubBytes` and returns the hand-written executable `stockStubText`: it does not decode the bytes. The body's rows, `bodyCode`, the divide rows, `divRows`, and the allocator rows, `rustAllocCode`, `rustAllocZeroedCode` and `memsetCode`, are bound to no bytes in Lean. That the bytes encode the directives rests on the encoding replays (Checks, below), which print each directive with Kraken's AT&T printer, assemble it with GNU as and compare the result with the linked bytes: the printer and the assembler are trusted for that link. The replays do not assemble the printed text verbatim in these places: the two `cmpq` immediates of the admission guards go through `.set` names, so that GNU as keeps their 32-bit width; a `call` is written relative to the label after it (`call .Lafter_N+(d)`); the multi-byte NOPs of at most 11 bytes are written `.nops n`, and `memset`'s 13-byte NOP, which `.nops` would split, as its bytes; and the GOT jump of `__rust_alloc_zeroed`, which Kraken prints without the `*` that GNU as requires, is written `jmp *0x473b(%rip)`.
- **The host calls.** `hostSetupStep` extends `step1` with one transition at each `syscall` row, for `mmap` and `mprotect` in the forms that the stub makes them (`HostSetupArgs`), and lets the call change memory and registers only as `HostSetupCall` allows. It is a premise, not a model of Linux. It leaves RCX, R11 and the status flags arbitrary after a call, and does not model `EEXIST`. Both make it weaker than Linux.
- **The entry state.** The entry theorems take the process entry stack (`argc` at RSP, `argv[1]` at RSP + 16, the selector byte) and `StockEntryImage`: the file holds the 11 case records and the 98-entry stack table and memory returns their bytes, and memory holds some 8 bytes, of any value, at the `selected_case` slot `0x405028`.
- **The linkers and the loader.** `replay/check-image.py` checks the linked images' segments and permissions outside Lean, and the digests of the stub, the body, the case selector, the admission bytes, the three divides, the three allocator functions and the case records' words in both images. The proofs do not model the ELF loader.

## What is not proved

- What `stack_offsets` computes, its stack use, the ownership of the buffer it returns, and the code it calls: the sort, the panic paths, and the allocator beyond the runs and steps above.
- That the exec loader builds a state that meets the entry premises: the entry stack, the mapped stub, `StockEntryImage`, and `mmap` request ranges free of other mappings.
- Read, write and execute access to any byte.
- The `fail` and `exit` paths, and the checks after `stack_offsets` returns.
- A stack bound. The table entries are test values, `4096 + 128 n` (`stackRequired`, `StackTable.lean`), not bounds derived from the code: the stub admits lengths up to 96 because of these values alone.

## Kraken

`lakefile.toml` and `lake-manifest.json` pin Kraken (Lake builds the manifest's revision) at upstream `AeneasVerif/kraken` commit [`564d8fb1392e2393ed289a0e01733eded7eac349`](https://github.com/AeneasVerif/kraken/tree/564d8fb1392e2393ed289a0e01733eded7eac349), the merge of upstream pull request 354. The proofs use its x86-64 semantics (`Kraken.X64.OmniSemantics`) and parser (`Kraken.X64.Parser`), and the encoding replays its AT&T printer (`Kraken.X64.PrintATT`). This pin is independent of `../elf`'s. The project builds Kraken `564d8fb1`, whose own `lean-toolchain` is `nightly-2026-09-21`, with leanVM's Lean `v4.36.0` (`lean-toolchain`).

## Checks

From the repository's root:

```sh
(cd formal && ./check-all.sh stack_offsets_x64)          # all of the below, the axiom footprint and the kernel replay
(cd formal/stack_offsets_x64 && lake build)
formal/stack_offsets_x64/replay/replay-admission.sh --encoding
formal/stack_offsets_x64/replay/replay-body.sh
formal/stack_offsets_x64/replay/replay-div.sh
formal/stack_offsets_x64/replay/replay-allocator-encoding.sh
```

- `replay-admission.sh` writes `stockStubBytes` to a file and compares its SHA-256 with the digest of the linked stub, `a383fe100af5c52ec26dbe1efefa26aaef55111e026c76caad752aba6e43324e`, which `check-image.py` also checks in both linked images. With `--encoding` it runs `lake exe admission-encoding` (`cli/AdmissionEncodingReplay.lean`), which assembles the printed stub, selector and admission directives with GNU as and compares their bytes, boundaries and labels with the linked ones, with mutation controls.
- `replay-body.sh` runs `lake exe body-encoding` (`cli/BodyEncodingReplay.lean`), which does the same for the 116 body rows and compares the digest of the 452 reassembled bytes with that of the linked body, `45a6bf85a0084f53d2fbbab4f8696a84677c9c92221ba0ebef0a576751271061`, which `check-image.py` also checks in both linked images.
- `replay-div.sh` runs `lake exe div-encoding` (`cli/DivEncodingReplay.lean`), which assembles the three divide rows and compares each row's bytes with the linked bytes at its address, `48 f7 f6` at `0x400535` and `0x400802` and `f7 f6` at `0x40053e`, which `check-image.py` also checks in both linked images, with three mutation controls that each fail one check: `div %ecx` for `div %esi` and `div %esi` for `div %rsi` change the bytes, and the size three for `div %esi` changes only the row's size.
- `replay-allocator-encoding.sh` runs `lake exe allocator-encoding` (`cli/AllocatorEncodingReplay.lean`), which assembles the rows of `__rust_alloc`, `__rust_alloc_zeroed` and `memset` and compares each function's bytes, boundaries and labels with the linked ones, by the digests that `check-image.py` also checks in both linked images, with four mutation controls that each must fail the digest and change only their own row: the displacement of the load of `NEXT`, the arena bound `0x78000001`, the displacement of the GOT jump and the scale of `memset`'s qword store.
- All four need GNU binutils for x86-64. GNU as 2.42 passes them.

`check-all.sh` also checks that every `StackOffsetsX64` declaration depends on no axiom beyond Lean's three standard ones, names in that check each result that this README presents (whose axioms the root module `StackOffsetsX64.lean` also pins), so that a deleted or renamed result fails the gate, and replays every module of the project and of its Kraken closure through the kernel (`tools/kernel-replay.sh`).

The replay that builds the entry object, links the images with both linkers and runs them is outside the gate: [`replay/README.md`](replay/README.md).
