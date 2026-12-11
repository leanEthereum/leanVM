# stack_offsets_x64

Proofs, over Kraken's x86-64 semantics, about one linked x86-64 test program: a static non-PIE image that calls leanVM's `verifier::multilinear::stack_offsets` (`crates/verifier/src/multilinear.rs`) as rustc compiles it for `x86_64-unknown-none`. The image links the entry object `bare/entry.o`, which `replay/build.sh` builds from leanVM at `2f791a48b7c28a40bd72ae62c634f26eda3ae192` and checks by its SHA-256, with a hand-written entry stub (`replay/start-stack-table.S`), by the linker script `replay/strict.ld`. GNU ld 2.42 and LLD 18.1.3 give the same bytes in every range that the proofs model: the stub, its case records, the stack table, the body, the three divides, the panic paths and the two prefixes of the sort entry.

The proofs cover the stub from `_start` to the call of `stack_offsets`, the layout of the linked `stack_offsets` body as Kraken directives, the steps of the three linked divides of the allocator and the sort, the runs of its panic calls to the first `ud2` of the panic handler, and the run of the sort entry from `driftsort_main` through the divide of `drift::sort`. They state nothing about what `stack_offsets` computes. The project requires Kraken alone, not `Statement`, and states no end theorem of `Statement/Theorems.lean`. Its library is `StackOffsetsX64`: the stub in namespace `StackOffsetsX64.Admission`, the body in `StackOffsetsX64.Body`, the divides in `StackOffsetsX64.DivSteps`, the panic paths in `StackOffsetsX64.PanicPaths`, the sort entry in `StackOffsetsX64.SortEntry`. Each module's docstring says what it proves and how.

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
| `panicTextAt`, `panicCallTargets` | `PanicPaths` | the 13 rows of the four linked panic ranges are where `panicText` places them, and their four calls go to the linked targets |
| `panicNounwindFmtReachesUd2`, `panicBoundsCheckReachesUd2`, `capacityOverflowReachesUd2` | `PanicPaths` | from the entry of `panic_nounwind_fmt`, `panic_bounds_check` or `capacity_overflow`, when memory holds the 16, 32 or 32 bytes below RSP, the run reaches `0x400580`, the first `ud2` of `rust_begin_unwind`, before executing it, in the state that the theorem gives in full: 2, 4 or 4 eight-byte words stored below RSP, RSP and RBP lowered, and every other register, flag and byte of memory unchanged |
| `bodyBoundsCheckCallReachesUd2`, `bodyNounwindFmtCallReachesUd2` | `PanicPaths` | the same from the body's calls at `0x4002da` and `0x4002df`, when memory holds the 40 or 24 bytes below RSP |
| `bodyPanicTextAt` | `PanicPaths` | the placements of the body and of the panic rows hold together, in `bodyPanicText` |
| `sortEntryTextAt`, `sortEntryCallTargets`, `sortEntryBranchTargets` | `SortEntry` | the 26 rows of the prefix of `driftsort_main`, `0x4006e0` to `0x400744`, and the 15 rows of the prefix of `drift::sort`, `0x4007d0` to `0x400805`, are where `sortEntryText` places them; the call at `0x40073f` goes to `0x4007d0` and the `jae` at `0x400725` to `0x400753` |
| `driftsortMainEntersDriftSort` | `SortEntry` | from `driftsort_main` at `0x4006e0`, with RSI a length `n ≤ 512` and the 4144 bytes below RSP present, the run reaches `drift::sort` at `0x4007d0` on the stack scratch path, in `driftSortEntryState`: the four pushes, zero at the probe slot RSP - 4128, the push of RAX and the return address `0x400744` at RSP - 4144, with RDX the scratch at RSP - 4128, RCX 512, R8 whether `n < 65` and R9 the entry RDX |
| `driftSortRunsDivide` | `SortEntry` | from `0x4007d0`, with RSI a positive `n` and the 792 bytes below RSP present, the run reaches `0x400805` after the divide, in `driftSortAfterDivide`: RAX `2^62 / n`, RDX `2^62 % n`, the six pushes and three stores into the frame |
| `sortEntryRunsDivide` | `SortEntry` | the two runs composed: from `0x4006e0`, with `1 ≤ n ≤ 512` and the 4936 bytes below RSP present, the run reaches `0x400805` in `sortEntryAfterDivide` |

The divide lemmas are stated at instruction level: each takes any executable that holds, at the row's address, size-zero labels and then the row. They do not state that a run reaches a divide, or with which operands. For the divide of `drift::sort`, `sortEntryRunsDivide` does: the run from `driftsort_main` reaches it with RDX:RAX `2^62` and RSI the length. The sort entry theorems hold for each value of the status flags at their end, take a stack premise (`StackPresent`, every byte of the span down to the lowest store present), and assume no stack alignment, which Kraken does not check. The lengths for which the body calls `driftsort_main`, 21 to 96 in this fixture, lie in their range.

The premises are consistent, and the success branch is satisfiable: `stockEntrySatisfiable` and `stockEntryFileSatisfiable` give an entry state and a file that satisfy every premise of the entry theorems; `stockEntrySucceeds` gives, for that entry state and the selector `0`, a state `d` with `StockSetupDone stockEntryState 0x30 d` (the state in which a run reaches `0x400393` once its three host calls succeed) from which the admission run of `stockStubText` at `0x400393` reaches `stockFixtureEntry` for case 0; and `hostSetupCallSatisfiable` and `stockHostAtSatisfiable` show that no branch holds vacuously. The witnesses are synthetic: they are not the image that Linux loads.

## What the proofs assume

- **Kraken.** The proofs trust Kraken's `step1` and its instruction models: a theorem about the stub is a theorem about Kraken's model of its instructions. Kraken checks no page permissions. The stub's `syscall` rows are raw bytes, which Kraken's semantics do not execute (`Directive.interp` sends a nonempty byte array to `.unimplemented`). The modules write most directives in AT&T syntax (`⸨dir| ...⸩`), read by Kraken's parser: a reader who trusts that text trusts the parser, while the encoding replays check the parsed directives, not the text.
- **The bytes of each row.** `stockStubOfSlice` compares a file slice with `stockStubBytes` and returns the hand-written executable `stockStubText`: it does not decode the bytes. The body's rows, `bodyCode`, the divide rows, `divRows`, the panic rows, `panicCode`, and the sort entry rows, `sortEntryCode`, are bound to no bytes in Lean, and the `ud2` at `0x400580` is a raw byte row, which Kraken does not execute: the panic runs stop by reaching it. That the bytes encode the directives rests on the encoding replays (Checks, below), which print each directive with Kraken's AT&T printer, assemble it with GNU as and compare the result with the linked bytes: the printer and the assembler are trusted for that link. The replays do not assemble the printed text verbatim in four places: the two `cmpq` immediates of the admission guards go through `.set` names, so that GNU as keeps their 32-bit width; a `call` is written relative to the label after it (`call .Lafter_N+(d)`); the body's two multi-byte NOPs are written `.nops n`; and the zero data rows between the two sort entry prefixes are written `.byte`, and their bytes are not compared with the image.
- **The host calls.** `hostSetupStep` extends `step1` with one transition at each `syscall` row, for `mmap` and `mprotect` in the forms that the stub makes them (`HostSetupArgs`), and lets the call change memory and registers only as `HostSetupCall` allows. It is a premise, not a model of Linux. It leaves RCX, R11 and the status flags arbitrary after a call, and does not model `EEXIST`. Both make it weaker than Linux.
- **The entry state.** The entry theorems take the process entry stack (`argc` at RSP, `argv[1]` at RSP + 16, the selector byte) and `StockEntryImage`: the file holds the 11 case records and the 98-entry stack table and memory returns their bytes, and memory holds some 8 bytes, of any value, at the `selected_case` slot `0x405028`.
- **The linkers and the loader.** `replay/check-image.py` checks the linked images' segments and permissions outside Lean, and the digests of the stub, the body, the case selector, the admission bytes, the three divides, the four panic ranges, the two sort entry prefixes and the case records' words in both images. The proofs do not model the ELF loader.

## What is not proved

- What `stack_offsets` computes, its stack use, the ownership of the buffer it returns, and the code it calls: the allocator and the sort, beyond the step of each linked divide and the sort entry through the divide of `drift::sort`. That the body reaches `driftsort_main` with these arguments is not composed with the sort entry theorems. Of the panic paths, that a run of the body reaches its panic calls with the stack bytes present, and the `ud2` and what follows it.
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
formal/stack_offsets_x64/replay/replay-panic.sh
formal/stack_offsets_x64/replay/replay-sort-entry.sh
```

- `replay-admission.sh` writes `stockStubBytes` to a file and compares its SHA-256 with the digest of the linked stub, `a383fe100af5c52ec26dbe1efefa26aaef55111e026c76caad752aba6e43324e`, which `check-image.py` also checks in both linked images. With `--encoding` it runs `lake exe admission-encoding` (`cli/AdmissionEncodingReplay.lean`), which assembles the printed stub, selector and admission directives with GNU as and compares their bytes, boundaries and labels with the linked ones, with mutation controls.
- `replay-body.sh` runs `lake exe body-encoding` (`cli/BodyEncodingReplay.lean`), which does the same for the 116 body rows and compares the digest of the 452 reassembled bytes with that of the linked body, `45a6bf85a0084f53d2fbbab4f8696a84677c9c92221ba0ebef0a576751271061`, which `check-image.py` also checks in both linked images.
- `replay-div.sh` runs `lake exe div-encoding` (`cli/DivEncodingReplay.lean`), which assembles the three divide rows and compares each row's bytes with the linked bytes at its address, `48 f7 f6` at `0x400535` and `0x400802` and `f7 f6` at `0x40053e`, which `check-image.py` also checks in both linked images, with three mutation controls that each fail one check: `div %ecx` for `div %esi` and `div %esi` for `div %rsi` change the bytes, and the size three for `div %esi` changes only the row's size.
- `replay-panic.sh` runs `lake exe panic-encoding` (`cli/PanicEncodingReplay.lean`), which does as `body-encoding` does for the 13 panic rows, range by range, and compares each range's digest with that of the linked range (`replay/README.md`, "Linked byte ranges"), which `check-image.py` also checks in both linked images.
- `replay-sort-entry.sh` runs `lake exe sort-entry-encoding` (`cli/SortEntryEncodingReplay.lean`), which assembles `sortEntryText` and compares the digests of the reassembled prefixes, 100 bytes at `0x4006e0` and 53 at `0x4007d0`, with those of the linked prefixes, `5b06bdd6d443aeda0bf88336b88bb1cbf319589d81de8ab3210ff66d1e946cfa` and `1ec6375c8805ffb84a81baa579606736381096bd52002ca3a057471cebb94c48`, which `check-image.py` also checks in both linked images, with three mutation controls (the call's displacement plus one, `jb` for `jae`, and the displacement `0x48` for `0x4c` in the store of R8D).
- All five need GNU binutils for x86-64. GNU as 2.42 passes them.

`check-all.sh` also checks that every `StackOffsetsX64` declaration depends on no axiom beyond Lean's three standard ones, names in that check each result that this README presents (whose axioms the root module `StackOffsetsX64.lean` also pins), so that a deleted or renamed result fails the gate, and replays every module of the project and of its Kraken closure through the kernel (`tools/kernel-replay.sh`).

The replay that builds the entry object, links the images with both linkers and runs them is outside the gate: [`replay/README.md`](replay/README.md).
