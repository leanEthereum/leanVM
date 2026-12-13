# The native replay

The scripts here build the entry object of `stack_offsets_x64`, link it with the entry stubs, run the images and check their bytes against the Lean. The gate (`check-all.sh stack_offsets_x64`) runs only the eight Lean replays, `replay-admission.sh`, `replay-body.sh`, `replay-div.sh`, `replay-panic.sh`, `replay-sort-entry.sh`, `replay-allocator-encoding.sh`, `replay-stack-table.sh` and `replay-image-ranges.sh`, and `check-digests.py`, which checks that `check-image.py`, the Lean replays and the table in "Linked byte ranges" give the linked ranges the same digests (`../README.md`, Checks). The rest needs the pinned Rust toolchain and both linkers, and records evidence that the Lean proofs do not establish.

## Build and replay

Use x86-64 Linux with 4 KiB pages, where the fixed addresses of the arena and the stack are free. The scripts need Bash, Git, tar, GNU binutils and coreutils, LLD, Python 3.9 or later, rustup and elan. The recorded linker versions are GNU ld 2.42 and LLD 18.1.3.

From the repository's root:

```sh
scratch=$(mktemp -d)
rustup toolchain install 1.96.0 --profile minimal --component llvm-tools --target x86_64-unknown-none
formal/stack_offsets_x64/replay/replay.sh . "$scratch/replay"
```

The output directory must not exist. `build.sh`, with the same two arguments, builds the object alone. The checkout must contain leanVM commit [`2f791a48b7c28a40bd72ae62c634f26eda3ae192`](https://github.com/leanEthereum/leanVM/tree/2f791a48b7c28a40bd72ae62c634f26eda3ae192): the build takes the four crates it compiles (`keccak256`, `lean_xmss`, `lean_sphincs`, `verifier`) from that commit with `git archive`, so the checkout's branch and working tree do not matter. Set `STACK_OFFSETS_RUST_TOOLCHAIN` if rustup names the pinned compiler differently. `build.sh` checks the compiler's commit (`ac68faa20`) and the SHA-256 of `bare/entry.o`:

```text
b94c52c1c8bf779163caa782f0b23a05e49eb0269204b695f15b07a98f8b241d
```

`src/` holds the entry crate (`entry.rs`), its runtime, its memory routines and a bare standard-library facade. What guards the object is `build.sh`'s check of its SHA-256, not the sources: the object records neither the contents nor the paths of `src/`, so a change that leaves the compiled code alone, such as a comment, an added line or another source directory, gives the same object, and a change to the code fails the check. The build copies `src/` to `doc/asm_verification/experiments/E-X1-coverage/src` in its output directory. The `x1` names stay: the crate name `x1entry`, the metadata values `x1entry` and `x1stdfacade` and the `x1_` exports in `src/` reach the object's symbols, so renaming any of them changes its hash, and the `x1_vm` cfg that `src/` tests keeps the name of the build that this one reproduces. The build compiles for `x86_64-unknown-none` with target CPU `x86-64`, the target's default relocation model and fat LTO. The files in `src/` are under the MIT license in [`src/LICENSE-MIT`](src/LICENSE-MIT).

`replay.sh` writes into the output directory the ELF images, the section inventories, the relocations, the program headers and the disassembly of the entry stub, which GNU objdump writes. It reads sections with the pinned toolchain's `llvm-readobj` (`llvm-tools`), and `check-image.py` compares the instruction starts of GNU objdump with those of that toolchain's `llvm-objdump`.

## Input sections

Before linking, `check-input-sections.py` lists every allocated section of the entry object and of each of the eleven assembled stubs. For the object it checks the section families that `strict.ld` places. Each stub must have exactly `.text`, `.rodata`, an empty `.data` and `.bss`, with the expected ELF types and flags. `allocated-input-sections.tsv` records 268 sections for the object and four per stub, each with its output section and whether the linker's garbage collection may discard it. As a control, the replay adds an unreferenced allocated section, `.unexpected_alloc`, to a copy of the stock stub, and the check must reject it.

Both linkers discard that section when they link the changed stub directly with garbage collection. To check this after the replay, from the repository's root:

```sh
(
    set -eu
    fixture="$PWD/formal/stack_offsets_x64/replay"
    cd "$scratch/replay"
    for linker in ld.bfd ld.lld; do
        image="$linker-orphan-control.elf"
        "$linker" -static -no-pie --gc-sections --no-relax --orphan-handling=error \
            -T "$fixture/strict.ld" -o "$image" start-unexpected-alloc.o bare/entry.o
        sections=$(readelf -SW "$image")
        [[ $sections != *'.unexpected_alloc'* ]]
        timeout 10s "./$image" 8
    done
)
```

## The linked images

Each linker builds three static non-PIE images from the same object: the stock image, a small-stack image whose stub maps a 4 KiB stack, and an inspection image whose stub stops itself after protecting the guard page. Each has a read-only stack table and GOT, a non-executable stack, and a 4 KiB guard page directly below its writable stack, of 64 KiB in the stock and inspection images. `check-image.py` runs some checks in all three images and others in one of them.

In every image it checks:

- the ELF header and load segments: a little-endian x86-64 `ET_EXEC` image, one writable non-executable stack header, and no load segment that overlaps the stack or the arena. It rejects a header table that is malformed or a `PT_LOAD` whose file size exceeds its memory size, as Linux's `binfmt_elf` does.
- the stack table: the linked bytes are those of the file that `replay.sh` writes with `lake exe stack-table` (`cli/StackTable.lean`).
- five RIP-relative transfers through the GOT: the tail jump in `__rust_alloc_zeroed` reaches the image's `memset`, and two calls each in `drift::sort` and `stable::quicksort` reach its `memcpy`. The instructions and their targets lie in read-only executable pages, and both slots in read-only pages. The check takes the symbol addresses from `nm`.

In the stock image only, it checks:

- the load segments: no `PT_DYNAMIC` or `PT_INTERP` header, and no two load segments share a page.
- the stub: the ELF entry and `_start` are `0x4002f0`, one readable, executable, non-writable `PT_LOAD` maps `[0x4002f0, 0x40051b)` from file offset `0x2f0`, and those 555 bytes have the digest that `replay-admission.sh` checks for `stockStubBytes`.
- the admission instructions: the 16 instructions in `[0x4003d1, 0x400449)` have the bytes of `stockAdmissionRows`, their relative branches, data references and call reach the checked addresses, and they lie in a file-backed read-execute segment. The guard's table reference is the checked table, and `selected_case` lies in the writable zero-fill range.
- the case records: the pointer and length of each of the 11 records at `0x403000` are those of `stockCaseArguments`. The other two words of a record give the expected offsets and depth, which the stub compares after the call; the digest of all four words of every record is pinned below.
- the other ranges: the body `[0x400120, 0x4002e4)`, the case selector `[0x4003be, 0x4003d1)`, the admission bytes `[0x4003d1, 0x400449)`, the three divides at `0x400535`, `0x40053e` and `0x400802`, `memcpy` `[0x4005e0, 0x400632)`, `drift::sort` `[0x4007d0, 0x400f75)`, `stable::quicksort` `[0x400f80, 0x401b27)`, `__rust_alloc` `[0x400520, 0x400575)`, `__rust_alloc_zeroed` `[0x400590, 0x4005d8)` and `memset` `[0x400640, 0x40069e)`, the four panic ranges and the sort entry prefixes `[0x4006e0, 0x400744)` and `[0x4007d0, 0x400805)` lie in a file-backed read-execute segment, and the stack table `[0x4049f8, 0x404d08)`, all four words of the case records `[0x403000, 0x403160)` and the inputs and expected offsets of the cases 0 to 2 `[0x403d70, 0x403da0)` in a file-backed read-only one, at file offset `address - 0x400000`, and they and the case records' pointer and length words have the digests of the table in "Linked byte ranges", below. The case records and the small case data are the bytes that `StockSmallCaseRunImage` takes in the file, and `replay-image-ranges.sh` checks in the gate that `lake exe image-ranges` writes the pinned bytes. With the check of every image above, this pins the file that `replay.sh` writes, and `replay-stack-table.sh` checks in the gate that `lake exe stack-table` writes the pinned bytes. A change to the table in both the file and the image fails here.
- the calls of `memcpy`: `drift::sort` and `stable::quicksort` are at `0x4007d0` and `0x400f80` by their symbols, and the six bytes at each of their four calls of `memcpy`, at `0x400c10`, `0x400dd3`, `0x40140e` and `0x40179e`, are `call *disp(%rip)` (`ff 15`). Each call's end plus its displacement is `0x404d08`, and the eight-byte little-endian word that the read-only load segment maps there is `0x4005e0`, the start of the pinned `memcpy` range and the address of `memcpy`'s symbol. This check reads the slot at its decoded address, not at the symbol addresses from `nm`.
- the executable sections and the instruction starts: the only executable sections, and the only sections in the read-execute segment, are `.fixture` `[0x400120, 0x4002e4)` and `.text` `[0x4002f0, 0x40208c)`, at file offsets `0x120` and `0x2f0`, where `strict.ld` places them. The functions that hold the four calls, `drift::sort` `[0x4007d0, 0x400f75)` and `stable::quicksort` `[0x400f80, 0x401b27)`, are pinned by digest. With those bytes, three linear sweeps of the two sections in a copy of the image without symbols (`objcopy --strip-all`) decode the same instruction starts, and the four calls of `memcpy` above are among them: GNU objdump in its default (AMD64) mode, GNU objdump with `-M intel64`, and the pinned toolchain's `llvm-objdump`, each with `-z` so that runs of zero bytes are decoded too. This is not a claim about every control-flow path. Lean models and replays only the first 53 bytes of `drift::sort` (`driftSortCode`); the rest of the two functions is neither proved nor replayed in Lean. Only the starts are compared, not the operands.
- the image facts of a run for the cases 0 to 2 that the other checks do not give (`StockSmallCaseRunImage`): the symbols `result` and `selected_case` are at `0x405008` and `0x405028`, the 40 bytes `[0x405008, 0x405030)` lie in the zero-fill part of the writable segment, which Linux maps, and the GOT slot `0x404d10` and `NEXT` `0x405000` lie at file offsets `0x4d10` and `0x5000`, the offsets that `FileRanges.lean` names. Their values are checked by the GOT and cursor check below and by the digests.
- the allocator's GOT word and initial cursor: the six bytes at `0x4005cf`, the fixed address of the tail jump of `__rust_alloc_zeroed`, are `jmp *disp(%rip)` (`ff 25`), and `0x4005d5` plus the displacement is `0x404d10`; the eight-byte little-endian word that the read-only load segment maps at `0x404d10` is `0x400640`, the start of the pinned `memset` range and the address of `memset`'s symbol, which `rustAllocZeroedReachesMemsetOrReturnsNull` takes as a premise when the block fits; and `NEXT`, at `0x405000` by its symbol, has the file-backed initial word `0x20000000`, `HEAP_START` in `src/runtime.rs`. That is the loaded image's initial cursor, which meets the cursor bounds of the run theorems of `StackOffsetsX64.Allocator` and is the cursor of `allocatorPremisesSatisfiable`'s witness; the runs hold for any cursor within those bounds. This check reads the slot at its decoded address, not at the symbol addresses from `nm`.

The load segment, admission and case record checks of the stock image run under `--stock-admission`, which `replay.sh` passes. The check of the instruction starts runs the `llvm-objdump` that `--llvm-objdump` names; `replay.sh` passes the pinned toolchain's.

In the inspection image only, it runs the image on case 4 until the stub stops itself, and checks in `/proc/<pid>/maps` that the guard page `[0x10000000, 0x10001000)` is mapped inaccessible and the 64 KiB above it readable and writable, then resumes it, and the run must exit with status 0.

Each check has controls that change one value in a copy of the image, and each control must fail at the expected condition. In every image, the controls change the table entry for `n = 94` and each GOT slot. In the stock image, they change the range immediate, a branch displacement, a case pointer, a stub byte, a byte of the body, of the selector, of the admission bytes, of each divide, of each allocator function, of `memcpy`, of `drift::sort`, of `stable::quicksort`, of each panic range, of each sort entry prefix, of the stack table, of a case record's first two words, of its last two words and of the small case data, the read-execute segment's sizes, writable code, too few file-backed code bytes, overlapping load pages and a zero-fill range that ends before `selected_case`. Four more change one bit each of the GOT word at `0x404d10`, of the displacement of the jump at `0x4005cf`, which moves the decoded slot to `0x404d0f`, and of the initial word of `NEXT`, and cut the writable segment's file size so that `NEXT` lies in its zero-fill part; each must fail its own condition. Four more check the run image: the symbol `result` moved by eight bytes, the writable segment's file size grown so that the result buffer is file-backed, the read-only segment's file offset moved by one page, which moves the GOT slot's file offset, and the writable segment's file offset moved by one page, which moves the file offset of `NEXT`; each must fail its own condition. Five more check the calls of `memcpy`: one moves `memcpy`'s symbol and its GOT word together to `0x4005e1`, a change that the GOT check from `nm` accepts, and four flip one bit of the displacement of one call each; each must fail the check from the bytes. Four more check the instruction starts alone. In each, the bytes of the four calls stay, so the check from the bytes passes, and each also changes the pinned bytes of the sort, which the digest check rejects on its own. One changes the byte at `0x400c0e` from `0x89` to `0x81`, which makes the `mov %rbx,%rsi` at `0x400c0d` an `sbb` whose four-byte immediate covers the first call, and must fail because `0x400c10` is not among the starts. The other two replace the `mov %rbx,%rdi` at `0x400dd0` with `90 90 b8`, so that the processor decodes a `mov $imm32,%eax` at `0x400dd2` that covers the call at `0x400dd3`, and give the disassemblers a place to restart at the call. One adds a second `.text` section header that starts there, and must fail the check of the sections. The other moves the unused symbol `input0` there, and must fail because, without symbols, `0x400dd3` is not among the starts. The last replaces `4c 89 f7 48 89 de` at `0x401408` with `90 66 0f 80 00 00`: GNU objdump's AMD64 mode and `llvm-objdump` decode a `jo` with a 16-bit displacement there, and its Intel 64 mode, like Intel processors, one with a 32-bit displacement that covers the first bytes of the call at `0x40140e`; it must fail because the three sweeps differ. One more sets the table entry for `n = 95` to zero in both the expected table and the image: the comparison of the two passes, and the table's digest must reject it.

Both linked images have no relocations left.

## The runs

The stub selects a case by the ASCII offset of its argument from `0` (`:` selects case 10), maps the arena and the stack, checks that the stack window holds the budget and that the case's table entry fits in it, calls `stack_offsets` and checks the result. It aligns the stack pointer to 16 bytes before the call. After the call it checks the restored stack pointer, the six callee-saved general-purpose registers of the System V ABI, and the offsets, depth, length and capacity of the returned result. Each case runs in a fresh process.

- Eight inputs pass with both linkers, among them lengths 45, 54 and 94. The input `[0]` reaches the `bsr` with a zero source, and `[63]` the largest shift. The capacity equals the length in every case.
- An undersized stack (exit 42), the 97-element input over the budget (exit 43) and two lengths out of range (exit 44) are rejected.
- Eight `break_check` builds of the stub each change one value after the call returns, on the input of length 94: six clear the upper 32 bits of one saved register, one subtracts 8 from the restored stack pointer, one increments the capacity. Each must exit with status 1. A failed mapping call or a wrong offset, length or depth exits with status 2.

The runs record behavior on these inputs only. In Lean, `StackOffsetsX64.StockRun` proves the runs of the cases 0 to 2 (the inputs `[]`, `[0]` and `[63]`) from `_start` through the checks of the stack pointer, the saved registers, the capacity, the length and the depth, up to the comparison of the offsets (`repz cmpsq`), with equal offsets as its operands. It does not prove their exit status, which the comparison decides and Kraken does not model.

## The entry ABI of `stack_offsets`

Both images enter `stack_offsets` ([`multilinear.rs`](https://github.com/leanEthereum/leanVM/blob/2f791a48b7c28a40bd72ae62c634f26eda3ae192/crates/verifier/src/multilinear.rs), function `stack_offsets`) at `0x400120`. In the pinned build's disassembly, RDI points to 32 writable bytes for the result, RSI to the slice's 64-bit elements, and RDX holds their count: this build returns the 32-byte `(Vec<u64>, usize)` through a pointer in RDI. Nothing in the Lean states it. Before the call the stub sets RSP to `0x10011000`, a multiple of 16, and the call at `0x400444` (`e8 d7 fc ff ff`) leaves the return address `0x400449` at the entry RSP, `0x10010ff8`.

On return the result holds four 8-byte fields: the `Vec`'s capacity, data pointer and length, then the base-2 logarithm, rounded up, of the total block size. The code writes the input count to both the capacity and the length. The empty input gives capacity and length zero, data pointer `0x8` and depth zero, without reading the input. These offsets are those of the pinned build.

The body's six calls are `e8 rel32`. In `entry.o` each displacement has an `R_X86_64_PLT32` relocation with addend `-4`.

| call offset from entry | linked site | linked bytes | linked callee |
| --- | --- | --- | --- |
| `0x2b` | `0x40014b` | `e8 d0 03 00 00` | `__rust_alloc` at `0x400520` |
| `0xfe` | `0x40021e` | `e8 6d 03 00 00` | `__rust_alloc_zeroed` at `0x400590` |
| `0x198` | `0x4002b8` | `e8 03 1d 00 00` | `insertion_sort_shift_left` at `0x401fc0` |
| `0x1ad` | `0x4002cd` | `e8 0e 04 00 00` | `driftsort_main` at `0x4006e0` |
| `0x1ba` | `0x4002da` | `e8 da 03 00 00` | `panic_bounds_check` at `0x4006b9` |
| `0x1bf` | `0x4002df` | `e8 ec 03 00 00` | `panic_nounwind_fmt` at `0x4006d0` |

Elsewhere the object's code uses `R_X86_64_PC32` for references such as `NEXT` and `R_X86_64_GOTPCREL` for the indirect transfers to the memory routines. The `.data.rel.ro*` sections hold `R_X86_64_64` pointers.

At offset `0x149` the bytes `48 0f bd ca` encode the 64-bit `bsr rcx, rdx`. The instructions before it set RCX to `0x7f` and RDX to `total - 1` when the total is positive, and the empty input skips the scan. The input `[0]` reaches a zero source, where the result depends on `bsr` keeping its destination. The `xor` after the scan reads RCX and not the flags.

To list these facts from a replay's output:

```sh
readelf -rW "$scratch/replay/bare/entry.o"
for linker in ld.bfd ld.lld; do
    image="$scratch/replay/$linker.elf"
    objdump -dwC -Mintel --disassemble=_start "$image"
    objdump -dwC -Mintel -j .fixture "$image"
    readelf -rW "$image"
done
```

## The verifier's calls of `stack_offsets`

The verifier calls `stack_offsets` once for its layout and once for each of the three bus sides, with block sizes that the proof announces. Its parser reads one row count per table ([`lib.rs`](https://github.com/leanEthereum/leanVM/blob/2f791a48b7c28a40bd72ae62c634f26eda3ae192/crates/verifier/src/lib.rs), function `walk`, the announced sizes). The counts set the blocks' heights, and the tables fix their number. The layout stacks 94 of 158 columns, leaving out 25 Keccak inputs, 25 outputs and 14 columns that ride spare slots ([`layout.rs`](https://github.com/leanEthereum/leanVM/blob/2f791a48b7c28a40bd72ae62c634f26eda3ae192/crates/verifier/src/layout.rs), functions `column_kappas`, `stacked_blocks` and `stack`). The push and pull sides each stack 51 table blocks and three framework blocks, 54 in all, and the count side 45 table blocks ([`layout.rs`](https://github.com/leanEthereum/leanVM/blob/2f791a48b7c28a40bd72ae62c634f26eda3ae192/crates/verifier/src/layout.rs), function `table_bus_blocks`; [`bus.rs`](https://github.com/leanEthereum/leanVM/blob/2f791a48b7c28a40bd72ae62c634f26eda3ae192/crates/verifier/src/bus.rs), function `verify_bus_balance`).

The checks of the announced sizes bound the memory, the bytecode less `BUS_BITS`, and the tables' exponents by 30 ([`layout.rs`](https://github.com/leanEthereum/leanVM/blob/2f791a48b7c28a40bd72ae62c634f26eda3ae192/crates/verifier/src/layout.rs): the constants `MAX_TABLE_LOG`, `MAX_LOG_MEMORY` and `MAX_LOG_BYTECODE`, and the size check of `build_layout`). Only the `q_keccak` block adds six slot bits, for 50 slots ([`keccak.rs`](https://github.com/leanEthereum/leanVM/blob/2f791a48b7c28a40bd72ae62c634f26eda3ae192/crates/verifier/src/keccak.rs), `KeccakShape::slot_bits`). The totals are therefore at most `2^36 + 93 × 2^30` for the layout and `54 × 2^30` for a bus side: every exponent is below 64 and every sum fits in `u64`. Every caller passes at least 45 blocks of size at least one, so its total exceeds one.

The test `stack_offsets_fit_at_size_limits` ([`layout.rs`](https://github.com/leanEthereum/leanVM/blob/2f791a48b7c28a40bd72ae62c634f26eda3ae192/crates/verifier/src/layout.rs), module `tests`) builds the blocks at the largest sizes with the verifier's own builders, and checks that every caller passes at least two blocks, that every exponent is below 64 and that the sum fits in `u64`:

```sh
cargo test --locked -p verifier --release stack_offsets_fit_at_size_limits
```

## Panic paths

GNU ld and LLD give the same bytes and addresses at the sites below. To disassemble both stock images:

```sh
for linker in ld.bfd ld.lld; do
    objdump -dwC -Mintel "$scratch/replay/$linker.elf" > "$scratch/replay/$linker-panic-disassembly.txt"
done
```

In `stack_offsets`, the branches after the null checks of `__rust_alloc` (at `0x400153`) and `__rust_alloc_zeroed` (at `0x400226`) both go to the call of `panic_nounwind_fmt` at `0x4002df`, without preparing its arguments. A failed bounds check calls `panic_bounds_check` at `0x4002da`.

Each linked panic wrapper starts with `55 48 89 e5` (`push rbp`, `mov rbp,rsp`), then a direct `call`. Its only data accesses before the trap are stack writes.

| wrapper | call address | call bytes | callee |
| --- | --- | --- | --- |
| `capacity_overflow` | `0x4006a4` | `e8 27 00 00 00` | `panic_nounwind_fmt` at `0x4006d0` |
| `slice_index_fail` | `0x4006b4` | `e8 17 00 00 00` | `panic_nounwind_fmt` at `0x4006d0` |
| `panic_bounds_check` | `0x4006bd` | `e8 0e 00 00 00` | `panic_nounwind_fmt` at `0x4006d0` |
| `panic_nounwind_fmt` | `0x4006d4` | `e8 a7 fe ff ff` | `rust_begin_unwind` at `0x400580` |

Measured from the caller's RSP just before its panic call, a direct call of `panic_nounwind_fmt` writes 24 bytes in three 8-byte writes: the caller's return address, the wrapper's RBP and the return address of its call of `rust_begin_unwind`. A call through one of the other three wrappers adds one RBP and one return address, 40 bytes in five writes. A bound for a whole run adds the caller's frame and its earlier stack use.

The handler's bytes are `0f 0b 0f 0b`. With writable stack for the calls and pushes, a panic reaches the first `ud2` before any access through the unprepared arguments.

The image installs no SIGILL handler, and Linux v6.6 resets caught dispositions on `exec` ([`fs/exec.c`](https://github.com/torvalds/linux/blob/v6.6/fs/exec.c): `begin_new_exec` calls `flush_signal_handlers`, in [`kernel/signal.c`](https://github.com/torvalds/linux/blob/v6.6/kernel/signal.c)). A `ud2` in user mode enters the invalid-opcode handler, which forces a SIGILL ([`arch/x86/kernel/traps.c`](https://github.com/torvalds/linux/blob/v6.6/arch/x86/kernel/traps.c): `exc_invalid_op` calls `handle_invalid_op`, which calls `do_error_trap` with `SIGILL`, and `do_trap` forces it with `force_sig_fault`). A forced signal restores the default disposition when SIGILL was ignored or blocked, and clears its mask bit. The default action terminates the untraced process, and this path adds no signal frame to its stack ([`kernel/signal.c`](https://github.com/torvalds/linux/blob/v6.6/kernel/signal.c): `force_sig_info_to_task` for the forced delivery, and the `fatal` path of `get_signal`, which ends in `do_group_exit`, for the default action).

`PanicPaths.lean` proves, over Kraken, that the runs from the body's calls at `0x4002da` and `0x4002df` and from the entries of `capacity_overflow`, `panic_bounds_check` and `panic_nounwind_fmt` reach `0x400580`, the address of the first `ud2`, before executing it, when memory holds the bytes these writes cover. Each theorem gives the modeled state there in full: the return addresses and saved RBP values above stored below the starting RSP, RSP and RBP lowered, and every other register, flag and byte of memory unchanged. It states that final state, not the order of the writes along the run. `BodyCalls.lean` proves the same from the null checks after the allocators' returns, at `0x400150` and `0x400223` with RAX zero, through the branches at `0x400153` and `0x400226`. Not proved: that the other callers reach their panic calls with those bytes present, and that the `ud2` at `0x401aed` in `stable::quicksort`, reached by the conditional branches at `0x4011f5` and `0x401575`, is unreachable. The evidence here is the disassembly and the cited kernel source.

## The allocator

`replay-allocator.sh` links a dedicated image with each linker from the object of the build above:

```sh
formal/stack_offsets_x64/replay/replay-allocator.sh "$scratch/replay/bare/entry.o" "$scratch/allocator-replay"
```

It checks the object's hash. `allocator.ld` exposes the allocator's entries and its cursor `NEXT` by section address, and the script checks each alias against its symbol. It checks that the RIP-relative jump in the zeroed allocator reads a read-only slot that holds the linked `memset`. The kernel loads the image as usual, and the stub (`start-allocator.S`) maps the arena at the address that the runtime expects.

The contracts that the replay tests assume one thread and exclusive access to `NEXT` and to the free range `[NEXT, 0x78000000)`. `NEXT` starts at `0x20000000` and stays in the arena. Live blocks are disjoint and lie below `NEXT`. For a positive size `k` and alignment 8, `p` is `NEXT` rounded up to 8, and `q = p + k` must not wrap.

- `__rust_alloc` with alignment 8: if `q ≤ 0x78000000`, it returns `p`, sets `NEXT` to `q` and leaves the bytes of `[p, q)` unchanged. Otherwise it returns null and changes neither memory nor `NEXT`.
- `__rust_alloc_zeroed`, size in RDI, alignment 8: on success it sets `NEXT` and tail-calls `memset(p, 0, k)`, so it returns `p` with `[p, q)` zeroed. On exhaustion as above.
- `memset`: for a positive count and a writable destination that does not wrap, it fills the range with the value's low byte and returns the destination. A count of zero writes nothing.

Both linkers pass the alias and slot checks, an aligned allocation, word and byte zeroing, a direct `memset`, and the exact-fit and exhaustion cases. A direct seven-byte zeroed request runs the byte loop. Each case starts with no live block, sets `NEXT` directly and checks the bytes next to each write.

`__rust_alloc` takes alignment 8 because `stack_offsets` passes 8 in RSI. In the linked helper, a zero upper half of `NEXT` selects `div esi`, and every allowed cursor meets that condition. The divisor comes from ESI, which is zero for an alignment of `2^32`: a separate process calls the helper with that alignment, outside the contract, and receives SIGFPE.

These are tests of the linked code. In Lean, `StackOffsetsX64.Allocator` proves the runs that the project README lists, and `StackOffsetsX64.AllocatorContracts` the run of `__rust_alloc_zeroed` through `memset` for a request of `8 count` bytes, with its exact-fit and exhaustion branches, and `StackOffsetsX64.BodyCalls` the body's calls of `__rust_alloc` at `0x40014b` and `__rust_alloc_zeroed` at `0x40021e` composed with those runs, and `StackOffsetsX64.Singleton` the body's run for the input `[k]` of one entry, `k < 64`, through both calls, and for the empty input, which calls neither, from the entry under explicit premises on memory. Not proved there: who owns a returned block, which needs the runtime's invariant that no live object lies at or above the cursor; `memset`'s byte path; and that the body reaches its calls in states that meet their premises for two or more entries. The stock image cannot exhaust its arena, so no native run reaches the body's exhaustion branches; this replay exercises exhaustion in each allocator function alone.

## The sort's stack path

After `replay.sh`, from the repository's root:

```sh
python3 -I formal/stack_offsets_x64/replay/check-sort-path.py "$scratch/replay"
```

It checks the object's hash, pins the instruction prefixes in the object and both images, and resolves the call on the stack path to the linked `drift::sort`. The table holds stack requirements within the 16 KiB budget for the lengths 0 to 96 exactly.

Take a valid entry of `driftsort_main` with RSI a length `n` from 21 to 96 and a writable stack. Its prefix computes `max(min(n, 1_000_000), n - floor(n/2)) = n`. The compare at offset `0x3e` and the unsigned branch at `0x45` test whether the request is at least 513 elements, so these lengths use the 512-element stack scratch and reach the call at offset `0x5f` without the heap branch. The call passes `n` in RSI. In `drift::sort` the prefix up to offset `0x32` has no branch or call, sets `RDX:RAX` to `2^62`, leaves RSI unchanged and runs `48 f7 f6` (`div rsi`): the divisor is nonzero and the quotient fits in 64 bits. This paragraph reads the pinned prefixes: the check does not evaluate them. It prints:

```text
Entry object hash and prefixes match. The table admits the lengths 0 through 96.
ld.bfd.elf: stack-path call to 0x4007d0, DIV RSI at 0x400802 (48 f7 f6)
ld.lld.elf: stack-path call to 0x4007d0, DIV RSI at 0x400802 (48 f7 f6)
```

`StackOffsetsX64.SortEntry` proves the run of these two prefixes over Kraken for a length from 1 to 512 (`sortEntryRunsDivide`), from the rows that `replay-sort-entry.sh` checks against the prefixes' digests below. Not proved: a contract of the sort, and any proof about its linked code after the divide or on the heap branch.

## Linked byte ranges

The Lean modules model these ranges of the stock images, all but `memcpy`, whose digest pins the callee of the sort's calls through the GOT, and the whole of `drift::sort` and `stable::quicksort`, which hold those calls. These three are checked by their digests only: no Lean module models them as a whole and no Lean replay compares them. Each has the same bytes in the GNU ld and LLD images: `check-image.py` checks each digest below in both, in every run of `replay.sh`, and `check-digests.py`, in the gate, checks that this table, `check-image.py` and the Lean replays agree.

| range (virtual address) | file offset | bytes | SHA-256 | Lean |
| --- | --- | --- | --- | --- |
| `[0x400120, 0x4002e4)`, the body of `stack_offsets` | `0x120` | 452 | `45a6bf85a0084f53d2fbbab4f8696a84677c9c92221ba0ebef0a576751271061` | `bodyCode` |
| `[0x4002f0, 0x40051b)`, the stub | `0x2f0` | 555 | `a383fe100af5c52ec26dbe1efefa26aaef55111e026c76caad752aba6e43324e` | `stockStubBytes` |
| `[0x4003be, 0x4003d1)`, the case selector | `0x3be` | 19 | `e647c4082719d228a96739153347a36eef9327362d9622b06e087e55be91418b` | `selectCaseLea` to `selectCaseLength` |
| `[0x4003d1, 0x400449)`, the admission guards and call setup | `0x3d1` | 120 | `91a8347d0d94e2faa16fd54d31962bdb0df82e5932c31883793e4005b113dea4` | `stockAdmissionBytes` |
| `[0x400520, 0x400575)`, `__rust_alloc` | `0x520` | 85 | `dc309fbd3373068c31eb9a30a2bebeab4abfa86a03c261c77b4fb642aa9a0fe8` | `rustAllocCode` |
| `[0x400535, 0x400538)`, `div rsi` in `__rust_alloc`, `48 f7 f6` | `0x535` | 3 | `e302eb3009bf66c7e4c4d1f8a7b84b827ffb281381a44f8e87cacd6f8a2f67a3` | `divRows` |
| `[0x40053e, 0x400540)`, `div esi` in `__rust_alloc`, `f7 f6` | `0x53e` | 2 | `f58d65f32161f59fadd3b2d2b8e93b22c4b45fe740be54047754ec134a449d5a` | `divRows` |
| `[0x400580, 0x400582)`, the first `ud2` of `rust_begin_unwind` | `0x580` | 2 | `54468dbf4fa476a33fda462613e3906e78c91c71147953fd83a2a92b2fcc2e32` | `panicCode` |
| `[0x400590, 0x4005d8)`, `__rust_alloc_zeroed` | `0x590` | 72 | `fffa51b996e64b84f50506b28cdf1249c5690f6509e5cbb4c6b501f32892f39e` | `rustAllocZeroedCode` |
| `[0x4005e0, 0x400632)`, `memcpy`, which the sort calls through the GOT | `0x5e0` | 82 | `9ef211901226fb82c3fc38513cc6f5a8c19233b5dc42c1cd6bd66d094c50e708` |  |
| `[0x400640, 0x40069e)`, `memset` | `0x640` | 94 | `703be714605af6c304f59d9124ceaf62968ccffbc6432ecb0aed07ae2cb812b7` | `memsetCode` |
| `[0x4006a0, 0x4006a9)`, `capacity_overflow` | `0x6a0` | 9 | `7a0d1cdf254f021b81a6392ccfdeac111314abdcacc010589398b642f5955d22` | `panicCode` |
| `[0x4006b0, 0x4006c2)`, `slice_index_fail` and `panic_bounds_check` | `0x6b0` | 18 | `24cc60f22e9d1ac85b13d6e6ab1c9db535fbf6cb894bf214664c6e8cbb667e82` | `panicCode` |
| `[0x4006d0, 0x4006d9)`, `panic_nounwind_fmt` | `0x6d0` | 9 | `18cd367778b8636fc83bf0471b48089a140d23f8e8cf1fc734f1666e15dfa880` | `panicCode` |
| `[0x4006e0, 0x400744)`, the prefix of `driftsort_main` through its call | `0x6e0` | 100 | `5b06bdd6d443aeda0bf88336b88bb1cbf319589d81de8ab3210ff66d1e946cfa` | `driftsortMainCode` |
| `[0x4007d0, 0x400805)`, the prefix of `drift::sort` through its divide | `0x7d0` | 53 | `1ec6375c8805ffb84a81baa579606736381096bd52002ca3a057471cebb94c48` | `driftSortCode` |
| `[0x400802, 0x400805)`, `div rsi` in `drift::sort`, `48 f7 f6` | `0x802` | 3 | `e302eb3009bf66c7e4c4d1f8a7b84b827ffb281381a44f8e87cacd6f8a2f67a3` | `divRows` |
| `[0x4007d0, 0x400f75)`, `drift::sort`, which holds two of the calls of `memcpy` | `0x7d0` | 1957 | `4c6e1def672a75555200bd0757487aba8e294cf92ea1fd0b3583eb4c1c79b844` |  |
| `[0x400f80, 0x401b27)`, `stable::quicksort`, which holds the other two | `0xf80` | 2983 | `520822c63d789afbc7b02949622108a7bf889b3a20136c81e4072c35619286a8` |  |
| `[0x4049f8, 0x404d08)`, the stack table | `0x49f8` | 784 | `84962f5710553c748f91612a0835d22b9f446ad95d435efab22cd4eb6cc73037` | `stockTableBytes` |
| `[0x403000, 0x403160)`, the eleven case records, all four words of each | `0x3000` | 352 | `f06ebfaca872a1ca3e1591c07c0751992322cd0bab7e7301b14e852280e39b9b` | `stockCaseRecordBytes` |
| `[0x403d70, 0x403da0)`, the inputs and expected offsets of the cases 0 to 2 | `0x3d70` | 48 | `85c2737b2238cbcfae6166e905e26af2fcf9c2096f8cff01b8461f49d082a5a3` | `stockSmallCaseBytes` |

To compute a digest by hand, give its offset and length:

```sh
for linker in ld.bfd ld.lld; do
    dd if="$scratch/replay/$linker.elf" bs=1 skip=$((0x3d1)) count=120 status=none | sha256sum
done
```

The first 16 bytes of each of the 11 case records, at file offset `0x3000 + 32 i`, hold the pointer and length of `stockCaseArguments`. Their 176 bytes, concatenated, have the SHA-256 `4a6d830b92de6037d8444e1a16c094ab907a77d487df90aa63c975edf874e49b`:

```sh
for linker in ld.bfd ld.lld; do
    for index in $(seq 0 10); do
        dd if="$scratch/replay/$linker.elf" bs=1 skip=$((0x3000 + 32 * index)) count=16 status=none
    done | sha256sum
done
```

`strict.ld` places the body's input section in the output section `.fixture`, at address `0x400120`, file offset `0x120` and size `0x1c4` in both images. The section `.text._ZN8verifier11multilinear13stack_offsets17h895bb5299dc153eeE` of `entry.o` has the same size. Its bytes differ from the linked body only in the four-byte fields of its six `R_X86_64_PLT32` relocations, the six call displacements:

```sh
section=.text._ZN8verifier11multilinear13stack_offsets17h895bb5299dc153eeE
objcopy -O binary --only-section="$section" "$scratch/replay/bare/entry.o" object.bin
dd if="$scratch/replay/ld.bfd.elf" bs=1 skip=$((0x120)) count=452 status=none > linked.bin
cmp -l object.bin linked.bin
readelf -rW "$scratch/replay/bare/entry.o" | grep -A8 -F "rela$section'"
```
