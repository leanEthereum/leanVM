# stack_offsets_x64

Proofs, over Kraken's x86-64 semantics, about one linked x86-64 test program: a static non-PIE image that calls leanVM's `verifier::multilinear::stack_offsets` (`crates/verifier/src/multilinear.rs`) as rustc compiles it for `x86_64-unknown-none`. The image links the entry object `bare/entry.o`, which `replay/build.sh` builds from leanVM at `2f791a48b7c28a40bd72ae62c634f26eda3ae192` and checks by its SHA-256, with a hand-written entry stub (`replay/start-stack-table.S`), by the linker script `replay/strict.ld`. GNU ld 2.42 and LLD 18.1.3 give the same bytes in the stub, its case records, the stack table and the body.

The proofs cover the layout of the linked `stack_offsets` body as Kraken directives. They state nothing about what `stack_offsets` computes. The project requires Kraken alone, not `Statement`, and states no end theorem of `Statement/Theorems.lean`. Its library is `StackOffsetsX64`, the body in namespace `StackOffsetsX64.Body`. Each module's docstring says what it proves and how.

## What is proved

| theorem | module | states |
| --- | --- | --- |
| `bodyTextAt`, `bodyStep` | `Body` | the 116 rows of the linked body, `0x400120` to `0x4002e4`, are where `bodyText` places them, and a step at a row's address is that row's step |
| `bodyBranchTargets`, `bodyCallTargets` | `Body` | the body's 15 jumps and 6 calls go to the linked targets |
| `bodyBsrNonzero`, `bodyBsrZero` | `Body` | the step of the body's `bsr %rdx,%rcx`, for a nonzero and for a zero source |

## What the proofs assume

- **Kraken.** The proofs trust Kraken's `step1` and its instruction models: a theorem about the body is a theorem about Kraken's model of its instructions. Kraken checks no page permissions. The module writes the directives in AT&T syntax (`⸨dir| ...⸩`), read by Kraken's parser: a reader who trusts that text trusts the parser, while the encoding replay checks the parsed directives, not the text.
- **The bytes of each row.** The body's rows, `bodyCode`, are bound to no bytes in Lean. That the bytes encode the directives rests on the encoding replay (Checks, below), which prints each directive with Kraken's AT&T printer, assembles it with GNU as and compares the result with the linked bytes: the printer and the assembler are trusted for that link. The replay does not assemble the printed text verbatim in two places: a `call` is written relative to the label after it (`call .Lafter_N+(d)`), and the body's two multi-byte NOPs are written `.nops n`.
- **The linkers and the loader.** `replay/check-image.py` checks the linked images' segments and permissions outside Lean, and the digests of the stub, the body, the case selector, the admission bytes and the case records' words in both images. The proofs do not model the ELF loader.

## What is not proved

- What `stack_offsets` computes, its stack use, the ownership of the buffer it returns, and the code it calls: the allocator, the sort and the panic paths.
- Read, write and execute access to any byte.

## Kraken

`lakefile.toml` and `lake-manifest.json` pin Kraken (Lake builds the manifest's revision) at upstream `AeneasVerif/kraken` commit [`a5c26c42d5f6e08c8f99493544e09736f1017c5d`](https://github.com/AeneasVerif/kraken/tree/a5c26c42d5f6e08c8f99493544e09736f1017c5d), the merge of upstream pull request 309. The proofs use its x86-64 semantics (`Kraken.X64.OmniSemantics`) and parser (`Kraken.X64.Parser`), and the encoding replay its AT&T printer (`Kraken.X64.PrintATT`). This pin is independent of `../elf`'s. The project builds Kraken `a5c26c42`, whose own `lean-toolchain` is `nightly-2026-09-21`, with leanVM's Lean `v4.36.0` (`lean-toolchain`).

## Checks

From the repository's root:

```sh
(cd formal && ./check-all.sh stack_offsets_x64)          # all of the below, the axiom footprint and the kernel replay
(cd formal/stack_offsets_x64 && lake build)
formal/stack_offsets_x64/replay/replay-body.sh
formal/stack_offsets_x64/replay/replay-stack-table.sh
```

- `replay-body.sh` runs `lake exe body-encoding` (`cli/BodyEncodingReplay.lean`), which assembles the printed body rows with GNU as and compares their bytes, boundaries and labels with the linked ones, with mutation controls, and compares the digest of the 452 reassembled bytes with that of the linked body, `45a6bf85a0084f53d2fbbab4f8696a84677c9c92221ba0ebef0a576751271061`, which `check-image.py` also checks in both linked images.
- It needs GNU binutils for x86-64. GNU as 2.42 passes it.
- `replay-stack-table.sh` runs `lake exe stack-table` (`cli/StackTable.lean`) and compares the SHA-256 of the 784 bytes it writes with the pinned digest of the stack table, `84962f5710553c748f91612a0835d22b9f446ad95d435efab22cd4eb6cc73037`, which `check-image.py` checks in both linked images (`replay/README.md`, "Linked byte ranges"). A change to `stackRequired` fails here, and a change to the table in both the writer's output and the linked image fails `check-image.py`. As a control, the entry for `n = 95` set to zero in a copy of the output must fail the comparison.

`check-all.sh` also checks that every `StackOffsetsX64` declaration depends on no axiom beyond Lean's three standard ones, names in that check each result that this README presents (whose axioms the root module `StackOffsetsX64.lean` also pins), so that a deleted or renamed result fails the gate, and replays every module of the project and of its Kraken closure through the kernel (`tools/kernel-replay.sh`).

The replay that builds the entry object, links the images with both linkers and runs them is outside the gate: [`replay/README.md`](replay/README.md).
