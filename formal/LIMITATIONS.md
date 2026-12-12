# Limitations

What the end statements (`Statement/Theorems.lean`) do not prove.

## The two key assumptions

1. **Keccak-f[1600] behaves like a random permutation.** The security bounds are proved with an ideal random permutation in its place. For leanVM this is the Fiat-Shamir heuristic.
2. **Recursion composes.** The guest's theorems cover one aggregation step. A node verifies its children with the real Keccak, so the whole tree follows from assumption 1 at every level, not from a theorem.

## The rest

- Classical adversaries only, no quantum security.
- leanXMSS's theorem is about the specification's key, one tree over all `2^32` one-time keys. A pruned key (a range of leaf indices, the subtrees outside it replaced by random surrogate nodes) is not the statement's scheme.
- Each signature scheme's unforgeability game has one key (`Statement/SufCma.lean`, `forgeryGame`). Several keys of one seed, as pruned leanXMSS keys allow, are not covered.
- Correctness is not proved for leanXMSS or leanSPHINCS: no end statement says that an honest signature verifies.
- leanSPHINCS's end statement covers a key's first 340,000 signatures (`Sphincs.signatureLimit`), and nothing counts them: past the limit the signer keeps signing and the theorem says nothing.
- A statement's digest binds the statement only up to a Keccak-256 collision.
- The Rust verifier and prover are tested against the Lean, not proved equal to it.
- Guest completeness is proved only within the deployed capacities (16 children, `2^16` claims, 2048 leanXMSS and 512 leanSPHINCS signatures).
- Completeness assumes the node's witness: not proved that an honest prover can always build the batching hints, nor that `AggregateProof::verify` accepts an honest root.
- Knowledge soundness extracts some valid execution, not necessarily the committed one.
- The machine-code proofs (`elf`, `lean_sig_asm`) cover the leanSPHINCS verifier on x86-64 and AArch64 as the pinned build compiles it (`lean_sig_asm/rustc/build.sh`: no `std`, SSE and NEON off), not as a workspace build with `target-cpu=native` does, and not the leanXMSS or leanVM verifiers. They rest on what [`lean_sig_asm/TCB.md`](lean_sig_asm/TCB.md) lists as checked or trusted, not proved: Kraken's instruction semantics and parsers, the assembler, the linker and the loader among them.
- `stack_offsets_x64` proves, for one x86-64 test image, under the host-call premise (`hostSetupStep`: the stub's `mmap` and `mprotect` calls change memory and registers only as `HostSetupCall` allows), the process entry stack (`argc`, `argv[1]`, the selector byte), `StockEntryImage` (the case records and the stack table in memory) and the stub's bytes in the file, that every run of its entry stub reaches the stub's `fail` label address, reaches the rejection address for the selected input's length, or reaches `stack_offsets` with RDI `0x405008`, RSI the input pointer, RDX its length and RSP `0x10010ff8` holding the return address; that `stack_offsets` takes its result's address in RDI is read from the pinned build's disassembly, and the direction flag and the result buffer's size and writability are not stated. The stack table that the stub's budget check reads holds test values, not stack bounds derived from the code. It also lays out the linked `stack_offsets` body as Kraken directives, gives the steps of three linked divides of the allocator and the sort for any executable that places them, proves that the body's two panic calls reach the panic handler's first `ud2` when memory holds the stack bytes they write, and lays out the linked `__rust_alloc`, `__rust_alloc_zeroed` and `memset` with their straight-line runs under explicit premises on the state; it states no end theorem about what `stack_offsets` or the whole program computes. The host-call premise is not a model of Linux, and the loader and page permissions are not modeled. Kraken's instruction semantics, parser and AT&T printer, GNU as (which ties the directives to the linked bytes) and the linkers are trusted ([`stack_offsets_x64/README.md`](stack_offsets_x64/README.md)).
- The kernel checks each declaration once, when the build adds it. `lean.yml`'s nightly and manual runs replay every project's compiled modules through the kernel (`tools/kernel-replay.sh`); pull requests and pushes to `main` replay only `stack_offsets_x64`'s, when its job runs, and `check-all.sh` only `elf`'s, `lean_sig_asm`'s and `stack_offsets_x64`'s. The scans (`formal/tools`) forbid the ways to skip that check they can see in the source, but a metaprogram that builds an option name from pieces is out of their reach until the next nightly run.
