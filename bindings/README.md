# Bindings

leanXMSS and leanSPHINCS signatures, the leanPCS polynomial commitment, their aggregation with data-availability (DA) blobs, and the consensus VRF tree, for Python, Node.js, Java, .NET, Go, Zig and Nim.

An aggregate's bytes are the proof only: send its claims (public key, message), its [leanPCS](#leanpcs) statements and its DA commitment alongside.

## Install

| Language | Package | Prebuilt for |
| --- | --- | --- |
| [Python](python/README.md) 3.11+ | `py-lean-pq` (PyPI) | Linux x86_64/aarch64 (glibc, musl), macOS arm64, Windows x86_64/arm64 |
| [Node.js](node/README.md) 18.17+ | `@kevaundray/lean-pq` (npm) | Linux x64/arm64 (glibc, musl), macOS x64/arm64, Windows x64 |
| [Java](java/README.md) 25 | `io.github.crate-crypto:lean-pq` (Maven Central) | Linux x86_64/aarch64, macOS x86_64/arm64, Windows x86_64 |
| [.NET](dotnet/README.md) 10 | `Ethereum.LeanPq` (NuGet) | Linux x64/arm64 (glibc), macOS x64/arm64, Windows x64 |
| [Go](go/README.md) 1.24+ | `leanvm.org/go` | Linux amd64/arm64, macOS amd64/arm64, Windows amd64 |
| [Zig](zig/README.md) 0.16+ | tarball on each GitHub release | Linux x86_64/aarch64, macOS x86_64/aarch64, Windows x86_64 |
| [Nim](nim/README.md) 2.4.4+ | `bindings/nim` at tag `bindings-vX.Y.Z` | Linux x86_64/aarch64, macOS x86_64/arm64, Windows x86_64 |

x86_64 needs AVX2 and PCLMULQDQ: outside macOS, loading the library on a CPU that does not report them says so on stderr. On a CPU without them the process then dies of an illegal instruction; under Rosetta 2, which runs them without reporting them, the message is only a warning.

<!-- x-release-please-start-version -->
```sh
pip install py-lean-pq==0.27.1
npm install @kevaundray/lean-pq@0.27.1
dotnet add package Ethereum.LeanPq --version 0.27.1
go get leanvm.org/go@v0.27.1
version=0.27.1
zig fetch --save=lean_pq "https://github.com/leanEthereum/leanVM/releases/download/bindings-v$version/lean-pq-zig-$version.tar.gz"
```

```kotlin
implementation("io.github.crate-crypto:lean-pq:0.27.1") // Java, Gradle
```

```nim
requires "https://github.com/leanEthereum/leanVM?subdir=bindings/nim#bindings-v0.27.1" # Nim, .nimble
```
<!-- x-release-please-end -->

Rust: install jemalloc as [`crates/allocator`](../crates/allocator/src/lib.rs) does and call `allocator::release` once idle. Build with `RUSTFLAGS="-C target-cpu=native"` and depend on `lean_vm` directly:

```toml
lean_vm = { git = "https://github.com/leanEthereum/leanVM.git" }
```

## Proving

- Prebuilt packages hold the prover once per CPU tier and run the fastest one the CPU supports, except Python, Java and .NET on Windows. A source build gets the tiers with `RUSTC_WRAPPER` set to the checkout's `scripts/tier-rustc` (not on Windows), or matches them with `RUSTFLAGS="-C target-cpu=native"` on the proving machine.
- `log_inv_rate` (1 to 4) sets the proof's rate to `2^-log_inv_rate`: higher gives a smaller proof but slower proving and more memory. Children may have any rate.
- An aggregation refuses more than 32 children, and a node that weighs more than `800000`: `8200` a child, `16` a leanXMSS signature's claim, `100` a leanSPHINCS one, `12500` a raw leanPCS opening proof, `800` a blob, `1` a child's claim or statement.
- Blobs: a `BlobMatrix` of 1 to 32 blobs of 128 KiB, built once. An aggregation over it proves the blobs and carries their 40-byte DA commitment. Without blobs, it carries the first child's, if any. Decoding takes the expected commitment.
- `setup(threads)`, before the first aggregation or `warm_memory`, starts the prover with `threads` threads (0: one per physical core); it fails above the machine's parallelism, or when the operating system refuses a thread. Proofs run one at a time per process.
- Running out of memory kills the process: no call returns an error. See [Peak memory](#peak-memory).
- `set_low_memory(true)` can lower the peak memory ([Peak memory](#peak-memory)) and slows proving, except on macOS on Apple silicon, where it changes nothing. It is off by default.
- When the build leaves a faster tier unused on this CPU, the prover's start prints a warning on stderr, which `LEANVM_TIER` set to the tier it names silences.
- Memory returns to the kernel 12 seconds after the last aggregation ends. An aggregation starting within those 12 seconds reuses it, and the 12 seconds count again from its end.
- `warm_memory(bytes)` prepares memory so that the next aggregation runs faster. The memory stays until 12 seconds after that aggregation. Pass about that aggregation's peak memory. Warming more than the free memory can get the process killed. It does nothing on Windows.
- A leanPCS `commit` or `open` counts as an aggregation for `setup`, for the one-at-a-time rule and for the 12 seconds.

## Peak memory

An estimate of the memory one aggregation adds, in GiB: `1` plus each input's cost. A peak can differ from it by a factor of about 2, with the machine and the thread count: measure your own setup, and leave a comfortable margin.

| rate | per 1,000 leanXMSS | per 1,000 leanSPHINCS | per child | per 1,000 claims children carry | per leanPCS opening proof | per blob |
| --- | --- | --- | --- | --- | --- | --- |
| 1/2 | 1.7 | 11 | 0.45 | 0.05 | 0.61 | 0.12 |
| 1/4 | 2.2 | 13 | 0.89 | 0.04 | 0.8 | 0.19 |
| 1/8 | 3.1 | 20 | 1.1 | 0.06 | 1.2 | 0.29 |
| 1/16 | 4.8 | 29 | 2.2 | 0.1 | 2.3 | 0.5 |

The leanPCS column is for polynomials of `2^30` words: one of `2^16` words costs about half. A leanPCS commitment to `2^n` words holds at most `24 * 2^n` bytes until it opens. `set_low_memory(true)` lowers some peaks of about 4 to 8 GiB, by about half.

## leanPCS

leanPCS is a polynomial commitment on leanVM's WHIR, with 160 bits of security for an opening proof verified directly and leanVM's 128 bits for a statement in an aggregate proof. A commitment binds `2^n` words of 64 bits, `16 <= n <= 32`. Let `f` be the multilinear polynomial in `n` variables that takes word `i` at the bits of `i`, bit 0 first. A claim states that `f` takes a value at a point, and an opening proof proves a claim. A statement is the hash of an ordered list of 1 to 64 claims, which may repeat. leanPCS is not zero knowledge: an opening proof reveals linear functions of the words.

Each binding's README has an example. A word is an unsigned 64-bit integer, bit `i` its coefficient of `x^i` in `GF(2)[x]/(x^64 + x^4 + x^3 + x + 1)`. Everything else is bytes:

| | bytes | |
| --- | --- | --- |
| element | 24 | `c_0 + c_1 y + c_2 y^2`, in the extension by `y^3 + y + 1`: `c_2`, `c_1`, `c_0`, each 8 bytes big-endian |
| point | `24 n` | `n` elements |
| commitment | 40 | the Merkle root of the encoded words |
| claim | `66 + 24 n` | the version `1` (1 byte), `n` (1 byte), the commitment, the point, the value (one element) |
| statement | 40 | the hash of a list of claims |

- A verifier builds the claim from a commitment, a point and a value.
- A commitment opens once: commit again for another point. It holds the words and their encoding until it is opened or released.
- An aggregation takes the opening proofs of at most one statement, as one list of `(claim, opening proof)` pairs, and verifies them before proving. To prove several statements, prove each in its own aggregation and merge those as children.
- An aggregate lists the statements it proves, sorted by their bytes, not their claims: keep the claims to check a statement against them.
- `commit` and `open` run on the prover ([Proving](#proving)); `verify` and `statement` do not.

## Verified leanSPHINCS notes (Linux)

Linux `x86_64` and `aarch64` bindings call the proved `leanSPHINCS` machine code (`formal/Bridge/rustc/asm/signatures-{x86_64,aarch64}.s`). macOS and Windows builds run the Rust verifier. The proved code uses general-purpose registers only (no SSE, AVX or NEON). The proof is about exact instructions, and the final link can rewrite some of them: GNU `ld` rewrites the x86-64 GOT loads (`mov sym@GOTPCREL(%rip)`) to `lea`, and `lld` rewrites AArch64 `adrp` and `add` pairs to `nop` and `adr`. The rewritten code computes the same values, but it is not the code the proof is about. `-Wl,--no-relax` stops both rewrites.

Where this repository does the final link (`liblean_pq_native.so`, the Python wheels, the Node.js addons, the Java and .NET libraries), the release workflow checks each Linux artifact with the Lean checker before it publishes. The build scripts of `native`, `python` and `node` link every Linux shared library with `-Wl,--no-relax`, a wheel built from the sdist included. `LEAN_PQ_LINK_RELAX=allow` leaves the flag out, for a linker that rejects it, such as Zig's. One exception: the Java and .NET Linux `aarch64` library is linked by Zig, which can rewrite the `adrp` and `add` pairs, and its check accepts the rewritten form (`--allow-aarch64-adrp-relax`), which the proof does not cover.

On Linux `x86_64`, the build script of `python`, and that of `node` for glibc targets, also link with `-Wl,-z,separate-code` and `-Wl,-e,0`. They give the library entry address 0 on a read-only page: the checker rejects a library whose entry address lies on an executable page, because such a file may run without a dynamic loader. `LEAN_PQ_LINK_RELAX=allow` does not leave these two flags out, so the linker must accept them. Zig's rejects `-z separate-code`.

The proved wrapper uses `wrapperStackSize` bytes of stack below its entry stack pointer: 20048 on `x86_64` and 19904 on `aarch64` (`formal/Bridge/SphincsAsm/Statement/{X64,Arm}.lean`). A caller on a custom stack must reserve that much, plus the 8-byte return address slot on `x86_64`, plus room for its own frames and the library's Rust frames between the call and the wrapper.

These notes apply to leanXMSS verification as well: the same assembly file holds the proved `xmss_verify`, the bindings call it through its own two wrappers, and its checkers are `check-linked-elf-xmss-x64` and `check-linked-elf-xmss-arm`, with the same options. Its wrapper uses 7344 bytes of stack on `x86_64` and 7216 on `aarch64` (`formal/Bridge/XmssAsm/Statement/{X64,Arm}.lean`).

Proving an aggregate, verifying one when decoding it, and committing to, opening and verifying leanPCS run on a thread of the library's own, so the caller's stack size does not matter to them. Aggregation first verifies its raw signatures on the calling thread, as `verify` does: the caller's stack must hold the leanSPHINCS budget above when the call takes a leanSPHINCS signature, and the smaller leanXMSS budget otherwise, each plus the headroom above.

The leanVM verifier's stack budget is 18,768 bytes on `x86_64` and 19,344 bytes on `aarch64`, plus the 8-byte x86-64 return address and caller frames. The verifier uses 129,000 64-bit words of working area (1,032,000 bytes).

Where your build does the final link, it must keep the instructions:

- Go: set `CGO_LDFLAGS=-Wl,--no-relax`, or pass `-ldflags='-linkmode=external -extldflags=-Wl,--no-relax'`, to `go build`, `go test` and `go install` ([Go](go/README.md#linking-on-linux)). A plain `go build` on `amd64` with GNU `ld` works but does not hold the proved code.
- Zig: on `x86_64`, build in a release mode (`-Doptimize=ReleaseSafe`, `ReleaseFast` or `ReleaseSmall`), which links with `lld`; a Debug build links with Zig's own linker, whose GOT is not read-only, and the checker rejects it. On Linux `aarch64`, set `exe.use_lld = false` on the executable ([Zig](zig/README.md#install)).
- Nim: nothing to do: `lean_pq/abi.nim` passes `-Wl,--no-relax` on Linux.
- C, with the static library `liblean_pq_native.a`: add `-Wl,--no-relax` to the link.
- Rust, with `lean-pq` as a dependency: a dependency cannot set a link flag for the crate that uses it. In the final crate's `.cargo/config.toml`, add `rustflags = ["-C", "link-arg=-Wl,--no-relax"]` under `[target.'cfg(target_os = "linux")']`.

Check a linked binary with the Lean checkers, one for each scheme. Build them with `cd formal/Proofs/lean_sig_asm && lake build check-linked-elf-x64 check-linked-elf-arm check-linked-elf-xmss-x64 check-linked-elf-xmss-arm`, then run `.lake/build/bin/check-linked-elf-x64 BINARY` and `.lake/build/bin/check-linked-elf-xmss-x64 BINARY` (`check-linked-elf-arm` and `check-linked-elf-xmss-arm` for AArch64). A checker rejects a binary whose proved code the linker rewrote. A binary that holds one wrapper only needs `--wrappers bool` (Python and Node.js) or `--wrappers checked` (a Go, Zig, Nim or C program that calls `lpq_sphincs_verify`, or `lpq_xmss_verify` for the leanXMSS checker). The checker also fails when no call from outside the proved code reaches a selected wrapper; this catches a binary that holds the proved code without calling it, but does not show that the call runs. A binary linked with the aggregation also holds the proved leanVM verifier: check it with `check-linked-elf-vm-x64 BINARY` (`check-linked-elf-vm-arm` for AArch64), built with `cd formal/Proofs/lean_vm_asm && lake build check-linked-elf-vm-x64 check-linked-elf-vm-arm`.

A file that runs without a dynamic loader (no `PT_INTERP`, and a static executable, a file whose entry point lies on an executable page, such as a static PIE or a shared library linked with `-e`, or a file that sets `DF_1_PIE`, as `-static-pie` does) relies on its own startup code to apply `PT_GNU_RELRO`, and musl's does not (glibc's does, but the checker cannot tell the libc from the file). There the checker rejects a GOT slot of the proved code in a writable segment, and does not count a call to a wrapper through one, even when `PT_GNU_RELRO` covers it. `ld.bfd` and `lld` put the GOT of a static executable in a writable segment, so such a link needs a linker script that places `.got` in a read-only segment. A static PIE relocates its GOT at startup, so it cannot hold the slots read-only: link a static executable without PIE (`-static -no-pie`) against musl or without a libc (a static glibc link carries `IRELATIVE` relocations, which the checker rejects), or link dynamically, with a `PT_INTERP`, which has none of these restrictions. Zig links a `-linux-musl` target statically unless the executable sets `.linkage = .dynamic`. The checker reads a file without `PT_INTERP` whose entry point lies on no executable page as a shared library, which only a dynamic loader runs (the linkers give a shared library `e_entry = 0`, on its read-only first segment, where a kernel that starts it faults), and accepts `PT_GNU_RELRO` for it, whatever `DF_1_PIE` says. There a GOT slot in a writable segment must not be a word that glibc's lazy binding writes with no relocation record (`GOT[1]` and `GOT[2]` past `DT_PLTGOT`, and the `DT_TLSDESC_GOT` word), unless the file sets `BIND_NOW` (`-z now`). In every file, a GOT slot of the proved code must lie outside `PT_DYNAMIC`, which the loader writes with no relocation record (`DT_DEBUG`, for one). In a static executable, which nothing relocates, the checker rejects a relocation on a GOT slot of the proved code. The checker also rejects a static executable with an allocated, non-empty relocation section, and one without section headers that has a writable segment.

On Linux AArch64, the proved assembly does not emit `bti c` landing pads or `GNU_PROPERTY_AARCH64_FEATURE_1_BTI` notes (direct calls work; indirect calls under enforced BTI require care), and statically linked binaries with `.text` larger than 128 MiB may introduce linker branch veneers. Check final statically linked client binaries with `check-linked-elf-arm` and `check-linked-elf-xmss-arm`.

## Build and test

Needs Rust and `curl`: building `aggregation` downloads the compiled guest the bindings prove with. If that fails, or once the guest's sources are edited, it compiles the guest, which needs the Lean toolchain ([elan](https://github.com/leanprover/elan)) and python3 (see the repository's `AGENTS.md`). On Linux (`x86_64` and `aarch64`), building from source also needs `clang` and Rust's `llvm-tools` component (`rustup component add llvm-tools`) to assemble and localize the proved `leanSPHINCS` and `leanXMSS` assembly.

| Binding | Command, from the repository root |
| --- | --- |
| [Python](python/README.md) | `cd bindings/python && uv run --extra dev pytest tests/` |
| [Node.js](node/README.md) | `cd bindings/node && npm ci && npm run build && npm test` |
| [Java](java/README.md) | `gradle -p bindings/java test` |
| [.NET](dotnet/README.md) | `dotnet test bindings/dotnet/Ethereum.LeanPq.slnx` |
| [Go](go/README.md), [Zig](zig/README.md), [Nim](nim/README.md) | stage the static library first (see each README) |
| [`lean-pq`](rust/README.md), the Rust core all of them wrap | `cd bindings && cargo test --release -p lean-pq` |

## Releases

The package version follows the API. `PROTOCOL_VERSION` (`protocolVersion()` or `ProtocolVersion` in some languages) is separate: proofs and signatures interoperate only between packages with the same one. Changing it bumps at least the minor version.

Merging the release pull request that release-please keeps open tags `bindings-vX.Y.Z` and publishes every package: see [CHANGELOG.md](CHANGELOG.md) and [RELEASING.md](RELEASING.md).

## License

MIT or Apache-2.0, at your option: [LICENSE-MIT](../LICENSE-MIT), [LICENSE-APACHE](../LICENSE-APACHE).
