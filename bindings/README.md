# Bindings

leanXMSS and leanSPHINCS signatures, their aggregation, and the consensus VRF tree, for Python, Node.js, Java, .NET, Go, Zig and Nim.

An aggregate's bytes are the proof only: send its claims (public key, message) alongside.

## Install

| Language | Package | Prebuilt for |
| --- | --- | --- |
| [Python](python/README.md) 3.11+ | `py-lean-pq` (PyPI) | Linux x86_64/aarch64 (glibc, musl), macOS arm64, Windows x86_64/arm64 |
| [Node.js](node/README.md) 18.17+ | `@kevaundray/lean-pq` (npm) | Linux x64/arm64 (glibc, musl), macOS x64/arm64, Windows x64 |
| [Java](java/README.md) 25 | `io.github.crate-crypto:lean-pq` (Maven Central) | Linux x86_64/aarch64, macOS x86_64/arm64, Windows x86_64 |
| [.NET](dotnet/README.md) 10 | `Ethereum.LeanPq` (NuGet) | Linux x64/arm64 (glibc), macOS x64/arm64, Windows x64 |
| [Go](go/README.md) 1.24+ | `leanvm.org/go` | Linux amd64/arm64, macOS amd64/arm64, Windows amd64 |
| [Zig](zig/README.md) 0.16+ | tarball on each GitHub release | Linux x86_64/aarch64, macOS x86_64/aarch64, Windows x86_64 |
| [Nim](nim/README.md) 2.2.12+ | `bindings/nim` at tag `bindings-vX.Y.Z` | Linux x86_64/aarch64, macOS x86_64/arm64, Windows x86_64 |

x86_64 needs AVX2 and PCLMULQDQ.

<!-- x-release-please-start-version -->
```sh
pip install py-lean-pq==0.22.0
npm install @kevaundray/lean-pq@0.22.0
dotnet add package Ethereum.LeanPq --version 0.22.0
go get leanvm.org/go@v0.22.0
version=0.22.0
zig fetch --save=lean_pq "https://github.com/leanEthereum/leanVM/releases/download/bindings-v$version/lean-pq-zig-$version.tar.gz"
```

```kotlin
implementation("io.github.crate-crypto:lean-pq:0.22.0") // Java, Gradle
```

```nim
requires "https://github.com/leanEthereum/leanVM?subdir=bindings/nim#bindings-v0.22.0" # Nim, .nimble
```
<!-- x-release-please-end -->

Rust: install jemalloc as [`crates/allocator`](../crates/allocator/src/lib.rs) does and call `allocator::release` after each aggregation. Build with `RUSTFLAGS="-C target-cpu=native"` and depend on `lean_vm` directly:

```toml
lean_vm = { git = "https://github.com/leanEthereum/leanVM.git", features = ["experimental_prover"] }
```

## Proving

- Prebuilt packages hold the prover once per CPU tier and run the fastest one the CPU supports, except Python, Java and .NET on Windows. A source build gets the tiers with `RUSTC_WRAPPER` set to the checkout's `scripts/tier-rustc` (not on Windows), or matches them with `RUSTFLAGS="-C target-cpu=native"` on the proving machine.
- `setup(threads)`, before the first aggregation or `warm_memory`, starts the prover with `threads` threads (0: one per physical core); it fails above the machine's parallelism. Proofs run one at a time per process.
- `set_low_memory(true)` lowers the peak memory and slows proving, except on macOS on Apple silicon, where it changes nothing. It is off by default.
- When the build leaves a faster tier unused on this CPU, the first aggregation prints a warning on stderr, which `LEANVM_TIER` set to the tier it names silences.
- An aggregation returns its memory to the kernel when it ends.
- `warm_memory(bytes)` prepares memory so that the next aggregation runs about 15% faster. Call it while idle, with about that aggregation's peak memory: 3 GiB for 1,300 leanXMSS signatures, 6 GiB to aggregate 16 such aggregates. The memory stays in use until that aggregation ends. Warming more than the free memory can get the process killed. It does nothing on Windows.

## Build and test

Needs Rust.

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
