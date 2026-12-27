# lean-pq for .NET

.NET bindings for the leanXMSS and leanSPHINCS post-quantum signatures, leanPCS polynomial commitments, their aggregation into one proof, and the consensus VRF tree.

## Install

NuGet, `Ethereum.LeanPq`, .NET 10. The namespace is `Ethereum.PostQuantum`.

<!-- x-release-please-start-version -->
```sh
dotnet add package Ethereum.LeanPq --version 0.26.0
```
<!-- x-release-please-end -->

- The package bundles the native library for Linux x64 and arm64 (glibc 2.17+), macOS x64 and arm64, and Windows x64; x64 needs AVX2 and PCLMULQDQ.
- On Linux x64, leanXMSS and leanSPHINCS verification run machine code whose instructions are proved in Lean (see [Verified leanSPHINCS notes](https://github.com/leanEthereum/leanVM/tree/main/bindings#verified-leansphincs-notes-linux)). The Linux arm64 library is the exception: it is linked by Zig with relaxation allowed (`LEAN_PQ_LINK_RELAX=allow`), which can rewrite that code's `adrp` and `add` pairs, and its release check accepts the rewritten form (`--allow-aarch64-adrp-relax`), which the proof does not cover.
- `LEAN_PQ_NATIVE_PATH=FILE` loads another build instead of the bundled one.

## Sign and verify

```csharp
using Ethereum.PostQuantum;

// A testnet key: XmssSecretKey.FromSeed(seed) builds the full key.
using XmssSecretKey xmss = XmssSecretKey.FromSeedPruned(seed32, 10);
using SphincsSecretKey sphincs = SphincsSecretKey.FromSeed(otherSeed32);

byte[] xmssSignature = xmss.Sign(message40, 7); // at leaf index 7
bool xmssValid = LeanPq.XmssVerify(xmss.GetPublicKey(), message40, xmssSignature);

byte[] sphincsSignature = sphincs.Sign(message40);
bool sphincsValid = LeanPq.SphincsVerify(sphincs.GetPublicKey(), message40, sphincsSignature);
```

- Public keys and messages are 40 bytes; signatures are 2264 (leanXMSS) or 6772 (leanSPHINCS) bytes. A leanXMSS signature's first four bytes are its leaf index, big-endian. Byte inputs are `ReadOnlySpan<byte>`, so arrays, slices and stack buffers all work.
- `XmssSecretKey`, `SphincsSecretKey`, `VrfKey`, `LeanpcsCommitted` and `Aggregate` are `IDisposable`: use `using`. A call on a disposed one throws `ObjectDisposedException`.
- leanXMSS is stateful: a key has up to `2^32` leaf indices, and must never sign two messages at the same one. Persist a high-water leaf index next to the key and advance it before publishing a signature.
- Building a leanXMSS key (`Generate`, `FromSeed`, `FromBytes`) hashes all `2^32` one-time keys, which takes hours on one core: build it once and keep its cache (below). The build runs on one thread and can be neither interrupted nor resumed; building the cache in parts, on several threads and with checkpoints, is a coming addition.
- `XmssSecretKey.FromSeedPruned(seed, b)` builds a key with the leaf indices `0` to `2^b - 1` only (the specification's `keygen S b`), for testnets as in the example. Never use one seed with two values of `b`. A `b` above 32 and a leaf index outside the key throw `LeanPqException`.
- leanSPHINCS is stateless and deterministic: a key signs at most 130,687 messages. Building a key (`Generate`, `FromSeed`, `FromBytes`) hashes the first `2^10` one-time keys of the top tree, about 629 thousand Keccak permutations, on one thread. The key keeps them, so `Sign` hashes only what the signature needs.
- `ToBytes()` is the key's 32-byte seed, which is secret, so `FromBytes` rebuilds the full key. Restore a pruned leanXMSS key with `FromSeedPruned` and its `b`, or from its cache.
- `CacheToBytes()` returns a leanXMSS key's cache, which is not secret: its range and the lowest level of its tree the key stores (80 MiB for the full key). `XmssSecretKey.FromCacheBytes(seed, publicKey, cache)` loads the key, pruned or not, from it instead of building the tree again, checking it against the public key. Pass a trusted public key, not one stored next to the cache: a forged root and cache could make the key reuse a one-time key.
- A public key, message or VRF root that is not 40 bytes, or a seed that is not 32, throws `ArgumentException`. A signature of the wrong length makes standalone verification return `false`, but `Aggregate` and `AggregateOnly` throw `ArgumentException` when packing it. A correctly sized signature that does not verify makes aggregation throw `LeanPqException`. Malformed encoded keys, invalid key caches and other invalid input, such as aggregate bytes that do not prove the given claims or an invalid VRF range, throw `LeanPqException`; a malformed VRF proof makes `VrfVerify` return `false`.

## VRF

```csharp
using Ethereum.PostQuantum;

// A testnet range: VrfKey.FromSeed(seed) is the whole tree.
using VrfKey key = VrfKey.FromSeedPruned(seed32, 1000, 1999);
byte[] root = key.GetRoot();
bool valid = LeanPq.VrfVerify(root, 1500, key.GetProof(1500));
```

A key is a 32-byte seed. `VrfKey.FromSeed(seed)` builds the key over the full tree, whose root depends on the seed alone; it hashes all `2^32` slots, which is slow, so keep its cache (below). `VrfKey.FromSeedPruned(seed, first, last)` builds a key over the slots `first` to `last` only, both included, for testnets as in the example: its root is not the full tree's, so keep the range with the seed. A key keeps its tree from one cached layer of about `sqrt(R)` nodes up to the root, for `R` slots. A proof rebuilds the slot's subtree below that layer: about `2 sqrt(R)` permutations, plus at most 302 for each batch of 1024 secrets in that subtree. A proof is 1320 bytes: the slot's 40-byte secret, then its leaf's 32 40-byte siblings, which reveal no other secret. An empty range and a slot outside the range throw `LeanPqException`.

`CacheToBytes()` encodes the key's cache, its range and cached layer (about `40 sqrt(R)` bytes, no secret), and `VrfKey.FromCacheBytes(seed, root, cache)` rebuilds the key from its seed and that cache without hashing the range, failing if the cache does not lead to `root`.

## Aggregate

```csharp
using Ethereum.PostQuantum;

using XmssSecretKey xmss = XmssSecretKey.FromSeedPruned(seed32, 10);
using SphincsSecretKey sphincs = SphincsSecretKey.FromSeed(otherSeed32);

using Aggregate leaf = LeanPq.Aggregate(
    [],
    [new SignedMessage(xmss.GetPublicKey(), message40, xmss.Sign(message40, 7))],
    [new SignedMessage(sphincs.GetPublicKey(), message40, sphincs.Sign(message40))]);
using Aggregate root = LeanPq.Aggregate([leaf], [], []);
using Aggregate received = Aggregate.FromBytes(root.ToBytes(), root.GetXmssClaims(), root.GetSphincsClaims());
IReadOnlyList<SignatureClaim> xmssClaims = received.GetXmssClaims();
```

- `LeanPq.Aggregate(children, xmss, sphincs, leanpcsOpeningProofs)`, with the raw [leanPCS](#leanpcs) opening proofs `leanpcsOpeningProofs` optional, verifies raw signatures and opening proofs before proving, takes the opening proofs of at most one statement, and takes at most 32 children within the size budget ([Proving](https://github.com/leanEthereum/leanVM/tree/main/bindings#proving)), which stay owned by the caller. The result proves the union of their claims and statements.
- `LeanPq.AggregateOnly(children, xmss, sphincs, xmssClaims, sphincsClaims, leanpcsOpeningProofs, leanpcsStatements)`, with the last two optional, proves exactly the given claims and statements, in any order; each must be one the inputs cover.
- `ToBytes()` is the proof alone: send the claims and statements alongside it, or let the receiver rebuild them.
- `Aggregate.FromBytes(bytes, xmssClaims, sphincsClaims, leanpcsStatements)`, with `leanpcsStatements` optional, accepts exactly those claims and statements, in any order (a repeat counts once), and throws `LeanPqException` otherwise. `GetXmssClaims()`, `GetSphincsClaims()` and `GetLeanpcsStatements()` are sorted, statements by their bytes.
- `LeanPq.Setup` throws `LeanPqException` if the prover already runs with another thread count. See [Proving](https://github.com/leanEthereum/leanVM/tree/main/bindings#proving).

## leanPCS

leanPCS commits to `2^n` 64-bit words, `16 <= n <= 32`, and proves the value their multilinear polynomial takes at a point. It is not zero knowledge: an opening proof reveals linear functions of the words.

```csharp
using Ethereum.PostQuantum;

ulong[] words = [.. Enumerable.Range(0, 1 << 16).Select(i => (ulong)i)];
byte[] point = new byte[16 * LeanPq.LeanpcsElementLength]; // 16 elements of 24 bytes, here all zero

using LeanpcsCommitted committed = LeanPq.LeanpcsCommit(words);
byte[] commitment = committed.GetCommitment();
(byte[] claim, byte[] openingProof) = committed.Open(point);
bool valid = LeanPq.LeanpcsVerify(claim, openingProof);
byte[] statement = LeanPq.LeanpcsStatement([claim]);

using Aggregate proof = LeanPq.Aggregate([], [], [], [(claim, openingProof)]);
using Aggregate received = Aggregate.FromBytes(proof.ToBytes(), [], [], [statement]);
```

- Words are `ulong`s in a `ReadOnlySpan<ulong>`. Bit `i` of a word is its coefficient of `x^i`, and the polynomial takes word `i` at the bits of `i`, bit 0 first.
- Claims, opening proofs, commitments and statements are `byte[]`. An element is 24 bytes, `c_0 + c_1 y + c_2 y^2` as `c_2`, `c_1`, `c_0`, each 8 bytes big-endian, and a point is `n` elements. A commitment is 64 bytes. A claim is `90 + 24 n` bytes: the version `1`, `n`, the commitment, the point and the value, which is its last 24 bytes, so a verifier builds it from those parts.
- `Open(point)` consumes the commitment: a second call throws `LeanPqException`. A point of another length also throws, and leaves the commitment to open. The commitment holds the words and their encoding until it is opened or disposed, and `GetCommitment()` stays available once opened.
- `LeanPq.LeanpcsVerify(claim, openingProof)` returns `false` for an opening proof that does not prove the claim, for bytes that are not a claim, and if the verifying thread cannot start.
- A statement is the 40-byte hash of an ordered list of 1 to 16 claims, which may repeat. `leanpcsOpeningProofs` is the `(Claim, OpeningProof)` pairs of at most one statement, in order: several statements are proved one per aggregation and merged as children. The size budget admits fewer pairs beside other inputs. The result proves the statement of their claims, not the claims themselves.
- `LeanpcsCommit` and `Open` run on the prover's threads, one prover call at a time, as an aggregation does ([Proving](https://github.com/leanEthereum/leanVM/tree/main/bindings#proving)): call `LeanPq.Setup` first to choose the thread count. `LeanpcsVerify` and `LeanpcsStatement` need no prover.
- A span holds fewer than `2^31` words, so `n <= 30`.

## Build and test

Needs the .NET 10 SDK and Rust (and `curl`, or the Lean toolchain: see [Build and test](../README.md#build-and-test)). From the repository root:

```sh
dotnet test bindings/dotnet/Ethereum.LeanPq.slnx
```

The build compiles the native library itself. Packing the release package is in [RELEASING.md](../RELEASING.md#nuget).

## License

MIT or Apache-2.0, at your option.
