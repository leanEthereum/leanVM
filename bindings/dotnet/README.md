# lean-pq for .NET

.NET bindings for the leanXMSS and leanSPHINCS post-quantum signatures, their aggregation into one proof, and the consensus VRF tree.

## Install

NuGet, `Ethereum.LeanPq`, .NET 10. The namespace is `Ethereum.PostQuantum`.

<!-- x-release-please-start-version -->
```sh
dotnet add package Ethereum.LeanPq --version 0.25.0
```
<!-- x-release-please-end -->

- The package bundles the native library for Linux x64 and arm64 (glibc 2.17+), macOS x64 and arm64, and Windows x64; x64 needs AVX2 and PCLMULQDQ.
- On Linux x64, leanXMSS and leanSPHINCS verification run machine code whose instructions are proved in Lean (see [Verified leanSPHINCS notes](https://github.com/leanEthereum/leanVM/tree/main/bindings#verified-leansphincs-notes-linux)). The Linux arm64 library is the exception: it is linked by Zig with relaxation allowed (`LEAN_PQ_LINK_RELAX=allow`), which can rewrite that code's `adrp` and `add` pairs, and its release check accepts the rewritten form (`--allow-aarch64-adrp-relax`), which the proof does not cover.
- `LEAN_PQ_NATIVE_PATH=FILE` loads another build instead of the bundled one.

## Sign and verify

```csharp
using Ethereum.PostQuantum;

// A testnet key: XmssSecretKey.FromSeed(seed) is the specification's.
using XmssSecretKey xmss = XmssSecretKey.FromSeedPruned(seed32, 0, 1023);
using SphincsSecretKey sphincs = SphincsSecretKey.FromSeed(otherSeed32);

byte[] xmssSignature = xmss.Sign(message40, 7); // at leaf index 7
bool xmssValid = LeanPq.XmssVerify(xmss.GetPublicKey(), message40, xmssSignature);

byte[] sphincsSignature = sphincs.Sign(message40);
bool sphincsValid = LeanPq.SphincsVerify(sphincs.GetPublicKey(), message40, sphincsSignature);
```

- Public keys and messages are 40 bytes; signatures are 2264 (leanXMSS) or 6772 (leanSPHINCS) bytes. A leanXMSS signature's first four bytes are its leaf index, big-endian. Byte inputs are `ReadOnlySpan<byte>`, so arrays, slices and stack buffers all work.
- `XmssSecretKey`, `SphincsSecretKey`, `VrfKey` and `Aggregate` are `IDisposable`: use `using`. A call on a disposed one throws `ObjectDisposedException`.
- leanXMSS is stateful: a key has `2^32` leaf indices, and must never sign two messages at the same one. Persist a high-water leaf index next to the key and advance it before publishing a signature.
- Building a leanXMSS key (`Generate`, `FromSeed`, `FromBytes`) hashes all `2^32` one-time keys, which takes hours on one core: build it once and keep its cache (below). The build runs on one thread and can be neither interrupted nor resumed; building the cache in parts, on several threads and with checkpoints, is a coming addition.
- `XmssSecretKey.FromSeedPruned(seed, first, last)` builds a key over the leaf indices `first` to `last` only, both included, for testnets and custom setups as in the example: over `0..=2^b - 1` it is the specification's key pruned at `b`, and any other range is outside the specification. Keep the range with the seed, and never derive two keys from one seed. An empty range and a leaf index outside the range throw `LeanPqException`.
- leanSPHINCS is stateless and deterministic: a key signs at most 130,687 messages. Building a key (`Generate`, `FromSeed`, `FromBytes`) hashes the first `2^10` one-time keys of the top tree, about 629 thousand Keccak permutations, on one thread. The key keeps them, so `Sign` hashes only what the signature needs.
- `ToBytes()` is the key's 32-byte seed, which is secret, so `FromBytes` rebuilds the specification's key. Restore a pruned leanXMSS key with `FromSeedPruned` and its range, or from its cache.
- `CacheToBytes()` returns a leanXMSS key's cache, which is not secret: its range and the lowest level of its tree the key stores (80 MiB for the specification's key). `XmssSecretKey.FromCacheBytes(seed, publicKey, cache)` loads the key, pruned or not, from it instead of building the tree again, checking it against the public key. Pass the authentic public key, never a copy stored beside the cache: the check does not tie the root to the seed, and a forged root makes the key sign again at a one-time key it already used.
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

using XmssSecretKey xmss = XmssSecretKey.FromSeedPruned(seed32, 0, 1023);
using SphincsSecretKey sphincs = SphincsSecretKey.FromSeed(otherSeed32);

using Aggregate leaf = LeanPq.Aggregate(
    [],
    [new SignedMessage(xmss.GetPublicKey(), message40, xmss.Sign(message40, 7))],
    [new SignedMessage(sphincs.GetPublicKey(), message40, sphincs.Sign(message40))]);
using Aggregate root = LeanPq.Aggregate([leaf], [], []);
using Aggregate received = Aggregate.FromBytes(root.ToBytes(), root.GetXmssClaims(), root.GetSphincsClaims());
IReadOnlyList<SignatureClaim> xmssClaims = received.GetXmssClaims();
```

- `LeanPq.Aggregate(children, xmss, sphincs)` verifies raw signatures before proving and takes at most 32 children within the size budget ([Proving](https://github.com/leanEthereum/leanVM/tree/main/bindings#proving)), which stay owned by the caller. The result proves the union of their claims.
- `LeanPq.AggregateOnly(children, xmss, sphincs, xmssClaims, sphincsClaims)` proves exactly the given claims, in any order; each must be one the inputs cover.
- `ToBytes()` is the proof alone: send the claims alongside it, or let the receiver rebuild them.
- `Aggregate.FromBytes(bytes, xmssClaims, sphincsClaims)` accepts exactly those claims, in any order (a repeat counts once), and throws `LeanPqException` otherwise. `GetXmssClaims()` and `GetSphincsClaims()` are sorted.
- `LeanPq.Setup` throws `LeanPqException` if the prover already runs with another thread count. See [Proving](https://github.com/leanEthereum/leanVM/tree/main/bindings#proving).

## Build and test

Needs the .NET 10 SDK and Rust. From the repository root:

```sh
dotnet test bindings/dotnet/Ethereum.LeanPq.slnx
```

The build compiles the native library itself. Packing the release package is in [RELEASING.md](../RELEASING.md#nuget).

## License

MIT or Apache-2.0, at your option.
