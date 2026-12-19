# lean-pq for Java

Java bindings for the leanXMSS and leanSPHINCS post-quantum signatures, their aggregation into one proof, and the consensus VRF tree.

## Install

Maven Central, `io.github.crate-crypto:lean-pq`, JDK 25. Gradle (Kotlin DSL):

<!-- x-release-please-start-version -->
```kotlin
implementation("io.github.crate-crypto:lean-pq:0.25.0")
```
<!-- x-release-please-end -->

Maven:

<!-- x-release-please-start-version -->
```xml
<dependency>
  <groupId>io.github.crate-crypto</groupId>
  <artifactId>lean-pq</artifactId>
  <version>0.25.0</version>
</dependency>
```
<!-- x-release-please-end -->

- The module is `org.ethereum.leanpq`. Grant it native access: `java --enable-native-access=org.ethereum.leanpq`, or `--enable-native-access=ALL-UNNAMED` on the class path.
- The jar bundles the native library for Linux x86_64 and aarch64 (glibc 2.17+), macOS x86_64 and arm64, and Windows x86_64; x86_64 needs AVX2 and PCLMULQDQ.
- On Linux x86_64, leanXMSS and leanSPHINCS verification run machine code whose instructions are proved in Lean (see [Verified leanSPHINCS notes](https://github.com/leanEthereum/leanVM/tree/main/bindings#verified-leansphincs-notes-linux)). The Linux aarch64 library is the exception: it is linked by Zig with relaxation allowed (`LEAN_PQ_LINK_RELAX=allow`), which can rewrite that code's `adrp` and `add` pairs, and its release check accepts the rewritten form (`--allow-aarch64-adrp-relax`), which the proof does not cover.
- It is extracted under `java.io.tmpdir`, which must allow executable mappings (on Windows, under `%LOCALAPPDATA%\lean-pq\native`). `-Dlean.pq.native.path=FILE` loads another build instead.

## Sign and verify

```java
import org.ethereum.leanpq.*;

// A testnet key: XmssSecretKey.fromSeed(seed) is the specification's.
try (XmssSecretKey xmss = XmssSecretKey.fromSeedPruned(seed32, 0, 1023);
     SphincsSecretKey sphincs = SphincsSecretKey.fromSeed(otherSeed32)) {
    byte[] xmssSig = xmss.sign(message40, 7); // at leaf index 7
    boolean xmssValid = LeanPq.xmssVerify(xmss.publicKey(), message40, xmssSig);

    byte[] sphincsSig = sphincs.sign(message40);
    boolean sphincsValid = LeanPq.sphincsVerify(sphincs.publicKey(), message40, sphincsSig);
}
```

- Public keys and messages are 40 bytes; signatures are 2264 (leanXMSS) or 6772 (leanSPHINCS) bytes. A leanXMSS signature's first four bytes are its leaf index, big-endian. A leaf index is an unsigned 32-bit value in a `long`; any other value throws `IllegalArgumentException`.
- `XmssSecretKey`, `SphincsSecretKey`, `VrfKey` and `Aggregate` are `AutoCloseable`: use try-with-resources.
- leanXMSS is stateful: a key has `2^32` leaf indices, and must never sign two messages at the same one. Persist a high-water leaf index next to the key and advance it before publishing a signature.
- Building a leanXMSS key (`generate`, `fromSeed`, `fromBytes`) hashes all `2^32` one-time keys, which takes hours on one core: build it once and keep its cache (below). The build runs on one thread and can be neither interrupted nor resumed; building the cache in parts, on several threads and with checkpoints, is a coming addition.
- `XmssSecretKey.fromSeedPruned(seed, first, last)` builds a key over the leaf indices `first` to `last` only, both included, for testnets and custom setups as in the example: over `0..=2^b - 1` it is the specification's key pruned at `b`, and any other range is outside the specification. Keep the range with the seed, and never derive two keys from one seed. An empty range and a leaf index outside the range throw `LeanPqException`.
- leanSPHINCS is stateless and deterministic: a key signs at most 130,687 messages. Building a key (`generate`, `fromSeed`, `fromBytes`) hashes the first `2^10` one-time keys of the top tree, about 629 thousand Keccak permutations, on one thread. The key keeps them, so `sign` hashes only what the signature needs.
- `toBytes()` is the key's 32-byte seed, which is secret, so `fromBytes` rebuilds the specification's key. Restore a pruned leanXMSS key with `fromSeedPruned` and its range, or from its cache.
- `cacheToBytes()` returns a leanXMSS key's cache, which is not secret: its range and the lowest level of its tree the key stores (80 MiB for the specification's key). `XmssSecretKey.fromCacheBytes(seed, publicKey, cache)` loads the key, pruned or not, from it instead of building the tree again, checking it against the public key. Pass the authentic public key, never a copy stored beside the cache: the check does not tie the root to the seed, and a forged root makes the key sign again at a one-time key it already used.

## VRF

```java
import org.ethereum.leanpq.*;

// A testnet range: VrfKey.fromSeed(seed) is the whole tree.
try (VrfKey key = VrfKey.fromSeedPruned(seed32, 1000, 1999)) {
    byte[] root = key.root();
    boolean valid = LeanPq.vrfVerify(root, 1500, key.proof(1500));
}
```

A key is a 32-byte seed. `VrfKey.fromSeed(seed)` builds the key over the full tree, whose root depends on the seed alone; it hashes all `2^32` slots, which is slow, so keep its cache (below). `VrfKey.fromSeedPruned(seed, first, last)` builds a key over the slots `first` to `last` only, both included, for testnets as in the example: its root is not the full tree's, so keep the range with the seed. A key keeps its tree from one cached layer of about `sqrt(R)` nodes up to the root, for `R` slots. A proof rebuilds the slot's subtree below that layer: about `2 sqrt(R)` permutations, plus at most 302 for each batch of 1024 secrets in that subtree. A proof is 1320 bytes: the slot's 40-byte secret, then its leaf's 32 40-byte siblings, which reveal no other secret. Range endpoints and slots passed to `proof` must fit an unsigned 32-bit integer; other integer values throw `IllegalArgumentException`. Within that domain, an empty range and a slot outside the range throw `LeanPqException`.

`cacheToBytes()` encodes the key's cache, its range and cached layer (about `40 sqrt(R)` bytes, no secret), and `VrfKey.fromCacheBytes(seed, root, cache)` rebuilds the key from its seed and that cache without hashing the range, failing if the cache does not lead to `root`.

## Aggregate

```java
import java.util.List;
import org.ethereum.leanpq.*;

try (XmssSecretKey xmss = XmssSecretKey.fromSeedPruned(seed32, 0, 1023);
     SphincsSecretKey sphincs = SphincsSecretKey.fromSeed(otherSeed32);
     Aggregate leaf = LeanPq.aggregate(
         List.of(),
         List.of(new SignedMessage(xmss.publicKey(), message40, xmss.sign(message40, 7))),
         List.of(new SignedMessage(sphincs.publicKey(), message40, sphincs.sign(message40))));
     Aggregate root = LeanPq.aggregate(List.of(leaf), List.of(), List.of());
     Aggregate received = Aggregate.fromBytes(root.toBytes(), root.xmssClaims(), root.sphincsClaims())) {
    List<SignatureClaim> xmssClaims = received.xmssClaims();
}
```

- `aggregate(children, xmss, sphincs)` verifies raw signatures before proving and takes at most 32 children within the size budget ([Proving](https://github.com/leanEthereum/leanVM/tree/main/bindings#proving)). The result proves the union of their claims.
- `aggregateOnly(children, xmss, sphincs, xmssClaims, sphincsClaims)` proves exactly the given claims, in any order; each must be one the inputs cover.
- `toBytes()` is the proof alone: send the claims alongside it, or let the receiver rebuild them.
- `Aggregate.fromBytes(bytes, xmssClaims, sphincsClaims)` accepts exactly those claims, in any order, and throws `LeanPqException` otherwise. `xmssClaims()` and `sphincsClaims()` are sorted.
- `setup` throws `LeanPqException` if the prover already runs with another thread count. See [Proving](https://github.com/leanEthereum/leanVM/tree/main/bindings#proving).

## Build and test

Needs JDK 25, Gradle 9.1 or newer and Rust. From the repository root:

```sh
gradle -p bindings/java test
```

The test task builds the native library itself. Building the release jar is in [RELEASING.md](../RELEASING.md#maven-central).

## License

MIT or Apache-2.0, at your option.
