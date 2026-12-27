# lean-pq for Java

Java bindings for the leanXMSS and leanSPHINCS post-quantum signatures, their aggregation into one proof, the consensus VRF tree, and the leanPCS polynomial commitment, whose opening proofs aggregate with the signatures.

## Install

Maven Central, `io.github.crate-crypto:lean-pq`, JDK 25. Gradle (Kotlin DSL):

<!-- x-release-please-start-version -->
```kotlin
implementation("io.github.crate-crypto:lean-pq:0.26.0")
```
<!-- x-release-please-end -->

Maven:

<!-- x-release-please-start-version -->
```xml
<dependency>
  <groupId>io.github.crate-crypto</groupId>
  <artifactId>lean-pq</artifactId>
  <version>0.26.0</version>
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

// A testnet key: XmssSecretKey.fromSeed(seed) builds the full key.
try (XmssSecretKey xmss = XmssSecretKey.fromSeedPruned(seed32, 10);
     SphincsSecretKey sphincs = SphincsSecretKey.fromSeed(otherSeed32)) {
    byte[] xmssSig = xmss.sign(message40, 7); // at leaf index 7
    boolean xmssValid = LeanPq.xmssVerify(xmss.publicKey(), message40, xmssSig);

    byte[] sphincsSig = sphincs.sign(message40);
    boolean sphincsValid = LeanPq.sphincsVerify(sphincs.publicKey(), message40, sphincsSig);
}
```

- Public keys and messages are 40 bytes; signatures are 2264 (leanXMSS) or 6772 (leanSPHINCS) bytes. A leanXMSS signature's first four bytes are its leaf index, big-endian. A leaf index is an unsigned 32-bit value in a `long`; any other value throws `IllegalArgumentException`.
- `XmssSecretKey`, `SphincsSecretKey`, `VrfKey`, `LeanpcsCommitted` and `Aggregate` are `AutoCloseable`: use try-with-resources.
- leanXMSS is stateful: a key has up to `2^32` leaf indices, and must never sign two messages at the same one. Persist a high-water leaf index next to the key and advance it before publishing a signature.
- Building a leanXMSS key (`generate`, `fromSeed`, `fromBytes`) hashes all `2^32` one-time keys, which takes hours on one core: build it once and keep its cache (below). The build runs on one thread and can be neither interrupted nor resumed; building the cache in parts, on several threads and with checkpoints, is a coming addition.
- `XmssSecretKey.fromSeedPruned(seed, b)` builds a key with the leaf indices `0` to `2^b - 1` only (the specification's `keygen S b`), for testnets as in the example. Never use one seed with two values of `b`. A `b` above 32 and a leaf index outside the key throw `LeanPqException`.
- leanSPHINCS is stateless and deterministic: a key signs at most 130,687 messages. Building a key (`generate`, `fromSeed`, `fromBytes`) hashes the first `2^10` one-time keys of the top tree, about 629 thousand Keccak permutations, on one thread. The key keeps them, so `sign` hashes only what the signature needs.
- `toBytes()` is the key's 32-byte seed, which is secret, so `fromBytes` rebuilds the full key. Restore a pruned leanXMSS key with `fromSeedPruned` and its `b`, or from its cache.
- `cacheToBytes()` returns a leanXMSS key's cache, which is not secret: its range and the lowest level of its tree the key stores (80 MiB for the full key). `XmssSecretKey.fromCacheBytes(seed, publicKey, cache)` loads the key, pruned or not, from it instead of building the tree again, checking it against the public key. Pass a trusted public key, not one stored next to the cache: a forged root and cache could make the key reuse a one-time key.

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

try (XmssSecretKey xmss = XmssSecretKey.fromSeedPruned(seed32, 10);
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

- `aggregate(children, xmss, sphincs, leanpcsOpeningProofs)` verifies raw signatures and opening proofs before proving, takes the opening proofs of at most one statement, and takes at most 32 children within the size budget ([Proving](https://github.com/leanEthereum/leanVM/tree/main/bindings#proving)). The result proves the union of their claims and statements. `leanpcsOpeningProofs`, the raw [leanPCS](#leanpcs) opening proofs, may be left out.
- `aggregateOnly(children, xmss, sphincs, xmssClaims, sphincsClaims, leanpcsOpeningProofs, leanpcsStatements)` proves exactly the given claims and statements, in any order; each must be one the inputs cover. `leanpcsOpeningProofs` and `leanpcsStatements` may be left out together.
- `toBytes()` is the proof alone: send the claims and statements alongside it, or let the receiver rebuild them.
- `Aggregate.fromBytes(bytes, xmssClaims, sphincsClaims, leanpcsStatements)` accepts exactly those claims and statements, in any order, and throws `LeanPqException` otherwise. `leanpcsStatements` may be left out. `xmssClaims()`, `sphincsClaims()` and `leanpcsStatements()` are sorted, statements by their bytes.
- `setup` throws `LeanPqException` if the prover already runs with another thread count. See [Proving](https://github.com/leanEthereum/leanVM/tree/main/bindings#proving).

## leanPCS

leanPCS commits to `2^n` 64-bit words, `16 <= n <= 32`, and proves the value their multilinear polynomial takes at a point. It is not zero knowledge: an opening proof reveals linear functions of the words.

```java
import java.util.List;
import org.ethereum.leanpq.*;

long[] words = new long[1 << 16];
byte[] point = new byte[16 * LeanPq.LEANPCS_ELEMENT_LENGTH];
try (LeanpcsCommitted committed = LeanPq.leanpcsCommit(words)) {
    byte[] commitment = committed.commitment();
    LeanpcsOpenedClaim opened = committed.open(point); // once
    boolean valid = LeanPq.leanpcsVerify(opened.claim(), opened.openingProof());
    byte[] statement = LeanPq.leanpcsStatement(List.of(opened.claim()));

    try (Aggregate leaf = LeanPq.aggregate(List.of(), List.of(), List.of(), List.of(opened));
         Aggregate received = Aggregate.fromBytes(leaf.toBytes(), List.of(), List.of(), List.of(statement))) {
        List<byte[]> statements = received.leanpcsStatements();
    }
}
```

- Words are unsigned 64-bit integers in a `long[]`, or in a `MemorySegment` in native byte order. Bit `i` of a word is its coefficient of `x^i`, and the polynomial takes word `i` at the bits of `i`, bit 0 first.
- Claims, opening proofs, points, commitments and statements are `byte[]`. An element is 24 bytes, `c_0 + c_1 y + c_2 y^2` as `c_2`, `c_1`, `c_0`, each 8 bytes big-endian, and a point is `n` elements. A commitment is 64 bytes. A claim is `90 + 24 n` bytes: the version `1`, `n`, the commitment, the point and the value, which is its last 24 bytes, so a verifier builds it from those parts.
- `LeanpcsCommitted.open` consumes the commitment: a second call throws `LeanPqException`. A point of another length also throws, and leaves the commitment to open. The commitment holds the words and their encoding until it is opened or closed.
- `leanpcsVerify` returns `false` for an opening proof that does not prove the claim, for bytes that are not a claim, and if the verifying thread cannot start.
- A statement is the 40-byte hash of an ordered list of 1 to 16 claims, which may repeat. `leanpcsOpeningProofs` is the `LeanpcsOpenedClaim`s of at most one statement, in order: several statements are proved one per aggregation and merged as children. The size budget admits fewer beside other inputs. The result proves the statement of their claims, not the claims themselves.
- `leanpcsCommit` and `open` run on the prover's threads, under the rules of aggregation: call `setup` first to choose the thread count. `leanpcsVerify` and `leanpcsStatement` need no prover.
- A `long[]` holds fewer than `2^31` words, so `n = 31` and `n = 32` need a `MemorySegment`.

## Build and test

Needs JDK 25, Gradle 9.1 or newer and Rust (and `curl`, or the Lean toolchain: see [Build and test](../README.md#build-and-test)). From the repository root:

```sh
gradle -p bindings/java test
```

The test task builds the native library itself. Building the release jar is in [RELEASING.md](../RELEASING.md#maven-central).

## License

MIT or Apache-2.0, at your option.
