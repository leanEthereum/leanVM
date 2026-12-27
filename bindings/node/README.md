# @kevaundray/lean-pq

Node.js bindings for the leanXMSS and leanSPHINCS post-quantum signatures, their aggregation into one proof, the leanPCS polynomial commitment, and the consensus VRF tree.

## Install

<!-- x-release-please-start-version -->
```sh
npm install @kevaundray/lean-pq@0.26.0
```
<!-- x-release-please-end -->

Node.js 18.17 or newer to use it; building it from source needs 20.17 or newer (`@napi-rs/cli`'s minimum, 22.13 or newer on Node 22). Prebuilt for Linux x64 and arm64 (glibc 2.17+, musl), macOS x64 and arm64 and Windows x64; x64 needs AVX2 and PCLMULQDQ. The binary comes as an optional dependency, so `--omit=optional` leaves the package unable to load.

## Sign and verify

```js
const lpq = require('@kevaundray/lean-pq') // or: import * as lpq from '@kevaundray/lean-pq'

async function main() {
  const message = Buffer.alloc(40, 0x42)

  // A testnet key: XmssSecretKey.fromSeed(seed) and XmssSecretKey.generate() build the full key.
  const xmssKey = await lpq.XmssSecretKey.fromSeedPruned(Buffer.alloc(32, 1), 10)
  const xmssSig = await xmssKey.sign(message, 7) // at leaf index 7
  lpq.xmssVerify(xmssKey.publicKey, message, xmssSig) // throws if invalid

  const sphincsKey = await lpq.SphincsSecretKey.fromSeed(Buffer.alloc(32, 2))
  const sphincsSig = await sphincsKey.sign(message)
  lpq.sphincsVerify(sphincsKey.publicKey, message, sphincsSig)
}

main()
```

Examples below use `await` inside such an async function, or at the top level of an ES module. Named imports work: `import { aggregate, XmssSecretKey } from '@kevaundray/lean-pq'`.

- Public keys and messages are 40-byte `Buffer`s; signatures are 2264 (leanXMSS) or 6772 (leanSPHINCS) bytes. A leanXMSS signature's first four bytes are its leaf index, big-endian.
- An invalid argument to any Promise-returning call rejects it; it never throws.
- Creating a key, `sign`, `setup`, `warmMemory`, `leanpcsCommit`, `open`, `aggregate` and `Aggregate.fromBytes` return Promises and run off the event loop; `xmssVerify`, `sphincsVerify`, `leanpcsVerify` and `leanpcsStatement` are synchronous.
- If the operating system cannot supply randomness, `XmssSecretKey.generate()` and `SphincsSecretKey.generate()` reject their Promises.
- leanXMSS is stateful: a key has up to `2^32` leaf indices, and must never sign two messages at the same one. Persist a high-water leaf index next to the key and advance it before publishing a signature.
- Building a leanXMSS key (`generate`, `fromSeed`, `fromBytes`) hashes all `2^32` one-time keys, which takes hours on one core: build it once and keep its cache (below). The build runs on one thread and can be neither interrupted nor resumed; building the cache in parts, on several threads and with checkpoints, is a coming addition.
- `XmssSecretKey.fromSeedPruned(seed, b)` builds a key with the leaf indices `0` to `2^b - 1` only (the specification's `keygen S b`), for testnets as in the example. Never use one seed with two values of `b`. A `b` above 32 and a leaf index outside the key reject.
- leanSPHINCS is stateless and deterministic: a key signs at most 130,687 messages. Building a key (`generate`, `fromSeed`, `fromBytes`) hashes the first `2^10` one-time keys of the top tree, about 629 thousand Keccak permutations, on one thread. The key keeps them, so `sign` hashes only what the signature needs.
- `toBytes()` is the key's 32-byte seed, which is secret, so `fromBytes` rebuilds the full key. Restore a pruned leanXMSS key with `fromSeedPruned` and its `b`, or from its cache.
- `cacheToBytes()` returns a leanXMSS key's cache, which is not secret: its range and the lowest level of its tree the key stores (80 MiB for the full key). `XmssSecretKey.fromCacheBytes(seed, publicKey, cache)` loads the key, pruned or not, from it instead of building the tree again, checking it against the public key. Pass a trusted public key, not one stored next to the cache: a forged root and cache could make the key reuse a one-time key.

## VRF

```js
// A testnet range: VrfKey.fromSeed(seed) is the whole tree.
const vrfKey = await lpq.VrfKey.fromSeedPruned(Buffer.alloc(32, 3), 1000, 1999)
const root = vrfKey.root()
lpq.vrfVerify(root, 1500, vrfKey.proof(1500)) // throws if invalid
```

A key is a 32-byte seed. `VrfKey.fromSeed(seed)` builds the key over the full tree, whose root depends on the seed alone; it hashes all `2^32` slots, which is slow, so keep its cache (below). `VrfKey.fromSeedPruned(seed, first, last)` builds a key over the slots `first` to `last` only, both included, for testnets as in the example: its root is not the full tree's, so keep the range with the seed. A key keeps its tree from one cached layer of about `sqrt(R)` nodes up to the root, for `R` slots. A proof rebuilds the slot's subtree below that layer: about `2 sqrt(R)` permutations, plus at most 302 for each batch of 1024 secrets in that subtree. A proof is 1320 bytes: the slot's 40-byte secret, then its leaf's 32 40-byte siblings, which reveal no other secret. Building returns a Promise, which rejects for an empty range; `proof` throws for a slot outside the range. `vrfVerify` takes the slot as a number up to `Number.MAX_SAFE_INTEGER`.

`cacheToBytes()` encodes the key's cache, its range and cached layer (about `40 sqrt(R)` bytes, no secret), and `VrfKey.fromCacheBytes(seed, root, cache)` rebuilds the key from its seed and that cache without hashing the range. It returns a Promise, which rejects if the cache is malformed or does not lead to `root`.

## Aggregate

```js
const leaf = await lpq.aggregate({
  xmss: [{ publicKey: xmssKey.publicKey, message, signature: xmssSig }],
  sphincs: [{ publicKey: sphincsKey.publicKey, message, signature: sphincsSig }],
})
const root = await lpq.aggregate({ children: [leaf] })
const proof = root.toBytes()

const received = await lpq.Aggregate.fromBytes(proof, { xmss: root.xmssClaims, sphincs: root.sphincsClaims })
```

- `aggregate({ children, xmss, sphincs, leanpcsOpeningProofs })` verifies raw signatures and raw leanPCS opening proofs before proving, takes the opening proofs of at most one statement, and takes at most 32 children within the size budget ([Proving](https://github.com/leanEthereum/leanVM/tree/main/bindings#proving)). The result proves the union of their claims and statements ([leanPCS](#leanpcs)), or with `only: { xmss, sphincs, leanpcsStatements }` exactly those, in any order, each one the inputs cover; an omitted list means none.
- `toBytes()` is the proof alone: send the claims and statements alongside it, or let the receiver rebuild them.
- `Aggregate.fromBytes(data, { xmss, sphincs, leanpcsStatements })` accepts exactly those `{ publicKey, message }` claims and statements, in any order, and rejects otherwise; an omitted list means none. `xmssClaims`, `sphincsClaims` and `leanpcsStatements` are sorted.
- `setup` rejects if the prover already runs with another thread count. See [Proving](https://github.com/leanEthereum/leanVM/tree/main/bindings#proving).

## leanPCS

leanPCS commits to `2^n` 64-bit words, `16 <= n <= 32`, and proves the value their multilinear polynomial takes at a point. It is not zero knowledge: an opening proof reveals linear functions of the words.

```js
const words = BigUint64Array.from({ length: 2 ** 16 }, (_, i) => BigInt(i))
const point = Buffer.alloc(16 * 24, 1) // 16 elements of 24 bytes

const committed = await lpq.leanpcsCommit(words)
const commitment = committed.commitment() // 64 bytes
const { claim, openingProof } = await committed.open(point) // the value is claim.subarray(-24)
lpq.leanpcsVerify(claim, openingProof)

const statement = lpq.leanpcsStatement([claim]) // 40 bytes
const proven = await lpq.aggregate({ leanpcsOpeningProofs: [{ claim, openingProof }] })
await lpq.Aggregate.fromBytes(proven.toBytes(), { leanpcsStatements: [statement] })
```

- `words` is a `BigUint64Array`, and another number of words rejects. Bit `i` of a word is its coefficient of `x^i`, and the polynomial takes word `i` at the bits of `i`, bit 0 first.
- An element is 24 bytes, `c_0 + c_1 y + c_2 y^2` as `c_2`, `c_1`, `c_0`, each 8 bytes big-endian, and a point is `n` elements. A claim is `90 + 24 n` bytes: the byte `1`, the byte `n`, the commitment (64 bytes), the point, then the value, its last 24 bytes. So a verifier that holds a commitment, a point and a value builds the claim with `Buffer.concat([Buffer.from([1, n]), commitment, point, value])`.
- A commitment opens once: a second `open` rejects. A point of another length rejects and leaves it to open. A `LeanpcsCommitted` holds the words and their encoding until it is opened or garbage collected.
- `leanpcsVerify` throws for a malformed claim or an opening proof that does not verify.
- A statement is the hash of 1 to 16 claims in order, which may repeat. `leanpcsOpeningProofs` is the `{ claim, openingProof }` pairs of at most one statement, in order: several statements are proved one per aggregation and merged as children. The size budget admits fewer pairs beside other inputs. The result proves the statement of their claims, not the claims themselves, and lists its statements sorted by their bytes.
- `leanpcsCommit` and `open` run on the prover's threads, one prover call at a time: call `setup` first to choose the thread count. `leanpcsVerify` and `leanpcsStatement` need no prover.

## Build and test

Needs Node.js 20.17 or newer (22.13 or newer on Node 22) and Rust (and `curl`, or the Lean toolchain: see [Build and test](../README.md#build-and-test)). From `bindings/node`:

```sh
npm ci
npm run build
npm test
```

Publishing is in [RELEASING.md](../RELEASING.md#npm).

## License

MIT or Apache-2.0, at your option.
