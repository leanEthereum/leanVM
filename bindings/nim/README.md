# lean-pq Nim bindings

Nim bindings for the leanXMSS and leanSPHINCS post-quantum signatures, the leanPCS polynomial commitment, data-availability (DA) blobs, their aggregation into one proof, and the consensus VRF tree.

## Install

Needs Nim 2.4.4+. In your `.nimble`:

<!-- x-release-please-start-version -->
```nim
requires "https://github.com/leanEthereum/leanVM?subdir=bindings/nim#bindings-v0.28.0"
```
<!-- x-release-please-end -->

Or from the command line:

<!-- x-release-please-start-version -->
```sh
nimble install "https://github.com/leanEthereum/leanVM?subdir=bindings/nim#bindings-v0.28.0"
```
<!-- x-release-please-end -->

With [nimbus-build-system](https://github.com/status-im/nimbus-build-system), vendor the tag as a submodule and add `--path:"vendor/leanVM/bindings/nim"` to `config.nims`:

<!-- x-release-please-start-version -->
```sh
git submodule add https://github.com/leanEthereum/leanVM vendor/leanVM
git -C vendor/leanVM checkout bindings-v0.28.0
```
<!-- x-release-please-end -->

The package depends on [`results`](https://github.com/arnetheduck/nim-results); with nimbus-build-system, vendor it too.

The first build downloads the prebuilt archive with curl, for Linux x86_64 and aarch64 (glibc), macOS (universal) and Windows x86_64 (MinGW-w64 gcc, not `--cc:vcc`), so no Rust is needed. For other targets or offline builds, pass `-d:leanPqNativeDir=DIR` holding your own `liblean_pq_native.a`.

## Example

```nim
import lean_pq

proc main() =
  var
    message: LeanPqMessage
    seed: LeanPqSeed
  message[0] = 0x42
  seed[0] = 0x01

  let
    xmssKey = XmssSecretKey.fromSeedPruned(seed, 10).expect("key") # a testnet key: fromSeed(seed) builds the full key
    xmssPublicKey = xmssKey.publicKey().expect("public key")
    xmssSignature = xmssKey.sign(message, 7).expect("signature")
  doAssert xmssVerify(xmssPublicKey, message, xmssSignature)
  var otherMessage = message
  otherMessage[0] = 0x43
  doAssert not xmssVerify(xmssPublicKey, otherMessage, xmssSignature)

  let
    sphincsKey = SphincsSecretKey.generate().expect("key")
    sphincsPublicKey = sphincsKey.publicKey().expect("public key")
    sphincsSignature = sphincsKey.sign(message).expect("signature")
  doAssert sphincsVerify(sphincsPublicKey, message, sphincsSignature)

  seed[0] = 0x03
  let
    vrfKey = VrfKey.initPruned(seed, 1000, 1999).expect("key") # a testnet range: VrfKey.init(seed) is the whole tree
    vrfRoot = vrfKey.root().expect("root")
  doAssert vrfVerify(vrfRoot, 1500, vrfKey.proof(1500).expect("proof"))

  # Handles are freed when collected; `close` frees them now.
  xmssKey.close()
  doAssert xmssKey.sign(message, 8).isErr()

main()
```

- Public keys and messages are 40 bytes; signatures are 2264 (`XmssSignature`) or 6772 (`SphincsSignature`) bytes. A leanXMSS signature's first four bytes are its leaf index, big-endian.
- leanXMSS is stateful: a key has up to `2^32` leaf indices, and must never sign two messages at the same one. Persist a high-water leaf index next to the key and advance it before publishing a signature.
- Building a leanXMSS key (`generate`, `fromSeed`, `fromBytes`) hashes all `2^32` one-time keys, which takes hours on one core: build it once and keep its cache (below). The build runs on one thread and can be neither interrupted nor resumed; building the cache in parts, on several threads and with checkpoints, is a coming addition.
- `XmssSecretKey.fromSeedPruned(seed, b)` builds a key with the leaf indices `0` to `2^b - 1` only (the specification's `keygen S b`), for testnets as in the example. Never use one seed with two values of `b`. A `b` above 32 and a leaf index outside the key are errors.
- leanSPHINCS is stateless and deterministic: a key signs at most 130,687 messages. Building a key (`generate`, `fromSeed`, `fromBytes`) hashes the first `2^10` one-time keys of the top tree, about 629 thousand Keccak permutations, on one thread. The key keeps them, so `sign` hashes only what the signature needs.
- `toBytes()` is the key's 32-byte seed, which is secret, so `fromBytes` rebuilds the full key. Restore a pruned leanXMSS key with `fromSeedPruned` and its `b`, or from its cache.
- `XmssSecretKey.cacheToBytes()` returns the key's cache in ERC-8519's format, which is not secret: its range and the lowest level of its tree the key stores (10 MiB for the full key). `XmssSecretKey.fromCacheBytes(seed, publicKey, cache)` loads the key, pruned or not, from it instead of building the tree again, checking it against the public key. Pass a trusted public key, not one stored next to the cache: a forged root and cache could make the key reuse a one-time key.
- Fallible calls return `Result[T, string]` from [`results`](https://github.com/arnetheduck/nim-results); verification returns `bool`. Modules are `{.push raises: [], gcsafe.}` and build under `--mm:refc` and `--mm:orc`.
- Every later call on a closed value returns an error. Do not `close` a value while another thread uses it.

## Aggregate

With the keys and signatures above:

```nim
let
  leaf = LeanPqAggregate.init(
    1, # rate 1/2: faster
    xmss = [XmssSignedMessage(
      publicKey: xmssPublicKey, message: message, signature: xmssSignature)],
    sphincs = [SphincsSignedMessage(
      publicKey: sphincsPublicKey, message: message, signature: sphincsSignature)],
  ).expect("leaf")
  root = LeanPqAggregate.init(4, [leaf]).expect("root") # rate 1/16: smaller
  encoded = root.toBytes().expect("bytes")
  received = LeanPqAggregate.fromBytes(
    encoded,
    [LeanPqClaim(publicKey: xmssPublicKey, message: message)],
    [LeanPqClaim(publicKey: sphincsPublicKey, message: message)],
  ).expect("verifies")
doAssert received.xmssClaims().expect("claims").len == 1
```

- `LeanPqAggregate.init` verifies raw signatures first and takes at most `MaxAggregateChildren` (32) children within the size budget ([Proving](https://github.com/leanEthereum/leanVM/tree/main/bindings#proving)), which it neither consumes nor closes.
- `LeanPqAggregate.init` also takes raw [leanPCS](#leanpcs) opening proofs, in its argument `leanpcsOpeningProofs`.
- The first argument, `logInvRate` (1 to 4), sets the proof's rate to `2^-logInvRate`: higher gives a smaller proof but slower proving and more memory.
- `LeanPqBlobMatrix.init(blobs)` encodes and commits to 1 to 32 blobs of 131072 bytes each. Passed as `blobs`, the aggregation proves them encoded and carries their 40-byte DA commitment (`daCommitment`), which `fromBytes` takes as `daCommitment = Opt.some(...)`.
- `LeanPqAggregate.initOnly` takes the claims and leanPCS statements the result proves too, in any order; each must be one the inputs cover. It also takes the `daCommitment` to carry: none, or the blobs' when there are `blobs`, and otherwise a child's.
- `toBytes` is the proof alone: send the claims (`xmssClaims`, `sphincsClaims`), statements (`leanpcsStatements`) and DA commitment (`daCommitment`) alongside it.
- `LeanPqAggregate.fromBytes` takes the claims and statements in any order (a repeat counts once) and fails for any other set or DA commitment, so every `LeanPqAggregate` is proven.
- `leanPqSetup(threads)` fails if the prover already runs with another thread count. See [Proving](https://github.com/leanEthereum/leanVM/tree/main/bindings#proving).
- A process forked after the prover started cannot aggregate, commit or open.

## leanPCS

leanPCS commits to `2^n` 64-bit words and proves the value their multilinear polynomial takes at a point. [leanPCS](https://github.com/leanEthereum/leanVM/tree/main/bindings#leanpcs) gives the limits, the bytes of each value and the rules of aggregation.

```nim
import lean_pq

proc main() =
  var words = newSeq[uint64](1 shl 16)
  for i in 0 ..< words.len:
    words[i] = uint64(i)
  # 16 elements of 24 bytes: any bytes of this length are a point.
  let point = newSeq[byte](16 * LeanpcsElementLen)

  let
    committed = leanpcsCommit(words).expect("commit")
    commitment = committed.commitment().expect("commitment")
    (claim, openingProof) = committed.open(point).expect("opening proof")
  doAssert leanpcsVerify(claim, openingProof)
  doAssert claim[2 ..< 2 + LeanpcsCommitmentLen] == commitment
  doAssert committed.open(point).isErr() # a commitment opens once

  let
    statement = leanpcsStatement([claim]).expect("statement")
    leaf = LeanPqAggregate.init(2, leanpcsOpeningProofs = [(claim: claim, openingProof: openingProof)]).expect("leaf")
    received = LeanPqAggregate.fromBytes(
      leaf.toBytes().expect("bytes"), leanpcsStatements = [statement]).expect("verifies")
  doAssert received.leanpcsStatements().expect("statements") == @[statement]

main()
```

- `leanpcsCommit` copies the words.
- A `LeanpcsCommitted` opens once, and a point of another length is refused and leaves it to open.
- `leanpcsVerify` returns `false` for an opening proof that does not prove the claim and for bytes that are not a claim.
- `leanpcsOpeningProofs` takes the `LeanpcsOpenedClaim`s of one statement, in order.

## VRF

A key is a 32-byte seed. `VrfKey.init(seed)` builds the key over the full tree, whose root depends on the seed alone; it hashes all `2^32` slots, which is slow, so keep its cache (below). `VrfKey.initPruned(seed, first, last)` builds a key over the slots `first` to `last` only, both included, for testnets as in the example: its root is not the full tree's, so keep the range with the seed. A key keeps its tree from one cached layer of about `sqrt(R)` nodes up to the root, for `R` slots. A proof rebuilds the slot's subtree below that layer: about `2 sqrt(R)` permutations, plus at most 302 for each batch of 1024 secrets in that subtree. A proof is 1320 bytes: the slot's 40-byte secret, then its leaf's 32 40-byte siblings, which reveal no other secret. An empty range and a slot outside the range return an error.

`cacheToBytes()` encodes the key's cache in ERC-8519's format, its range and cached layer (about `40 sqrt(R)` bytes, no secret), and `VrfKey.fromCacheBytes(seed, root, cache)` rebuilds the key from its seed and that cache without hashing the range, failing if the cache does not lead to `root`.

## Build from source

Needs Rust (and `curl`, or the Lean toolchain: see [Build and test](../README.md#build-and-test)) and [Zig](https://ziglang.org/) 0.15.2. From the repository root, on Linux x86_64:

```sh
rustup target add x86_64-unknown-linux-gnu
rustup component add llvm-tools
cargo install cargo-zigbuild --locked
version=$(sed -n 's/^  leanPqVersion = "\([^"]*\)".*/\1/p' bindings/nim/lean_pq/abi.nim)
sh bindings/native/scripts/stage-static.sh x86_64-unknown-linux-gnu "bindings/nim/native/$version/x86_64-linux-gnu"
cd bindings/nim && nimble test -d:leanPqNativeUrl=file:///nonexistent
```

The build links `native/<version>/<target>/liblean_pq_native.a`, `<version>` being `leanPqVersion` in `lean_pq/abi.nim`, and downloads it only if it is missing: the unusable URL makes a missing archive fail the build. Other platforms stage `aarch64-unknown-linux-gnu` into `native/<version>/aarch64-linux-gnu`, `universal2-apple-darwin` into `native/<version>/universal-macos` (on macOS), and `x86_64-pc-windows-gnu` into `native/<version>/x86_64-windows-gnu`.

Then build your program with `-d:leanPqNativeDir=DIR`, the absolute path of that directory.

## License

MIT or Apache-2.0, at your option.
