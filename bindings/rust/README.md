# lean-pq

The Rust facade that the Python, Node.js, Java, .NET, Go, Zig and Nim bindings wrap: leanXMSS and leanSPHINCS signatures, their aggregation, and the consensus VRF tree. It is internal and unpublished; Rust code uses [`lean_vm`](../README.md#install) directly.

## Sign and verify

```rust
use lean_pq::{sphincs, xmss};

let message = [0x42; 40];

let xmss_key = xmss::SecretKey::pruned([0x01; 32], 0..=1023)?; // a testnet key: from_seed(seed) is the specification's
let signature = xmss_key.sign(&message, 7)?;
xmss_key.public_key().verify(&message, &signature)?;

let sphincs_key = sphincs::SecretKey::from_seed([0x02; 32]);
let signature = sphincs_key.sign(&message);
sphincs_key.public_key().verify(&message, &signature)?;
# Ok::<(), lean_pq::Error>(())
```

- Public keys and messages are 40 bytes; signatures are 2264 (leanXMSS) or 6772 (leanSPHINCS) bytes. A leanXMSS signature's first four bytes are its leaf index, big-endian, which `xmss::Signature::leaf_index()` returns.
- leanXMSS is stateful: a key has `2^32` leaf indices, and must never sign two messages at the same one. Persist a high-water leaf index next to the key and advance it before publishing a signature.
- Building a leanXMSS key (`generate`, `from_seed`, `from_bytes`) hashes all `2^32` one-time keys, which takes hours on one core: build it once and keep its cache (below). The build runs on one thread and can be neither interrupted nor resumed; building the cache in parts, on several threads and with checkpoints, is a coming addition.
- `xmss::SecretKey::pruned(seed, first..=last)` builds a key over those leaf indices only, for testnets and custom setups as in the example: its public key is not the specification's, so keep the range with the seed. An empty range and a leaf index outside the range are errors.
- leanSPHINCS is stateless; a key signs at most `sphincs::SIGNATURE_LIMIT` (130,687) messages. Building a key (`generate`, `from_seed`, `from_bytes`) hashes the first `2^10` one-time keys of the top tree, about 629 thousand Keccak permutations. The key keeps them, so `sign` hashes only what the signature needs.
- `to_bytes()` is the key's 32-byte seed, which is secret, so `from_bytes` rebuilds the specification's key. Restore a pruned leanXMSS key with `xmss::SecretKey::pruned` and its range, or from its cache.
- `xmss::SecretKey::cache_to_bytes()` returns the key's cache, which is not secret: its range and the lowest level of its tree the key stores (80 MiB for the specification's key). `xmss::SecretKey::from_cache_bytes(seed, &public_key, &cache)` loads the key, pruned or not, from it instead of building the tree again, checking it against the public key. Pass the authentic public key, never a copy stored beside the cache: the check does not tie the root to the seed, and a forged root makes the key sign again at a one-time key it already used.
- `xmss::SecretKey::from_cache_file(seed, &public_key, path, offset, next_leaf)` loads the key from that cache in a file, the cache's bytes starting at `offset`, and keeps the file open. The key keeps in memory only the levels of its tree from level 20 up (about 160 KiB for the specification's key), and reads the `2^10` nodes of the file under a node of level 20 when it first signs under it. `sign` then fails when the file can no longer be read or changed since the key was loaded: a changed file gives no signature, never a signature at a one-time key already used. With `Some(next_leaf)`, the first signature there reads no file.
- `xmss::SecretKey::prepare(leaf_index)` does ahead the work of a signature that does not depend on the message: call it for the next leaf index after signing, out of the way of the next signature. The signature is the same with or without it.

## VRF

```rust
use lean_pq::vrf;

let key = vrf::Key::pruned([0x03; 32], 1000..=1999)?; // a testnet range: Key::new(seed) is the whole tree
let root = key.root();
vrf::verify(&root, 1500, &key.proof(1500)?)?;
# Ok::<(), lean_pq::Error>(())
```

A key is a 32-byte seed. `Key::new(seed)` builds the key over the full tree, whose root depends on the seed alone; it hashes all `2^32` slots, which is slow, so keep its cache (below). `Key::pruned(seed, first..=last)` builds a key over the slots `first` to `last` only, both included, for testnets as in the example: its root is not the full tree's, so keep the range with the seed. A key keeps its tree from one cached layer of about `sqrt(R)` nodes up to the root, for `R` slots. A proof rebuilds the slot's subtree below that layer: about `2 sqrt(R)` permutations, plus at most 302 for each batch of 1024 secrets in that subtree. A proof is 1320 bytes: the slot's 40-byte secret, then its leaf's 32 40-byte siblings, which reveal no other secret. An empty range and a slot outside the range are errors.

`Key::cache_to_bytes()` encodes the key's cache, its range and cached layer (about `40 sqrt(R)` bytes, no secret), and `Key::from_cache_bytes(seed, &root, &cache)` rebuilds the key from its seed and that cache without hashing the range, failing if the cache does not lead to `root`.

## Aggregate

Aggregation is the default `aggregation` feature; without it the crate only signs, verifies and builds VRF trees.

```rust,no_run
use lean_pq::{aggregate, sphincs, xmss, Aggregate};

let message = [0x42; 40];
let xmss_key = xmss::SecretKey::pruned([0x01; 32], 0..=1023)?;
let sphincs_key = sphincs::SecretKey::from_seed([0x02; 32]);

let leaf = aggregate(
    &[],
    &[(xmss_key.public_key(), message, xmss_key.sign(&message, 7)?)],
    &[(sphincs_key.public_key(), message, sphincs_key.sign(&message))],
)?;
let root = aggregate(&[&leaf], &[], &[])?;

let received = Aggregate::from_bytes(&root.to_bytes(), &root.xmss_claims(), &root.sphincs_claims())?;
assert_eq!(received.xmss_claims(), root.xmss_claims());
# Ok::<(), lean_pq::Error>(())
```

- `aggregate` verifies raw signatures before proving and takes at most `MAX_CHILDREN` (32) children within the size budget ([Proving](../README.md#proving)). The result proves the union of their claims.
- `aggregate_only` takes the claims the result proves too, in any order; each must be one the inputs cover.
- `to_bytes` is the proof alone: send the claims alongside it, or let the receiver rebuild them.
- `Aggregate::from_bytes` accepts exactly the claims passed, in any order, and fails otherwise.
- `setup(threads)`: see [Proving](../README.md#proving). A process forked after the prover started cannot aggregate.

## Build and test

From `bindings/`:

```sh
cargo test --release -p lean-pq
```

## License

MIT or Apache-2.0, at your option.
