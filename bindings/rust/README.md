# lean-pq

The Rust facade that the Python, Node.js, Java, .NET, Go, Zig and Nim bindings wrap: leanXMSS and leanSPHINCS signatures, the leanPCS polynomial commitment, their aggregation, and the consensus VRF tree. It is internal and unpublished; Rust code uses [`lean_vm`](../README.md#install) directly.

## Sign and verify

```rust
use lean_pq::{sphincs, xmss};

let message = [0x42; 40];

let xmss_key = xmss::SecretKey::pruned([0x01; 32], 10)?; // a testnet key: from_seed(seed) builds the full key
let signature = xmss_key.sign(&message, 7)?;
xmss_key.public_key().verify(&message, &signature)?;

let sphincs_key = sphincs::SecretKey::from_seed([0x02; 32]);
let signature = sphincs_key.sign(&message);
sphincs_key.public_key().verify(&message, &signature)?;
# Ok::<(), lean_pq::Error>(())
```

- Public keys and messages are 40 bytes; signatures are 2264 (leanXMSS) or 6772 (leanSPHINCS) bytes. A leanXMSS signature's first four bytes are its leaf index, big-endian, which `xmss::Signature::leaf_index()` returns.
- leanXMSS is stateful: a key has up to `2^32` leaf indices, and must never sign two messages at the same one. Persist a high-water leaf index next to the key and advance it before publishing a signature.
- Building a leanXMSS key (`generate`, `from_seed`, `from_bytes`) hashes all `2^32` one-time keys, which takes hours on one core: build it once and keep its cache (below). The build runs on one thread and can be neither interrupted nor resumed; building the cache in parts, on several threads and with checkpoints, is a coming addition.
- `xmss::SecretKey::pruned(seed, b)` builds a key with the leaf indices `0` to `2^b - 1` only (the specification's `keygen S b`), for testnets as in the example. Never use one seed with two values of `b`. A `b` above 32 and a leaf index outside the key are errors.
- leanSPHINCS is stateless; a key signs at most `sphincs::SIGNATURE_LIMIT` (130,687) messages. Building a key (`generate`, `from_seed`, `from_bytes`) hashes the first `2^10` one-time keys of the top tree, about 629 thousand Keccak permutations. The key keeps them, so `sign` hashes only what the signature needs.
- `to_bytes()` is the key's 32-byte seed, which is secret, so `from_bytes` rebuilds the full key. Restore a pruned leanXMSS key with `xmss::SecretKey::pruned` and its `b`, or from its cache.
- `xmss::SecretKey::cache_to_bytes()` returns the key's cache in ERC-8519's format, which is not secret: its range and the lowest level of its tree the key stores (10 MiB for the full key). `xmss::SecretKey::from_cache_bytes(seed, &public_key, &cache)` loads the key, pruned or not, from it instead of building the tree again, checking it against the public key. Pass a trusted public key, not one stored next to the cache: a forged root and cache could make the key reuse a one-time key.

## VRF

```rust
use lean_pq::vrf;

let key = vrf::Key::pruned([0x03; 32], 1000..=1999)?; // a testnet range: Key::new(seed) is the whole tree
let root = key.root();
vrf::verify(&root, 1500, &key.proof(1500)?)?;
# Ok::<(), lean_pq::Error>(())
```

A key is a 32-byte seed. `Key::new(seed)` builds the key over the full tree, whose root depends on the seed alone; it hashes all `2^32` slots, which is slow, so keep its cache (below). `Key::pruned(seed, first..=last)` builds a key over the slots `first` to `last` only, both included, for testnets as in the example: its root is not the full tree's, so keep the range with the seed. A key keeps its tree from one cached layer of about `sqrt(R)` nodes up to the root, for `R` slots. A proof rebuilds the slot's subtree below that layer: about `2 sqrt(R)` permutations, plus at most 302 for each batch of 1024 secrets in that subtree. A proof is 1320 bytes: the slot's 40-byte secret, then its leaf's 32 40-byte siblings, which reveal no other secret. An empty range and a slot outside the range are errors.

`Key::cache_to_bytes()` encodes the key's cache in ERC-8519's format, its range and cached layer (about `40 sqrt(R)` bytes, no secret), and `Key::from_cache_bytes(seed, &root, &cache)` rebuilds the key from its seed and that cache without hashing the range, failing if the cache does not lead to `root`.

## Aggregate

Aggregation and leanPCS are the default `aggregation` feature; without it the crate only signs, verifies and builds VRF trees.

```rust,no_run
use lean_pq::{aggregate, sphincs, xmss, Aggregate};

let message = [0x42; 40];
let xmss_key = xmss::SecretKey::pruned([0x01; 32], 10)?;
let sphincs_key = sphincs::SecretKey::from_seed([0x02; 32]);

let leaf = aggregate(
    &[],
    &[(xmss_key.public_key(), message, xmss_key.sign(&message, 7)?)],
    &[(sphincs_key.public_key(), message, sphincs_key.sign(&message))],
    &[],
    None, // no blobs
    1,    // rate 1/2: faster
)?;
let root = aggregate(&[&leaf], &[], &[], &[], None, 4)?; // rate 1/16: smaller

let received = Aggregate::from_bytes(&root.to_bytes(), &root.xmss_claims(), &root.sphincs_claims(), &[], None)?;
assert_eq!(received.xmss_claims(), root.xmss_claims());
# Ok::<(), lean_pq::Error>(())
```

- `aggregate` verifies raw signatures and raw [leanPCS](#leanpcs) opening proofs before proving and takes at most `MAX_CHILDREN` (32) children within the size budget ([Proving](../README.md#proving)). The result proves the union of their claims and statements.
- The last argument, `log_inv_rate` (1 to 4), sets the proof's rate to `2^-log_inv_rate`: higher gives a smaller proof but slower proving and more memory.
- `aggregate_only` takes the claims, the statements and the DA commitment the result proves too, in any order; each must be one the inputs cover.
- `da::BlobMatrix::build(&blobs)` encodes 1 to 32 blobs of `da::BLOB_LEN` bytes. Passed to `aggregate`, they are proven and the result carries `commitment()` as its `da_commitment()`, which `from_bytes` takes.
- `to_bytes` is the proof alone: send the claims, the statements and the DA commitment alongside it, or let the receiver rebuild them.
- `Aggregate::from_bytes` accepts exactly the claims, the statements and the DA commitment passed, in any order, and fails otherwise.
- `setup(threads)`: see [Proving](../README.md#proving). A process forked after the prover started cannot aggregate, commit or open.

## leanPCS

```rust,no_run
use lean_pq::{aggregate, leanpcs, Aggregate};

let words: Vec<u64> = (0..1 << 16).collect(); // 2^n words, 16 <= n <= 32
let committed = leanpcs::commit(words)?;
let commitment = committed.commitment(); // 40 bytes

let point = [0; 24 * 16]; // n elements of 24 bytes each
let (claim, opening_proof) = committed.open(&point)?; // a commitment opens once
claim.verify(&opening_proof)?;

let statement = leanpcs::statement(&[claim.clone()])?; // 40 bytes
let node = aggregate(&[], &[], &[], &[(claim, opening_proof)], None, 2)?; // the opening proofs of one statement
assert_eq!(node.leanpcs_statements(), [statement]);
let received = Aggregate::from_bytes(&node.to_bytes(), &[], &[], &[statement], None)?;
# Ok::<(), lean_pq::Error>(())
```

- The bytes and the rules of aggregation: [leanPCS](../README.md#leanpcs). The limits are `leanpcs::MIN_VARIABLES`, `leanpcs::MAX_VARIABLES` and `leanpcs::MAX_CLAIMS_PER_STATEMENT`.
- `Claim::from_bytes` builds a claim from `[1, n]`, a commitment, a point and a value.
- A second `open` fails with `Error::LeanpcsOpened`, and `commitment` still answers.
- An opening proof that does not verify fails `aggregate` with `Error::InvalidLeanpcsInput`, which names its index.

## Build and test

From `bindings/`:

```sh
cargo test --release -p lean-pq
```

## License

MIT or Apache-2.0, at your option.
