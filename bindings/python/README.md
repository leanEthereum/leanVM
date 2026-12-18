# py-lean-pq

Python bindings for the leanXMSS and leanSPHINCS post-quantum signatures, their aggregation into one proof, and the consensus VRF tree.

## Install

<!-- x-release-please-start-version -->
```bash
pip install py-lean-pq==0.25.0
```
<!-- x-release-please-end -->

Python 3.11 or newer. Wheels for Linux x86_64 and aarch64 (glibc, musl), macOS arm64, and Windows x86_64 and arm64; x86_64 needs AVX2 and PCLMULQDQ. Elsewhere pip builds the source distribution, which carries the compiled guest: it needs Rust, not Lean.

## Sign and verify

```python
import py_lean_pq as lpq

message = b"\x42" * 40

# A testnet key: XmssSecretKey.from_seed(seed) and XmssSecretKey.generate() are the specification's.
xmss_key = lpq.XmssSecretKey.from_seed_pruned(b"\x01" * 32, 0, 1023)
xmss_sig = xmss_key.sign(message, 7)  # at leaf index 7
lpq.xmss_verify(xmss_key.public_key, message, xmss_sig)  # raises LeanPqError if invalid

sphincs_key = lpq.SphincsSecretKey.from_seed(b"\x02" * 32)
sphincs_sig = sphincs_key.sign(message)
lpq.sphincs_verify(sphincs_key.public_key, message, sphincs_sig)
```

- Public keys and messages are 40 bytes; signatures are 2264 (leanXMSS) or 6772 (leanSPHINCS) bytes. A leanXMSS signature's first four bytes are its leaf index, big-endian.
- leanXMSS is stateful: a key has `2^32` leaf indices, and must never sign two messages at the same one. Persist a high-water leaf index next to the key and advance it before publishing a signature.
- Building a leanXMSS key (`generate`, `from_seed`, `from_bytes`) hashes all `2^32` one-time keys, which takes hours on one core: build it once and keep its cache (below). The build runs on one thread and can be neither interrupted nor resumed; building the cache in parts, on several threads and with checkpoints, is a coming addition.
- `XmssSecretKey.from_seed_pruned(seed, first, last)` builds a key over the leaf indices `first` to `last` only, both included, for testnets and custom setups as in the example: its public key is not the specification's, so keep the range with the seed. An empty range and a leaf index outside the range raise `LeanPqError`.
- leanSPHINCS is stateless and deterministic: a key signs at most 130,687 messages. Building a key (`generate`, `from_seed`, `from_bytes`) hashes the first `2^10` one-time keys of the top tree, about 629 thousand Keccak permutations, on one thread. The key keeps them, so `sign` hashes only what the signature needs.
- `to_bytes()` is the key's 32-byte seed, which is secret, so `from_bytes` rebuilds the specification's key. Restore a pruned leanXMSS key with `from_seed_pruned` and its range, or from its cache.
- `cache_to_bytes()` returns a leanXMSS key's cache, which is not secret: its range and the lowest level of its tree the key stores (80 MiB for the specification's key). `XmssSecretKey.from_cache_bytes(seed, public_key, cache)` loads the key, pruned or not, from it instead of building the tree again, checking it against the public key. Pass the authentic public key, never a copy stored beside the cache: the check does not tie the root to the seed, and a forged root makes the key sign again at a one-time key it already used.
- A wrong input length or an invalid key cache raises `ValueError`, and a leaf index that does not fit an unsigned 32-bit integer raises `OverflowError`; other failures, including a signature that does not verify, raise `LeanPqError`. Every call that signs, verifies or aggregates releases the GIL.

## Aggregate

```python
leaf = lpq.aggregate(
    xmss=[(xmss_key.public_key, message, xmss_sig)],
    sphincs=[(sphincs_key.public_key, message, sphincs_sig)],
)
root = lpq.aggregate(children=[leaf])
proof = root.to_bytes()

received = lpq.Aggregate.from_bytes(proof, root.xmss_claims, root.sphincs_claims)
```

- `aggregate(children=(), xmss=(), sphincs=())` verifies raw signatures before proving and takes at most 32 children within the size budget ([Proving](https://github.com/leanEthereum/leanVM/tree/main/bindings#proving)). The result proves the union of their claims, or with `xmss_claims` or `sphincs_claims` exactly those claims, in any order, each one the inputs cover; an omitted list means none.
- `to_bytes()` is the proof alone: send the claims alongside it, or let the receiver rebuild them.
- `Aggregate.from_bytes(data, xmss_claims=(), sphincs_claims=())` accepts exactly those `(public_key, message)` claims, in any order, and raises `LeanPqError` otherwise. `xmss_claims` and `sphincs_claims` are sorted lists.
- `setup` raises `LeanPqError` if the prover already runs with another thread count. See [Proving](https://github.com/leanEthereum/leanVM/tree/main/bindings#proving).
- A process forked after the prover started cannot aggregate: give `multiprocessing` the `spawn` or `forkserver` start method.

## VRF

```python
key = lpq.VrfKey.from_seed_pruned(b"\x03" * 32, 1000, 1999)  # a testnet range: from_seed(seed) is the whole tree
root = key.root()  # 40 bytes

proof = key.proof(1500)  # 1320 bytes: the secret, then its leaf's 32 siblings
lpq.vrf_verify(root, 1500, proof)  # raises LeanPqError if invalid
```

A key is a 32-byte seed. `VrfKey.from_seed(seed)` builds the key over the full tree, whose root depends on the seed alone; it hashes all `2^32` slots, which is slow, so keep its cache (below). `VrfKey.from_seed_pruned(seed, first, last)` builds a key over the slots `first` to `last` only, both included, for testnets as in the example: its root is not the full tree's, so keep the range with the seed. A key keeps its tree from one cached layer of about `sqrt(R)` nodes up to the root, for `R` slots. A proof rebuilds the slot's subtree below that layer: about `2 sqrt(R)` permutations, plus at most 302 for each batch of 1024 secrets in that subtree. A proof is 1320 bytes: the slot's 40-byte secret, then its leaf's 32 40-byte siblings, which reveal no other secret. Range ends and slots passed to `proof` must fit an unsigned 32-bit integer; other integer values raise `OverflowError`. Within that domain, an empty range and a slot outside the range raise `LeanPqError`.

`cache_to_bytes()` encodes the key's cache, its range and cached layer (about `40 sqrt(R)` bytes, no secret), and `VrfKey.from_cache_bytes(seed, root, cache)` rebuilds the key from its seed and that cache without hashing the range. It raises `ValueError` if the cache is malformed or does not lead to `root`.

## Build and test

Needs Rust (and the Lean toolchain: see [Build and test](../README.md#build-and-test)) and [uv](https://docs.astral.sh/uv/). From `bindings/python`:

```bash
uv run --extra dev pytest tests/ -v
uv run --extra dev python -m mypy.stubtest py_lean_pq --allowlist stubtest_allowlist.txt
```

## License

MIT or Apache-2.0, at your option.
