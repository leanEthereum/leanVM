# py-lean-pq

Python bindings for the leanXMSS and leanSPHINCS post-quantum signatures, the leanPCS polynomial commitment, their aggregation into one proof, and the consensus VRF tree.

## Install

<!-- x-release-please-start-version -->
```bash
pip install py-lean-pq==0.26.0
```
<!-- x-release-please-end -->

Python 3.11 or newer. Wheels for Linux x86_64 and aarch64 (glibc, musl), macOS arm64, and Windows x86_64 and arm64; x86_64 needs AVX2 and PCLMULQDQ. Elsewhere pip builds the source distribution, which carries the compiled guest: it needs Rust, not Lean.

## Sign and verify

```python
import py_lean_pq as lpq

message = b"\x42" * 40

# A testnet key: XmssSecretKey.from_seed(seed) and XmssSecretKey.generate() build the full key.
xmss_key = lpq.XmssSecretKey.from_seed_pruned(b"\x01" * 32, 10)
xmss_sig = xmss_key.sign(message, 7)  # at leaf index 7
lpq.xmss_verify(xmss_key.public_key, message, xmss_sig)  # raises LeanPqError if invalid

sphincs_key = lpq.SphincsSecretKey.from_seed(b"\x02" * 32)
sphincs_sig = sphincs_key.sign(message)
lpq.sphincs_verify(sphincs_key.public_key, message, sphincs_sig)
```

- Public keys and messages are 40 bytes; signatures are 2264 (leanXMSS) or 6772 (leanSPHINCS) bytes. A leanXMSS signature's first four bytes are its leaf index, big-endian.
- leanXMSS is stateful: a key has up to `2^32` leaf indices, and must never sign two messages at the same one. Persist a high-water leaf index next to the key and advance it before publishing a signature.
- Building a leanXMSS key (`generate`, `from_seed`, `from_bytes`) hashes all `2^32` one-time keys, which takes hours on one core: build it once and keep its cache (below). The build runs on one thread and can be neither interrupted nor resumed; building the cache in parts, on several threads and with checkpoints, is a coming addition.
- `XmssSecretKey.from_seed_pruned(seed, b)` builds a key with the leaf indices `0` to `2^b - 1` only (the specification's `keygen S b`), for testnets as in the example. Never use one seed with two values of `b`. A `b` above 32 and a leaf index outside the key raise `LeanPqError`.
- leanSPHINCS is stateless and deterministic: a key signs at most 130,687 messages. Building a key (`generate`, `from_seed`, `from_bytes`) hashes the first `2^10` one-time keys of the top tree, about 629 thousand Keccak permutations, on one thread. The key keeps them, so `sign` hashes only what the signature needs.
- `to_bytes()` is the key's 32-byte seed, which is secret, so `from_bytes` rebuilds the full key. Restore a pruned leanXMSS key with `from_seed_pruned` and its `b`, or from its cache.
- `cache_to_bytes()` returns a leanXMSS key's cache, which is not secret: its range and the lowest level of its tree the key stores (80 MiB for the full key). `XmssSecretKey.from_cache_bytes(seed, public_key, cache)` loads the key, pruned or not, from it instead of building the tree again, checking it against the public key. Pass a trusted public key, not one stored next to the cache: a forged root and cache could make the key reuse a one-time key.
- A wrong input length or an invalid key cache raises `ValueError`, and a leaf index or a `b` that does not fit an unsigned 32-bit integer raises `OverflowError`; other failures, including a signature that does not verify, raise `LeanPqError`. Every call that signs, verifies, commits, opens or aggregates releases the GIL.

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

- `aggregate(children=(), xmss=(), sphincs=(), leanpcs_opening_proofs=())` verifies raw signatures and raw [leanPCS](#leanpcs) opening proofs before proving, takes the opening proofs of at most one statement, and takes at most 32 children within the size budget ([Proving](https://github.com/leanEthereum/leanVM/tree/main/bindings#proving)). The result proves the union of their claims and statements, or with `xmss_claims`, `sphincs_claims` or `leanpcs_statements` exactly those, in any order, each one the inputs cover; an omitted list means none.
- `to_bytes()` is the proof alone: send the claims and the statements alongside it, or let the receiver rebuild them.
- `Aggregate.from_bytes(data, xmss_claims=(), sphincs_claims=(), leanpcs_statements=())` accepts exactly those `(public_key, message)` claims and statements, in any order, and raises `LeanPqError` otherwise. `xmss_claims`, `sphincs_claims` and `leanpcs_statements` are sorted lists.
- `setup` raises `LeanPqError` if the prover already runs with another thread count. See [Proving](https://github.com/leanEthereum/leanVM/tree/main/bindings#proving).
- A process forked after the prover started cannot aggregate, commit or open: give `multiprocessing` the `spawn` or `forkserver` start method.

## leanPCS

leanPCS commits to `2^n` 64-bit words, `16 <= n <= 32`, and proves the value their multilinear polynomial takes at a point. It is not zero knowledge: an opening proof reveals linear functions of the words.

```python
from array import array

words = array("Q", range(1 << 16))
committed = lpq.leanpcs_commit(words)
commitment = committed.commitment()  # 64 bytes

point = bytes(24 * 16)  # n elements of 24 bytes each
claim, opening_proof = committed.open(point)
lpq.leanpcs_verify(claim, opening_proof)

statement = lpq.leanpcs_statement([claim])  # 40 bytes
node = lpq.aggregate(leanpcs_opening_proofs=[(claim, opening_proof)])
assert node.leanpcs_statements == [statement]
received = lpq.Aggregate.from_bytes(node.to_bytes(), leanpcs_statements=[statement])
```

- `words` is a one-dimensional buffer of native unsigned 64-bit integers, such as `array("Q")`, a NumPy `uint64` array or a `memoryview` cast to `"Q"`; NumPy is not required. The words are copied. A list, or a buffer of another item type, raises `TypeError` or `BufferError`, and a wrong number of words raises `ValueError`. Bit `i` of a word is its coefficient of `x^i`, and the polynomial takes word `i` at the bits of `i`, bit 0 first.
- An element is 24 bytes, `c_0 + c_1 y + c_2 y^2` as `c_2`, `c_1`, `c_0`, each 8 bytes big-endian, and a point is `n` elements. A claim is `90 + 24 n` bytes: the byte `1`, the byte `n`, the commitment (64 bytes), the point, then the value, its last 24 bytes. So a verifier that holds a commitment, a point and a value builds the claim as `bytes([1, n]) + commitment + point + value`.
- A commitment opens once: a second `open` raises `LeanPqError`. A point of another length raises `ValueError` and leaves it to open. A `LeanpcsCommitted` holds the words and their encoding until it is opened or garbage collected.
- `leanpcs_verify` raises `LeanPqError` for a malformed claim or an opening proof that does not verify.
- A statement is the hash of 1 to 16 claims in order, which may repeat. `leanpcs_opening_proofs` is the `(claim, opening_proof)` pairs of at most one statement, in order: several statements are proved one per aggregation and merged as children. The size budget admits fewer pairs beside other inputs. The result proves the statement of their claims, not the claims themselves, and lists its statements sorted by their bytes.
- `leanpcs_commit` and `open` run on the prover's threads, one prover call at a time: call `setup` first to choose the thread count. `leanpcs_verify` and `leanpcs_statement` need no prover.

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

Needs Rust (and `curl`, or the Lean toolchain: see [Build and test](../README.md#build-and-test)) and [uv](https://docs.astral.sh/uv/). From `bindings/python`:

```bash
uv run --extra dev pytest tests/ -v
uv run --extra dev python -m mypy.stubtest py_lean_pq --allowlist stubtest_allowlist.txt
```

## License

MIT or Apache-2.0, at your option.
