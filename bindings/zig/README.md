# lean-pq Zig bindings

Zig bindings for the leanXMSS and leanSPHINCS post-quantum signatures, the leanPCS polynomial commitment, their aggregation into one proof, and the consensus VRF tree.

## Install

Needs Zig 0.16+.

<!-- x-release-please-start-version -->
```sh
version=0.26.0
zig fetch --save=lean_pq "https://github.com/leanEthereum/leanVM/releases/download/bindings-v$version/lean-pq-zig-$version.tar.gz"
```
<!-- x-release-please-end -->

In `build.zig`:

```zig
const lean_pq = b.dependency("lean_pq", .{ .target = target, .optimize = optimize });
exe.root_module.addImport("lean_pq", lean_pq.module("lean_pq"));
```

Prebuilt for Linux x86_64 and aarch64 (glibc), macOS (universal) and Windows `x86_64-windows-gnu` (not MSVC). For any other target, pass `-Dnative-dir=DIR` holding your own `liblean_pq_native.a`. Zig links a `-linux-musl` target statically, and the checker rejects the writable GOT of a static executable: set `.linkage = .dynamic` on the executable that imports `lean_pq`.

On Linux `x86_64` and `aarch64`, leanXMSS and leanSPHINCS verification run machine code whose instructions are proved in Lean (see [Verified leanSPHINCS notes](https://github.com/leanEthereum/leanVM/tree/main/bindings#verified-leansphincs-notes-linux)), and the final link must keep them as they are. On `x86_64`, `lld` keeps them in a release build (`-Doptimize=ReleaseSafe`, `ReleaseFast` or `ReleaseSmall`); a Debug build links with Zig's own linker, whose GOT is not read-only, and the checker rejects it. On `aarch64`, `lld` rewrites their `adrp` and `add` pairs to `nop` and `adr`, and Zig rejects `-Wl,--no-relax`. Zig's own linker keeps them: on Linux `aarch64`, set `exe.use_lld = false` on the executable that imports `lean_pq`, as this package's `build.zig` does for its tests. Check the executable with both `check-linked-elf-x64 --wrappers checked` and `check-linked-elf-xmss-x64 --wrappers checked` (`check-linked-elf-arm` and `check-linked-elf-xmss-arm` on `aarch64`), built in `formal/Proofs/lean_sig_asm` (`lake build check-linked-elf-x64 check-linked-elf-xmss-x64 check-linked-elf-arm check-linked-elf-xmss-arm`).

## Example

```zig
const std = @import("std");
const lpq = @import("lean_pq");

pub fn main() !void {
    const message: lpq.Message = [_]u8{0x42} ** 40;

    // A testnet key: fromSeed(seed) builds the full key.
    var xmss_key = try lpq.XmssSecretKey.fromSeedPruned([_]u8{0x01} ** 32, 10);
    defer xmss_key.deinit();
    const xmss_signature = try xmss_key.sign(message, 7);
    try lpq.xmssVerify(try xmss_key.publicKey(), message, &xmss_signature);
    var other_message = message;
    other_message[0] ^= 1;
    try std.testing.expectError(error.InvalidSignature, lpq.xmssVerify(try xmss_key.publicKey(), other_message, &xmss_signature));

    var sphincs_key = try lpq.SphincsSecretKey.fromSeed([_]u8{0x02} ** 32);
    defer sphincs_key.deinit();
    const sphincs_signature = try sphincs_key.sign(message);
    try lpq.sphincsVerify(try sphincs_key.publicKey(), message, &sphincs_signature);

    var vrf_key = try lpq.VrfKey.initPruned([_]u8{0x03} ** 32, 1000, 1999); // a testnet range: VrfKey.init(seed) is the whole tree
    defer vrf_key.deinit();
    const vrf_root = try vrf_key.root();
    try lpq.vrfVerify(vrf_root, 1500, &try vrf_key.proof(1500));
}
```

- Public keys and messages are 40 bytes; signatures are 2264 (`XmssSignature`) or 6772 (`SphincsSignature`) bytes. A leanXMSS signature's first four bytes are its leaf index, big-endian.
- leanXMSS is stateful: a key has up to `2^32` leaf indices, and must never sign two messages at the same one. Persist a high-water leaf index next to the key and advance it before publishing a signature.
- Building a leanXMSS key (`generate`, `fromSeed`, `fromBytes`) hashes all `2^32` one-time keys, which takes hours on one core: build it once and keep its cache (below). The build runs on one thread and can be neither interrupted nor resumed; building the cache in parts, on several threads and with checkpoints, is a coming addition.
- `XmssSecretKey.fromSeedPruned(seed, b)` builds a key with the leaf indices `0` to `2^b - 1` only (the specification's `keygen S b`), for testnets as in the example. Never use one seed with two values of `b`. A `b` above 32 and a leaf index outside the key are `error.NativeFailure`.
- leanSPHINCS is stateless and deterministic: a key signs at most 130,687 messages. Building a key (`generate`, `fromSeed`, `fromBytes`) hashes the first `2^10` one-time keys of the top tree, about 629 thousand Keccak permutations, on one thread. The key keeps them, so `sign` hashes only what the signature needs.
- `toBytes()` is the key's 32-byte seed, which is secret, so `fromBytes` rebuilds the full key. Restore a pruned leanXMSS key with `fromSeedPruned` and its `b`, or from its cache.
- `XmssSecretKey.cacheToBytes(allocator)` returns the key's cache, which is not secret: its range and the lowest level of its tree the key stores (80 MiB for the full key). `XmssSecretKey.fromCacheBytes(seed, public_key, cache)` loads the key, pruned or not, from it instead of building the tree again, checking it against the public key. Pass a trusted public key, not one stored next to the cache: a forged root and cache could make the key reuse a one-time key.
- Each `XmssSecretKey`, `SphincsSecretKey`, `VrfKey`, `LeanpcsCommitted` and `Aggregate` owns a native handle its copies share: call `deinit` on one copy, exactly once, then use none. Returned slices belong to the allocator you pass.
- A bad signature or VRF proof returns `error.InvalidSignature`. After `error.InvalidSignature`, `error.InvalidOpeningProof`, `error.NativeFailure` or `error.NativePanic`, call `lastError` once on the same thread to get the native message. Errors detected in Zig, such as `error.TooManyChildren`, do not set a native message.

## Aggregate

With the keys and signatures above:

```zig
const allocator = std.heap.page_allocator;

var leaf = try lpq.Aggregate.create(&.{}, &.{.{
    .public_key = try xmss_key.publicKey(),
    .message = message,
    .signature = xmss_signature,
}}, &.{.{
    .public_key = try sphincs_key.publicKey(),
    .message = message,
    .signature = sphincs_signature,
}}, &.{});
defer leaf.deinit();
var root = try lpq.Aggregate.create(&.{&leaf}, &.{}, &.{}, &.{});
defer root.deinit();

const encoded = try root.toBytes(allocator);
defer allocator.free(encoded);
var received = try lpq.Aggregate.fromBytes(encoded, &.{.{
    .public_key = try xmss_key.publicKey(),
    .message = message,
}}, &.{.{
    .public_key = try sphincs_key.publicKey(),
    .message = message,
}}, &.{});
defer received.deinit();
```

- `Aggregate.create` verifies raw signatures first and takes at most `max_children` (32) children within the size budget ([Proving](https://github.com/leanEthereum/leanVM/tree/main/bindings#proving)), which it neither consumes nor retains.
- The last argument of `Aggregate.create` holds the raw [leanPCS](#leanpcs) opening proofs of at most one statement. Zig has no default arguments: pass `&.{}` for none, and likewise for the lists of `createOnly` and `fromBytes`.
- `Aggregate.createOnly` takes the claims and leanPCS statements the result proves too, in any order; each must be one the inputs cover.
- `toBytes` is the proof alone: send the claims (`xmssClaims`, `sphincsClaims`) and statements (`leanpcsStatements`) alongside it.
- `Aggregate.fromBytes` takes the claims and statements in any order (a repeat counts once) and fails with `error.NativeFailure` for any other set, so every `Aggregate` is proven.
- `setup(threads)` fails if the prover already runs with another thread count. See [Proving](https://github.com/leanEthereum/leanVM/tree/main/bindings#proving).
- A process forked after the prover started cannot aggregate.

## leanPCS

leanPCS commits to `2^n` 64-bit words, `16 <= n <= 32`, and proves the value their multilinear polynomial takes at a point. It is not zero knowledge: an opening proof reveals linear functions of the words. With the imports above:

```zig
const leanpcs_allocator = std.heap.page_allocator;
const words = try leanpcs_allocator.alloc(u64, 1 << 16);
defer leanpcs_allocator.free(words);
for (words, 0..) |*word, i| word.* = i;

var committed = try lpq.LeanpcsCommitted.commit(words);
defer committed.deinit();
const commitment = try committed.commitment();
const point = [_]u8{0x07} ** (16 * lpq.leanpcs_element_len);
const opened = try committed.open(leanpcs_allocator, &point);
defer leanpcs_allocator.free(opened.claim);
defer leanpcs_allocator.free(opened.opening_proof);
try lpq.leanpcsVerify(opened.claim, opened.opening_proof);
try std.testing.expectEqualSlices(u8, &commitment, opened.claim[2..][0..lpq.leanpcs_commitment_len]);

const statement = try lpq.leanpcsStatement(&.{opened.claim});
var leanpcs_leaf = try lpq.Aggregate.create(&.{}, &.{}, &.{}, &.{opened});
defer leanpcs_leaf.deinit();
const leanpcs_encoded = try leanpcs_leaf.toBytes(leanpcs_allocator);
defer leanpcs_allocator.free(leanpcs_encoded);
var leanpcs_received = try lpq.Aggregate.fromBytes(leanpcs_encoded, &.{}, &.{}, &.{statement});
defer leanpcs_received.deinit();
```

- Words are a `[]const u64`, which `commit` copies. Bit `i` of a word is its coefficient of `x^i`, and the polynomial takes word `i` at the bits of `i`, bit 0 first.
- An element is 24 bytes, `c_0 + c_1 y + c_2 y^2` as `c_2`, `c_1`, `c_0`, each 8 bytes big-endian, and a point is `n` elements. A claim is `90 + 24 n` bytes: the version (`1`), `n`, the commitment (64), the point (`24 n`) and the value (its last 24). A verifier builds the claim it expects by concatenating them in that order. A commitment is a `LeanpcsCommitment` (64 bytes) and a statement a `LeanpcsStatement` (40 bytes).
- A `LeanpcsCommitted` opens once: a later `open` is `error.NativeFailure`, while a point of another length leaves it to open. It holds the words and their encoding until it is opened or `deinit`ed: `deinit` it once, opened or not.
- `leanpcsVerify` returns `error.InvalidOpeningProof` for a malformed claim or an opening proof that does not prove it.
- A statement (`leanpcsStatement`) is the hash of an ordered list of 1 to 16 claims, repeats counted. `leanpcs_opening_proofs` takes the `LeanpcsOpenedClaim`s of at most one statement, in order: several statements are proved one per aggregation and merged as children. The size budget admits fewer beside other inputs. The result proves the statement of their claims, not the claims themselves; `leanpcsStatements` returns them sorted by their bytes.
- `commit` and `open` run on the prover's threads, under the rules of an aggregation: call `setup` first to choose their number. `leanpcsVerify` and `leanpcsStatement` do not use the prover.
- `open` returns a `LeanpcsOpenedClaim`, whose two slices belong to the allocator you pass. `create`, `createOnly` and `leanpcsStatement` encode their lists in memory of `std.heap.c_allocator`.

## VRF

A key is a 32-byte seed. `VrfKey.init(seed)` builds the key over the full tree, whose root depends on the seed alone; it hashes all `2^32` slots, which is slow, so keep its cache (below). `VrfKey.initPruned(seed, first, last)` builds a key over the slots `first` to `last` only, both included, for testnets as in the example: its root is not the full tree's, so keep the range with the seed. A key keeps its tree from one cached layer of about `sqrt(R)` nodes up to the root, for `R` slots. A proof rebuilds the slot's subtree below that layer: about `2 sqrt(R)` permutations, plus at most 302 for each batch of 1024 secrets in that subtree. A proof is 1320 bytes: the slot's 40-byte secret, then its leaf's 32 40-byte siblings, which reveal no other secret. An empty range and a slot outside the range fail with `error.NativeFailure`.

`cacheToBytes(allocator)` encodes the key's cache, its range and cached layer (about `40 sqrt(R)` bytes, no secret), and `VrfKey.fromCacheBytes(seed, root, cache)` rebuilds the key from its seed and that cache without hashing the range, failing if the cache does not lead to `root`.

## Build from source

Needs Rust (and `curl`, or the Lean toolchain: see [Build and test](../README.md#build-and-test)), [Zig](https://ziglang.org/) 0.15.2 to stage the archive, and Zig 0.16+ to build. From the repository root, on Linux x86_64:

```sh
rustup target add x86_64-unknown-linux-gnu
rustup component add llvm-tools
cargo install cargo-zigbuild --locked
sh bindings/native/scripts/stage-static.sh x86_64-unknown-linux-gnu bindings/zig/.native
cd bindings/zig && zig build test -Dnative-dir=.native
```

Other platforms stage `aarch64-unknown-linux-gnu`, `universal2-apple-darwin` (on macOS, with both Apple Rust targets) or `x86_64-pc-windows-gnu`.

Then pass that directory as `-Dnative-dir`, or as an absolute `.@"native-dir"` to `b.dependency`.

## License

MIT or Apache-2.0, at your option.
