# lean-pq Go bindings

Go bindings for the leanXMSS and leanSPHINCS post-quantum signatures, their aggregation into one proof, and the consensus VRF tree.

## Install

<!-- x-release-please-start-version -->
```sh
go get leanvm.org/go@v0.25.0
```
<!-- x-release-please-end -->

Prebuilt for linux/amd64 and linux/arm64 (glibc), darwin/amd64 and darwin/arm64, and windows/amd64: no Rust needed.

Needs Go 1.24+ with cgo (`CGO_ENABLED=1`) and a C compiler: gcc or clang on Linux, the Xcode command line tools on macOS, [MinGW-w64](https://www.mingw-w64.org/) gcc on Windows (not MSVC).

## Linking on Linux

On Linux `amd64` and `arm64`, leanXMSS and leanSPHINCS verification run machine code whose instructions are proved in Lean (see [Verified leanSPHINCS notes](https://github.com/leanEthereum/leanVM/tree/main/bindings#verified-leansphincs-notes-linux)). The final link must keep those instructions as they are: GNU `ld` otherwise rewrites the `amd64` GOT loads to `lea`. cgo does not allow `-Wl,--no-relax` in `#cgo LDFLAGS`, so this module cannot set the flag. Set it for every `go build`, `go test` and `go install` that links this module:

```sh
CGO_LDFLAGS=-Wl,--no-relax go build ./...
```

or pass it to the external linker:

```sh
go build -ldflags='-linkmode=external -extldflags=-Wl,--no-relax' ./...
```

Without the flag, a plain `go build` on `amd64` with GNU `ld` gives a binary that works but does not hold the proved code. On `arm64`, GNU `ld` keeps the instructions; Zig as the C compiler (`CC="zig cc"`) rejects the flag and rewrites them, so link with gcc.

Check a linked binary with the Lean checker, which fails on rewritten instructions (`check-linked-elf-arm` on `arm64`):

```sh
(cd formal/Proofs/lean_sig_asm && lake build check-linked-elf-x64)
formal/Proofs/lean_sig_asm/.lake/build/bin/check-linked-elf-x64 --wrappers checked ./your-binary
```

## Example

```go
package main

import (
    "log"

    leanpq "leanvm.org/go"
)

func main() {
    message := [40]byte{0x42}

    // A testnet key: XmssSecretKeyFromSeed(seed) is the specification's.
    xmssKey, err := leanpq.XmssSecretKeyFromSeedPruned([32]byte{0x01}, 0, 1023)
    if err != nil {
        log.Fatal(err)
    }
    defer xmssKey.Close()
    xmssPublicKey, err := xmssKey.PublicKey()
    if err != nil {
        log.Fatal(err)
    }
    xmssSignature, err := xmssKey.Sign(message, 7)
    if err != nil {
        log.Fatal(err)
    }
    if err := leanpq.XmssVerify(xmssPublicKey, message, xmssSignature); err != nil {
        log.Fatal(err)
    }
    otherMessage := message
    otherMessage[0] ^= 1
    if leanpq.XmssVerify(xmssPublicKey, otherMessage, xmssSignature) == nil {
        log.Fatal("a leanXMSS signature verified for another message")
    }

    sphincsKey, err := leanpq.SphincsSecretKeyFromSeed([32]byte{0x02})
    if err != nil {
        log.Fatal(err)
    }
    defer sphincsKey.Close()
    sphincsPublicKey, err := sphincsKey.PublicKey()
    if err != nil {
        log.Fatal(err)
    }
    sphincsSignature, err := sphincsKey.Sign(message)
    if err != nil {
        log.Fatal(err)
    }
    if err := leanpq.SphincsVerify(sphincsPublicKey, message, sphincsSignature); err != nil {
        log.Fatal(err)
    }
    log.Print("signed and verified with leanXMSS and leanSPHINCS")
}
```

- Public keys and messages are 40 bytes; signatures are 2264 (`XmssSignature`) or 6772 (`SphincsSignature`) bytes. A leanXMSS signature's first four bytes are its leaf index, big-endian.
- leanXMSS is stateful: a key has `2^32` leaf indices, and must never sign two messages at the same one. Persist a high-water leaf index next to the key and advance it before publishing a signature.
- Building a leanXMSS key (`GenerateXmssSecretKey`, `XmssSecretKeyFromSeed`, `XmssSecretKeyFromBytes`) hashes all `2^32` one-time keys, which takes hours on one core: build it once and keep its cache (below). The build runs on one thread and can be neither interrupted nor resumed; building the cache in parts, on several threads and with checkpoints, is a coming addition.
- `XmssSecretKeyFromSeedPruned(seed, first, last)` builds a key over the leaf indices `first` to `last` only, both included, for testnets and custom setups as in the example: its public key is not the specification's, so keep the range with the seed. An empty range and a leaf index outside the range are errors.
- leanSPHINCS is stateless and deterministic: a key signs at most 130,687 messages. Building a key (`GenerateSphincsSecretKey`, `SphincsSecretKeyFromSeed`, `SphincsSecretKeyFromBytes`) hashes the first `2^10` one-time keys of the top tree, about 629 thousand Keccak permutations, on one thread. The key keeps them, so `Sign` hashes only what the signature needs.
- `Bytes()` is the key's 32-byte seed, which is secret, so `XmssSecretKeyFromBytes` rebuilds the specification's key. Restore a pruned leanXMSS key with `XmssSecretKeyFromSeedPruned` and its range, or from its cache.
- `CacheBytes()` returns an `XmssSecretKey`'s cache, which is not secret: its range and the lowest level of its tree the key stores (80 MiB for the specification's key). `XmssSecretKeyFromCacheBytes(seed, publicKey, cache)` loads the key, pruned or not, from it instead of building the tree again, checking it against the public key. Pass the authentic public key, never a copy stored beside the cache: the check does not tie the root to the seed, and a forged root makes the key sign again at a one-time key it already used.
- `XmssSecretKeyFromCacheFile(seed, publicKey, path, offset, nextLeaf)` loads the key from that cache stored in a file at `offset`. The key keeps the file open and keeps only the top of its tree in memory (about 160 KiB for the specification's key). `Sign` reads the rest from the file when needed, and fails if the file can no longer be read or has changed. A non-nil `nextLeaf` loads the key already prepared for that leaf.
- `Prepare(leafIndex)` does ahead the part of a signature that does not depend on the message. Call it for the next leaf index after signing, for example in a goroutine. It does not change the signature.
- Copies of a key or an `Aggregate` share one native object: `Close` on any closes all.

## VRF

```go
vrfKey, err := leanpq.VrfKeyFromSeedPruned([32]byte{0x03}, 1000, 1999) // a testnet range: VrfKeyFromSeed(seed) is the whole tree
if err != nil {
    log.Fatal(err)
}
defer vrfKey.Close()
vrfRoot, err := vrfKey.Root()
if err != nil {
    log.Fatal(err)
}
proof, err := vrfKey.Proof(1500)
if err != nil {
    log.Fatal(err)
}
if err := leanpq.VrfVerify(vrfRoot, 1500, proof); err != nil {
    log.Fatal(err)
}
```

A key is a 32-byte seed. `VrfKeyFromSeed(seed)` builds the key over the full tree, whose root depends on the seed alone; it hashes all `2^32` slots, which is slow, so keep its cache (below). `VrfKeyFromSeedPruned(seed, first, last)` builds a key over the slots `first` to `last` only, both included, for testnets as in the example: its root is not the full tree's, so keep the range with the seed. A key keeps its tree from one cached layer of about `sqrt(R)` nodes up to the root, for `R` slots. A proof rebuilds the slot's subtree below that layer: about `2 sqrt(R)` permutations, plus at most 302 for each batch of 1024 secrets in that subtree. A proof is 1320 bytes: the slot's 40-byte secret, then its leaf's 32 40-byte siblings, which reveal no other secret. An empty range and a slot outside the range return an error.

`CacheBytes()` encodes the key's cache, its range and cached layer (about `40 sqrt(R)` bytes, no secret), and `VrfKeyFromCacheBytes(seed, root, cache)` rebuilds the key from its seed and that cache without hashing the range, failing if the cache does not lead to `root`.

## Aggregate

With the keys and signatures above:

```go
leaf, err := leanpq.AggregateSignatures(
    nil,
    []leanpq.XmssSignedMessage{{PublicKey: xmssPublicKey, Message: message, Signature: xmssSignature}},
    []leanpq.SphincsSignedMessage{{PublicKey: sphincsPublicKey, Message: message, Signature: sphincsSignature}},
)
if err != nil {
    log.Fatal(err)
}
defer leaf.Close()
root, err := leanpq.AggregateSignatures([]*leanpq.Aggregate{leaf}, nil, nil)
if err != nil {
    log.Fatal(err)
}
defer root.Close()

encoded, err := root.Bytes()
if err != nil {
    log.Fatal(err)
}
received, err := leanpq.AggregateFromBytes(
    encoded,
    []leanpq.Claim{{PublicKey: xmssPublicKey, Message: message}},
    []leanpq.Claim{{PublicKey: sphincsPublicKey, Message: message}},
)
if err != nil {
    log.Fatal(err)
}
defer received.Close()
```

- `AggregateSignatures` verifies raw signatures first and takes at most 32 children within the size budget ([Proving](https://github.com/leanEthereum/leanVM/tree/main/bindings#proving)), which it neither consumes nor closes.
- `AggregateSignaturesOnly` takes the claims the result proves too, in any order; each must be one the inputs cover.
- `Bytes()` is the proof alone: send the claims (`XmssClaims()`, `SphincsClaims()`) alongside it.
- `AggregateFromBytes` takes the claims in any order (a repeat counts once) and rejects any other set, so every `Aggregate` is proven.
- `Setup(threads)` fails if the prover already runs with another thread count. See [Proving](https://github.com/leanEthereum/leanVM/tree/main/bindings#proving).

## Build from source

Needs Rust and [Zig](https://ziglang.org/) 0.15.2. From the repository root, on Linux x86_64:

```sh
rustup target add x86_64-unknown-linux-gnu
rustup component add llvm-tools
cargo install cargo-zigbuild --locked
sh bindings/native/scripts/stage-static.sh x86_64-unknown-linux-gnu bindings/go/internal/native/linux_amd64
cd bindings/go && go test -ldflags='-linkmode=external -extldflags=-Wl,--no-relax' ./...
```

Other platforms stage `aarch64-unknown-linux-gnu` into `linux_arm64`, `universal2-apple-darwin` into `darwin_universal` (on macOS, with both Apple Rust targets), and `x86_64-pc-windows-gnu` into `windows_amd64`.

## License

MIT or Apache-2.0, at your option.
