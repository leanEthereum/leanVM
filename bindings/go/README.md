# lean-pq Go bindings

Go bindings for the leanXMSS and leanSPHINCS post-quantum signatures, the leanPCS polynomial commitment, their aggregation into one proof, and the consensus VRF tree.

## Install

<!-- x-release-please-start-version -->
```sh
go get leanvm.org/go@v0.26.0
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

    // A testnet key: XmssSecretKeyFromSeed(seed) builds the full key.
    xmssKey, err := leanpq.XmssSecretKeyFromSeedPruned([32]byte{0x01}, 10)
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
- leanXMSS is stateful: a key has up to `2^32` leaf indices, and must never sign two messages at the same one. Persist a high-water leaf index next to the key and advance it before publishing a signature.
- Building a leanXMSS key (`GenerateXmssSecretKey`, `XmssSecretKeyFromSeed`, `XmssSecretKeyFromBytes`) hashes all `2^32` one-time keys, which takes hours on one core: build it once and keep its cache (below). The build runs on one thread and can be neither interrupted nor resumed; building the cache in parts, on several threads and with checkpoints, is a coming addition.
- `XmssSecretKeyFromSeedPruned(seed, b)` builds a key with the leaf indices `0` to `2^b - 1` only (the specification's `keygen S b`), for testnets as in the example. Never use one seed with two values of `b`. A `b` above 32 and a leaf index outside the key are errors.
- leanSPHINCS is stateless and deterministic: a key signs at most 130,687 messages. Building a key (`GenerateSphincsSecretKey`, `SphincsSecretKeyFromSeed`, `SphincsSecretKeyFromBytes`) hashes the first `2^10` one-time keys of the top tree, about 629 thousand Keccak permutations, on one thread. The key keeps them, so `Sign` hashes only what the signature needs.
- `Bytes()` is the key's 32-byte seed, which is secret, so `XmssSecretKeyFromBytes` rebuilds the full key. Restore a pruned leanXMSS key with `XmssSecretKeyFromSeedPruned` and its `b`, or from its cache.
- `CacheBytes()` returns an `XmssSecretKey`'s cache, which is not secret: its range and the lowest level of its tree the key stores (80 MiB for the full key). `XmssSecretKeyFromCacheBytes(seed, publicKey, cache)` loads the key, pruned or not, from it instead of building the tree again, checking it against the public key. Pass a trusted public key, not one stored next to the cache: a forged root and cache could make the key reuse a one-time key.
- Copies of a key, a `LeanpcsCommitted` or an `Aggregate` share one native object: `Close` on any closes all.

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
    nil,
)
if err != nil {
    log.Fatal(err)
}
defer leaf.Close()
root, err := leanpq.AggregateSignatures([]*leanpq.Aggregate{leaf}, nil, nil, nil)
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
    nil,
)
if err != nil {
    log.Fatal(err)
}
defer received.Close()
```

- The last arguments of `AggregateSignatures`, `AggregateSignaturesOnly` and `AggregateFromBytes` are the [leanPCS](#leanpcs) opening proofs and statements: pass `nil` for none.
- `AggregateSignatures` verifies raw signatures and opening proofs first, takes the opening proofs of at most one statement, and takes at most 32 children within the size budget ([Proving](https://github.com/leanEthereum/leanVM/tree/main/bindings#proving)), which it neither consumes nor closes.
- `AggregateSignaturesOnly` takes the claims and leanPCS statements the result proves too, in any order; each must be one the inputs cover.
- `Bytes()` is the proof alone: send the claims (`XmssClaims()`, `SphincsClaims()`) and the statements (`LeanpcsStatements()`) alongside it.
- `AggregateFromBytes` takes the claims and statements in any order (a repeat counts once) and rejects any other set, so every `Aggregate` is proven.
- `Setup(threads)` fails if the prover already runs with another thread count. See [Proving](https://github.com/leanEthereum/leanVM/tree/main/bindings#proving).

## leanPCS

leanPCS commits to `2^n` 64-bit words, `16 <= n <= 32`, and proves the value their multilinear polynomial takes at a point. It is not zero knowledge: an opening proof reveals linear functions of the words.

```go
words := make([]uint64, 1<<16)
for i := range words {
    words[i] = uint64(i)
}
committed, err := leanpq.LeanpcsCommit(words)
if err != nil {
    log.Fatal(err)
}
defer committed.Close()
commitment, err := committed.Commitment() // 64 bytes, available before the point is chosen
if err != nil {
    log.Fatal(err)
}
point := make([]byte, 16*leanpq.LeanpcsElementLen) // n elements: in a protocol, the verifier's random point
claim, openingProof, err := committed.Open(point)
if err != nil {
    log.Fatal(err)
}
if err := leanpq.LeanpcsVerify(claim, openingProof); err != nil {
    log.Fatal(err)
}
statement, err := leanpq.LeanpcsStatement([][]byte{claim})
if err != nil {
    log.Fatal(err)
}
proof, err := leanpq.AggregateSignatures(nil, nil, nil, []leanpq.LeanpcsOpenedClaim{{Claim: claim, OpeningProof: openingProof}})
if err != nil {
    log.Fatal(err)
}
defer proof.Close()
proofBytes, err := proof.Bytes()
if err != nil {
    log.Fatal(err)
}
decoded, err := leanpq.AggregateFromBytes(proofBytes, nil, nil, [][40]byte{statement})
if err != nil {
    log.Fatal(err)
}
defer decoded.Close()
log.Printf("committed to %x and proved statement %x", commitment, statement)
```

- Words are a `[]uint64`. Bit `i` of a word is its coefficient of `x^i`, and the polynomial takes word `i` at the bits of `i`, bit 0 first.
- An element is 24 bytes, `c_0 + c_1 y + c_2 y^2` as `c_2`, `c_1`, `c_0`, each 8 bytes big-endian, and a point is `n` elements. A claim is `90 + 24n` bytes: the version (`1`), `n`, the commitment (64), the point (`24n`) and the value (its last 24). A verifier builds the claim it expects by concatenating them in that order.
- A commitment opens once; a point of another length is refused and leaves it to open. It holds the words and their encoding until it is opened or closed: `Close` it in every case.
- `LeanpcsVerify` returns an error for bytes that are not a claim and for an opening proof that does not prove the claim.
- A statement (`LeanpcsStatement`) is the 40-byte hash of an ordered list of 1 to 16 claims, which may repeat. `leanpcsOpeningProofs` takes the `LeanpcsOpenedClaim`s of at most one statement, in order: several statements are proved one per aggregation and merged as children. The size budget admits fewer beside other inputs. The result proves the statement of their claims, not the claims themselves; `LeanpcsStatements()` returns them sorted by their bytes, without repeats.
- `LeanpcsCommit` and `Open` run on the prover, under the rules of an aggregation: call `Setup` before the first one to choose the thread count. `LeanpcsVerify` and `LeanpcsStatement` do not use the prover.

## Build from source

Needs Rust (and `curl`, or the Lean toolchain: see [Build and test](../README.md#build-and-test)) and [Zig](https://ziglang.org/) 0.15.2. From the repository root, on Linux x86_64:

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
