# Secrets six per SHAKE256 call, on a GPU

A benchmark of one change to leanSPHINCS's secret derivation, on a Metal GPU: deriving every one-time key's and every FORS tree's secrets from independent one-block SHAKE256 calls of six secrets each (`kdf6`), instead of one call squeezed to all of them (`today`). Today's key is `lean_sphincs`'s own, as the crate builds it.

## The two derivations

`P` is `PK.seed`, `ADRSc(layer, tree, type, keypair, word2, word3)` the 22-byte compressed address. A one-time key (`WOTS_PRF`, its layer, tree and leaf) has 40 secrets from base word3 0. FORS tree `c` (0 to 16, `FORS_PRF`, layer 0, the signature's layer-0 tree and leaf) has 1024 secrets from base word3 `c 2^10`.

- `today`: one call per key or tree, `SHAKE256(P | ADRSc(..., 0, base) | SK.seed)` read to all its secrets, secret `i` at byte `20 i`. 6 permutations for a one-time key and 151 for a FORS tree, each needing the one before.
- `kdf6`: call `j` is `SHAKE256(P | ADRSc(..., 0, base + 6 j) | SK.seed)` read to 120 bytes (80 for the last), secrets `6 j` to `6 j + 5`: 7 calls for a one-time key, 171 for a FORS tree. One permutation each, all independent. The address's last word is the index of the call's first secret, the same rule for both families.

## Why

A GPU runs one Keccak state per thread, so a signature takes about as long as its longest chain of permutations that each need the one before. Today that chain is the 151-block FORS squeeze. With `kdf6` it is gone, and the longest chain is a lower tree's rebuild: a one-time key's 15-step chains, its 7-block public key and 5 node levels. The one-time keys' share is small; they follow the same rule so that one derivation serves both.

## Run

```bash
cd bench/sphincs_kdf && cargo run --release
```

It needs macOS. It signs on the GPU, every step from the randomizer search to the encoding searches, one command buffer per signature, and times 300 signatures per derivation, the two alternating sample by sample, after 100 warm-up samples each. It reports the wall time (encode to completion) and the GPU time, each a median with its minimum and 90th percentile.

## What it checks

Before timing, for 20 messages:

- the top tree the bench builds with today's derivation has `lean_sphincs`'s public key, and `today`'s signatures equal `lean_sphincs::sign`'s, byte for byte;
- `kdf6`'s signatures verify with `lean_sphincs::verify` under `kdf6`'s public key, and single-byte corruptions fail;
- every revealed secret of both, recomputed from the formulas above with the plain `keccak256::shake256`, is the signature's: each FORS secret, with the FORS public key its tree's secrets give, and each layer's one-time values, each the formula's secret walked to the digit the verifier reads, up to the public key's root.

Every timed signature is verified too.

## Limits

- It measures a GPU-only signer. A signer that squeezes today's 17 FORS streams on CPU cores while the GPU works narrows the gap.
- On a CPU, `kdf6` costs 407 more permutations per signature, about +0.5%: 340 for the FORS trees and one for each of the 67 one-time keys a signature derives. Keygen costs one more per one-time key, out of about 613.
- Verification never derives a secret, so it is unchanged. Keygen derives the one-time keys' secrets, so a seed's public key changes.
