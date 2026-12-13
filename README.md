<h1 align="center">leanVM</h1>

<p align="center">
  <img src="./doc/images/banner.svg" alt="leanVM">
</p>

<h3 align="center">minimal hash-based zkVM, for post-quantum Ethereum</h3>

<p align="center">
  <a href="https://github.com/leanEthereum/leanVM/releases/download/doc-latest/leanVM.pdf"><img src="https://img.shields.io/badge/Documentation-PDF-blue?style=for-the-badge&logo=data:image/svg%2bxml;base64,PHN2ZyB4bWxucz0iaHR0cDovL3d3dy53My5vcmcvMjAwMC9zdmciIHZpZXdCb3g9IjAgMCAyNCAyNCIgZmlsbD0id2hpdGUiPjxwYXRoIGQ9Ik0xNCAySDZjLTEuMSAwLTIgLjktMiAydjE2YzAgMS4xLjg5IDIgMS45OSAySDE4YzEuMSAwIDItLjkgMi0yVjhsLTYtNnpNOC41IDE0LjVoMS4yNWMuOTcgMCAxLjc1LS43OCAxLjc1LTEuNzVTMTAuNzIgMTEgOS43NSAxMUg3LjV2Nmgxdi0yLjV6bTAtMVYxMmgxLjI1Yy40MSAwIC43NS4zNC43NS43NXMtLjM0Ljc1LS43NS43NUg4LjV6bTUuNSAzLjVoMnYtMWgtMnYtMWgydi0xaC0ydi0xLjVjMC0uMjguMjItLjUuNS0uNUgxN3YtMWgtMmMtLjgzIDAtMS41LjY3LTEuNSAxLjVWMTd6TTEzIDlWMy41TDE4LjUgOUgxM3oiLz48L3N2Zz4=" alt="Documentation"></a>
</p>

<table align="center">
  <tr>
    <td><a href="#leanxmss-aggregation">leanXMSS aggregation</a></td>
    <td align="right"><b>2070/s</b></td>
  </tr>
  <tr>
    <td><a href="#leansphincs-aggregation">leanSPHINCS aggregation</a></td>
    <td align="right"><b>460/s</b></td>
  </tr>
  <tr>
    <td><a href="#data-availability">leanDA commitment</a></td>
    <td align="right"><b>6,6 MiB/s</b></td>
  </tr>
</table>
<table align="center">
  <tr>
    <td><a href="#recursion">2-to-1 recursion</a></td>
    <td align="right"><b>128 ms</b></td>
  </tr>
  <tr>
    <td><a href="#proving-keccak">proving KECCAK</a></td>
    <td align="right"><b>880K/s</b></td>
  </tr>
  <tr>
    <td><a href="#fibonacci">cheap cycles</a></td>
    <td align="right"><b>8,1M/s</b></td>
  </tr>
</table>

## security

leanVM is designed for security:

 * 125-bit ROM (62-bit QROM) soundness
 * no proximity gap conjecture
 * end-to-end formal verification
 * a traditional hash function (Keccak-256)

## work in progress

- leanVM is not yet stable
- Formal statements are still under review
- The Lean statements only describe the spec. Proving the Rust implem is faithful to the spec is still WIP.

**leanVM is not (yet) production ready.**

## two provers

In the short term, we provide two Rust implementations of the prover, `stable` (for readability and safety) and `experimental` (includes the latest optimizations). There will eventually be a single prover in this repo.

## bindings

Python, Node.js, Java, Go, Zig and Nim bindings for leanXMSS, leanSPHINCS and their aggregation, released together as `bindings-vX.Y.Z` ([releases](https://github.com/leanEthereum/leanVM/releases?q=bindings&expanded=true)):

| language | package |
| --- | --- |
| Python | [`py-lean-pq`](https://pypi.org/project/py-lean-pq/) on PyPI |
| Node.js | [`@kevaundray/lean-pq`](https://www.npmjs.com/package/@kevaundray/lean-pq) on npm |
| Java | [`io.github.crate-crypto:lean-pq`](https://central.sonatype.com/artifact/io.github.crate-crypto/lean-pq) on Maven Central |
| Go | [`leanvm.org/go`](https://pkg.go.dev/leanvm.org/go) |
| Zig | `lean-pq-zig-X.Y.Z.tar.gz` attached to each [`bindings-vX.Y.Z` release](https://github.com/leanEthereum/leanVM/releases?q=bindings&expanded=true) |
| Nim | [`bindings/nim`](bindings/nim/README.md) at tag `bindings-vX.Y.Z` |

Install commands and supported platforms are in [`bindings/README.md`](bindings/README.md). Rust code uses `lean_vm` directly.

## benchmarks

**machine**: M4 Max MacBook Pro (12 performance cores, 4 efficiency cores, 48GB RAM, CPU only, i.e. no metal GPU)

### leanXMSS aggregation

The leanXMSS parameters are specified in [leanXMSS.pdf](https://github.com/leanEthereum/leanVM/releases/download/doc-latest/leanXMSS.pdf), with a [security proof in Lean 4](formal/apps/lean_xmss/LeanXmss/Statement/LeanXmss.lean). **This is not the definitive parameter set.**

```bash
cargo leanvm-bench --prover experimental aggregate --xmss 1300 --log-inv-rate 2 --repeat 3
```

```
aggregation, 1,300 leanXMSS signatures
  cycles (VM steps)           : 935,893 = 2^19.836
    details                   : SET 2^18.038 (28.7%)  XOR 2^17.798 (24.3%)  KECCAK 2^17.21 (16.2%)  MUL 2^16.934 (13.4%)  DEREF 2^16.912 (13.2%)  JUMP 2^15.247 (4.2%)  MEMORY 2^20.921  BYTECODE 2^18.639  TOTAL_COMMITTED 2^25.384
  proof size                  : 202.2 KiB
  proving time                : 0.627 s ± 2.1%      peak memory 4.129 GiB
  per signature               : 2,072.639 signatures/s
  verifying                   : 6.132 ms
```

### leanSPHINCS aggregation

The leanSPHINCS parameters are specified in [leanSPHINCS.pdf](https://github.com/leanEthereum/leanVM/releases/download/doc-latest/leanSPHINCS.pdf), with a [security proof in Lean 4](formal/apps/lean_sphincs/Sphincs/Statement/LeanSphincs.lean). **This is not the definitive parameter set.**

```bash
cargo leanvm-bench --prover experimental aggregate --sphincs 500 --log-inv-rate 1 --repeat 3
```

```
aggregation, 500 leanSPHINCS signatures
  cycles (VM steps)           : 1,885,517 = 2^20.847
    details                   : SET 2^19.314 (34.6%)  KECCAK 2^18.667 (22.1%)  DEREF 2^18.045 (14.3%)  MUL 2^17.797 (12.1%)  XOR 2^17.749 (11.7%)  JUMP 2^16.596 (5.3%)  MEMORY 2^21.943  BYTECODE 2^18.639  TOTAL_COMMITTED 2^26.379
  proof size                  : 293.0 KiB
  proving time                : 1.081 s ± 2.4%      peak memory 6.799 GiB
  per signature               : 462.64 signatures/s
  verifying                   : 6.208 ms
```

### data availability

```bash
cargo leanvm-bench --prover experimental aggregate --blobs 32 --log-inv-rate 1 --repeat 3
```

```
aggregation, 32 blobs
  cycles (VM steps)           : 2,568,426 = 2^21.292
    details                   : XOR 2^20.063 (42.6%)  DEREF 2^19.322 (25.5%)  MUL 2^19.248 (24.2%)  SET 2^16.722 (4.2%)  KECCAK 2^16.088 (2.7%)  JUMP 2^14.096 (0.7%)  MEMORY 2^21.867  BYTECODE 2^18.639  TOTAL_COMMITTED 2^26.303
  proof size                  : 288.3 KiB
  proving time                : 0.602 s ± 4.1%      peak memory 4.31 GiB
  blob throughput             : 53.185 blobs/s, 6.648 MiB/s
  verifying                   : 6.299 ms
```

### recursion

```bash
cargo leanvm-bench --prover experimental recursion --n 2 --xmss-per-leaf 1300 --leaf-log-inv-rate 2 --log-inv-rate 1 --repeat 3
```

```
recursion 2→1, over leaves of 1,300 leanXMSS signatures, leaf rate = 1/4, recursion rate = 1/2
  cycles (VM steps)           : 418,039 = 2^18.673
    details                   : MUL 2^16.971 (30.7%)  DEREF 2^16.821 (27.7%)  XOR 2^16.678 (25.1%)  SET 2^15.373 (10.2%)  KECCAK 2^13.791 (3.4%)  JUMP 2^13.592 (3.0%)  MEMORY 2^19.11  BYTECODE 2^18.639  TOTAL_COMMITTED 2^23.416
  proof size                  : 260.0 KiB
  proving time                : 0.128 s ± 1.9%      peak memory 0.76 GiB
  verifying                   : 8.798 ms
```

### Proving KECCAK

```bash
KECCAK_N_LOG=20 BENCH_REPEAT=3 cargo bench -p experimental_keccak_gkr --bench hash_batch
```

```
Keccak GKR batch proving, 1,048,576 permutations, a state committed every 12 rounds
  witness                         :     73.0 ms ± 12.4%    6.1%
  commit                          :    115.2 ms ± 7.7%    9.6%
  output claim                    :     13.4 ms ± 2.2%    1.1%
  layers and opening              :    888.3 ms ± 2.0%   74.3%
  pcs opening                     :    105.0 ms ± 3.3%    8.8%
  ------------------------------------------
  prove TOTAL (witness included)  :   1195.1 ms ± 2.2%
  verify                          :      2.5 ms
  throughput                      :        877,374 permutations/s ± 2.2%
  proof size                      :       280.1 KiB
```

### Fibonacci

```bash
cargo leanvm-bench --prover experimental fibonacci --n 2000000 --log-inv-rate 1 --repeat 3
```

```
Fibonacci (in the exponent, i.e. modulo 2^64 - 1), N = 2,000,000
  cycles (VM steps)           : 2,036,016
    details                   : MUL 2^20.937 (98.6%)  DEREF 2^13.774 (0.7%)  SET 2^13.288 (0.5%)  JUMP 2^10.968 (0.1%)  XOR 2^10.966 (0.1%)  MEMORY 2^20.956  BYTECODE 2^10.014  TOTAL_COMMITTED 2^25.019
  proof size                  : 261.6 KiB
  proving                     : 0.252 s ± 3.2%   8,091,160 cycles/s      peak memory 1.749 GiB
  verifying                   : 3.136 ms
```

## SNARK machinery

- 128-bit binary field (degree-2 tower over the 64-bit field)
- [WHIR](https://eprint.iacr.org/2024/1586) PCS, aka [Ligerito](https://eprint.iacr.org/2025/1187), using [affine combiners](https://eprint.iacr.org/2026/2863)
- [Hashcaster 2](https://github.com/levs57/hashcaster2) proving Keccak via GKR and RMFE
- [Binius](https://github.com/IrreducibleOSS/binius)/[Binius64](https://github.com/binius-zk/binius64) ring switching, M3 arithmetisation, and more (see [DP23](https://eprint.iacr.org/2023/1784) and [DP24](https://eprint.iacr.org/2024/504))

## FV Credits:

- [leanerVM](https://github.com/Verified-zkEVM/leanerVM) by [Nicolas Schleicher](https://github.com/scaraven) and others
- [leanDA FV](https://ethresear.ch/t/formally-verified-security-for-pq-das-leanda/25746) by [Benedikt Wagner](https://github.com/b-wagn)
- [VCVio](https://github.com/Verified-zkEVM/VCVio), [ArkLib](https://github.com/Verified-zkEVM/ArkLib), [CompPoly](https://github.com/Verified-zkEVM/CompPoly), (Verified zk(E)VM) [Clean](https://github.com/Verified-zkEVM/clean) (zksecurity)