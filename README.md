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

 * 128-bit ROM (64-bit QROM) soundness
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

The leanXMSS parameters are specified in [leanXMSS.pdf](https://github.com/leanEthereum/leanVM/releases/download/doc-latest/leanXMSS.pdf), with a [security proof in Lean 4](formal/Statement/LeanXmss.lean). **This is not the definitive parameter set.**

```bash
cargo leanvm-bench --prover experimental aggregate --xmss 1300 --log-inv-rate 2 --repeat 3
```

```
aggregation, 1,300 leanXMSS signatures
  cycles (VM steps)           : 942,129 = 2^19.846
    details                   : SET 2^18.039 (28.6%)  XOR 2^17.798 (24.2%)  KECCAK 2^17.21 (16.1%)  DEREF 2^16.978 (13.7%)  MUL 2^16.935 (13.3%)  JUMP 2^15.247 (4.1%)  MEMORY 2^20.935  BYTECODE 2^18.753  TOTAL_COMMITTED 2^24.948
  proof size                  : 233.8 KiB
  proof stream                : 1992 F192 scalars (46.6 KiB), Merkle openings 186.5 KiB
  proving time                : 0.502 s ± 1.5%      peak memory 3.174 GiB
  per signature               : 2,588.163 signatures/s
  verifying                   : 7.752 ms
```

### leanSPHINCS aggregation

The leanSPHINCS parameters are specified in [leanSPHINCS.pdf](https://github.com/leanEthereum/leanVM/releases/download/doc-latest/leanSPHINCS.pdf), with a [security proof in Lean 4](formal/Statement/LeanSphincs.lean). **This is not the definitive parameter set.**

```bash
cargo leanvm-bench --prover experimental aggregate --sphincs 500 --log-inv-rate 1 --repeat 3
```

```
aggregation, 500 leanSPHINCS signatures
  cycles (VM steps)           : 1,888,557 = 2^20.849
    details                   : SET 2^19.314 (34.5%)  KECCAK 2^18.667 (22.0%)  DEREF 2^18.059 (14.5%)  MUL 2^17.797 (12.1%)  XOR 2^17.749 (11.7%)  JUMP 2^16.597 (5.2%)  MEMORY 2^21.948  BYTECODE 2^18.753  TOTAL_COMMITTED 2^25.966
  proof size                  : 345.1 KiB
  proof stream                : 2039 F192 scalars (47.7 KiB), Merkle openings 296.8 KiB
  proving time                : 0.941 s ± 1.7%      peak memory 5.482 GiB
  per signature               : 531.289 signatures/s
  verifying                   : 8.119 ms
```

### data availability

```bash
cargo leanvm-bench --prover experimental aggregate --blobs 32 --log-inv-rate 1 --repeat 3
```

```
aggregation, 32 blobs
  cycles (VM steps)           : 2,568,809 = 2^21.293
    details                   : XOR 2^20.063 (42.6%)  DEREF 2^19.322 (25.5%)  MUL 2^19.248 (24.2%)  SET 2^16.726 (4.2%)  KECCAK 2^16.088 (2.7%)  JUMP 2^14.097 (0.7%)  MEMORY 2^21.873  BYTECODE 2^18.753  TOTAL_COMMITTED 2^25.799
  proof size                  : 330.8 KiB
  proof stream                : 1996 F192 scalars (46.7 KiB), Merkle openings 283.5 KiB
  proving time                : 0.518 s ± 1.7%      peak memory 3.036 GiB
  blob throughput             : 61.725 blobs/s, 7.716 MiB/s
  verifying                   : 8.198 ms
```

### recursion

```bash
cargo leanvm-bench --prover experimental recursion --n 2 --xmss-per-leaf 1300 --leaf-log-inv-rate 2 --log-inv-rate 1 --repeat 3
```

```
recursion 2→1, over leaves of 1,300 leanXMSS signatures, leaf rate = 1/4, recursion rate = 1/2
  cycles (VM steps)           : 456,563 = 2^18.8
    details                   : MUL 2^17.146 (31.8%)  XOR 2^16.981 (28.3%)  DEREF 2^16.811 (25.2%)  SET 2^15.032 (7.3%)  JUMP 2^14.278 (4.4%)  KECCAK 2^13.759 (3.0%)  MEMORY 2^19.209  BYTECODE 2^18.753  TOTAL_COMMITTED 2^23.241
  proof size                  : 273.8 KiB
  proof stream                : 1847 F192 scalars (43.2 KiB), Merkle openings 229.9 KiB
  proving time                : 0.157 s ± 3.4%      peak memory 1.177 GiB
  verifying                   : 12.549 ms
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
    details                   : MUL 2^20.937 (98.6%)  DEREF 2^13.774 (0.7%)  SET 2^13.288 (0.5%)  JUMP 2^10.968 (0.1%)  XOR 2^10.966 (0.1%)  MEMORY 2^20.956  BYTECODE 2^10.014  TOTAL_COMMITTED 2^24.717
  proof size                  : 308.8 KiB
  proving                     : 0.235 s ± 6.0%   8,658,754 cycles/s      peak memory 1.372 GiB
  verifying                   : 3.879 ms
```

## SNARK machinery

- 192-bit binary field (degree-3 tower over the 64-bit field)
- [WHIR](https://eprint.iacr.org/2024/1586) PCS, aka [Ligerito](https://eprint.iacr.org/2025/1187)
- [Hashcaster 2](https://github.com/levs57/hashcaster2) proving Keccak via GKR and RMFE
- [Binius](https://github.com/IrreducibleOSS/binius)/[Binius64](https://github.com/binius-zk/binius64) ring switching, M3 arithmetisation, and more (see [DP23](https://eprint.iacr.org/2023/1784) and [DP24](https://eprint.iacr.org/2024/504))

## FV Credits:

- [leanerVM](https://github.com/Verified-zkEVM/leanerVM) by [Nicolas Schleicher](https://github.com/scaraven) and others
- [leanDA FV](https://ethresear.ch/t/formally-verified-security-for-pq-das-leanda/25746) by [Benedikt Wagner](https://github.com/b-wagn)
- [VCVio](https://github.com/Verified-zkEVM/VCVio), [ArkLib](https://github.com/Verified-zkEVM/ArkLib), [CompPoly](https://github.com/Verified-zkEVM/CompPoly), (Verified zk(E)VM) [Clean](https://github.com/Verified-zkEVM/clean) (zksecurity)