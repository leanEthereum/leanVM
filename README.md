<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="./doc/images/banner-dark.svg">
    <img src="./doc/images/banner-light.svg" alt="leanVM">
  </picture>
</p>

<h3 align="center">minimal hash-based zkVM, for post-quantum Ethereum</h3>

<p align="center">
  <a href="https://github.com/leanEthereum/leanVM/releases/download/doc-latest/leanVM.pdf"><img src="https://img.shields.io/badge/Documentation-PDF-blue?style=for-the-badge&logo=data:image/svg%2bxml;base64,PHN2ZyB4bWxucz0iaHR0cDovL3d3dy53My5vcmcvMjAwMC9zdmciIHZpZXdCb3g9IjAgMCAyNCAyNCIgZmlsbD0id2hpdGUiPjxwYXRoIGQ9Ik0xNCAySDZjLTEuMSAwLTIgLjktMiAydjE2YzAgMS4xLjg5IDIgMS45OSAySDE4YzEuMSAwIDItLjkgMi0yVjhsLTYtNnpNOC41IDE0LjVoMS4yNWMuOTcgMCAxLjc1LS43OCAxLjc1LTEuNzVTMTAuNzIgMTEgOS43NSAxMUg3LjV2Nmgxdi0yLjV6bTAtMVYxMmgxLjI1Yy40MSAwIC43NS4zNC43NS43NXMtLjM0Ljc1LS43NS43NUg4LjV6bTUuNSAzLjVoMnYtMWgtMnYtMWgydi0xaC0ydi0xLjVjMC0uMjguMjItLjUuNS0uNUgxN3YtMWgtMmMtLjgzIDAtMS41LjY3LTEuNSAxLjVWMTd6TTEzIDlWMy41TDE4LjUgOUgxM3oiLz48L3N2Zz4=" alt="Documentation"></a>
</p>

<table align="center">
  <tr>
    <td><a href="#leanxmss-aggregation">leanXMSS aggregation</a></td>
    <td align="right"><b>1900/s</b></td>
    <td><a href="#recursion">2-to-1 recursion</a></td>
    <td align="right"><b>150 ms</b></td>
  </tr>
  <tr>
    <td><a href="#leansphincs-aggregation">leanSPHINCS aggregation</a></td>
    <td align="right"><b>420/s</b></td>
    <td><a href="#proving-keccak">proving KECCAK</a></td>
    <td align="right"><b>720K/s</b></td>
  </tr>
  <tr>
    <td><a href="#data-availability">leanDA commitment</a></td>
    <td align="right"><b>6 MiB/s</b></td>
    <td><a href="#fibonacci">cheap cycles</a></td>
    <td align="right"><b>7M/s</b></td>
  </tr>
</table>

## security

leanVM is designed for security:

 * 128-bit soundness in the RPM (Random Permutation Model), ≈ 64-bit QRPM (quantum RPM)
 * no proximity gap conjecture
 * end-to-end formal verification
 * a traditional hash function (Keccak-256)

## work in progress

- leanVM is not yet stable
- Formal statements are still under review
- The Lean statements only describe the spec. Proving the Rust implem is faithful to the spec is still WIP.
- The QRPM soundness proof is still WIP.

**leanVM is not (yet) production ready.**

### formal verification (WIP)

| folder                           |         lines¹ | what                                    |
| -------------------------------- | -------------: | --------------------------------------- |
| [`Spec/`](/formal/Spec/)         |          4,467 | the full specification: leanVM (verifier: 1,256, prover: 1,480), aggregation (verifier: 257, prover: 579), leanPCS: 282, leanXMSS / leanSPHINCS: 148, leanDA: 64, leanISA: 210, Keccak: 80, finite fields: 111 |
| [`Security/`](/formal/Security/) |            549 | proves soundness and completeness of the aggregation² |
| [`Bridge/`](/formal/Bridge/)     |         10,823 | proves that the machine code of the Rust verifiers of leanVM, leanXMSS and leanSPHINCS (x86-64 and AArch64) complies with the spec |
| [`Proofs/`](/formal/Proofs/)     | doesn't matter | the proofs, checked by Lean's kernel    |

¹ without counting comments and blank lines. `Spec/` and `Security/` are dependency-free. `Bridge/` relies on [Kraken](https://github.com/AeneasVerif/kraken).

² assuming [Fiat-Shamir](https://en.wikipedia.org/wiki/Fiat%E2%80%93Shamir_transformation) and recursion heuristics.

## bindings

Python, Node.js, Java, .NET, Go, Zig and Nim bindings for leanXMSS, leanSPHINCS, leanPCS and their aggregation, released together as `bindings-vX.Y.Z` ([releases](https://github.com/leanEthereum/leanVM/releases?q=bindings&expanded=true)):

| language | package                                                                                                                                           |
| -------- | ------------------------------------------------------------------------------------------------------------------------------------------------- |
| Python   | [`py-lean-pq`](https://pypi.org/project/py-lean-pq/) on PyPI                                                                                      |
| Node.js  | [`@kevaundray/lean-pq`](https://www.npmjs.com/package/@kevaundray/lean-pq) on npm                                                                 |
| Java     | [`io.github.crate-crypto:lean-pq`](https://central.sonatype.com/artifact/io.github.crate-crypto/lean-pq) on Maven Central                         |
| .NET     | [`Ethereum.LeanPq`](bindings/dotnet/README.md) on NuGet                                                                                           |
| Go       | [`leanvm.org/go`](https://pkg.go.dev/leanvm.org/go)                                                                                               |
| Zig      | `lean-pq-zig-X.Y.Z.tar.gz` attached to each [`bindings-vX.Y.Z` release](https://github.com/leanEthereum/leanVM/releases?q=bindings&expanded=true) |
| Nim      | [`bindings/nim`](bindings/nim/README.md) at tag `bindings-vX.Y.Z`                                                                                 |

Install commands and supported platforms are in [`bindings/README.md`](bindings/README.md). Rust code uses `lean_vm` directly.

## benchmarks

**machine**: M4 Max MacBook Pro (12 performance cores, 4 efficiency cores, 48GB RAM, CPU only, i.e. no metal GPU)

### leanXMSS aggregation

Specification: [lean-xmss](https://github.com/ethereum/lean-xmss), at commit [`3b90ffe`](https://github.com/ethereum/lean-xmss/tree/3b90ffe0b12ca3686240cb4024d1c30a3e7bc345).

```bash
cargo leanvm-bench aggregate --xmss 1300 --log-inv-rate 2 --repeat 3
```

```
aggregation, 1,300 leanXMSS signatures
  cycles (VM steps)           : 999,483 = 2^19.931
    details                   : SET 2^18.174 (29.6%)  XOR 2^17.963 (25.6%)  KECCAK 2^17.34 (16.6%)  MUL 2^16.895 (12.2%)  DEREF 2^16.762 (11.1%)  JUMP 2^15.592 (4.9%)  MEMORY 2^20.744  BYTECODE 2^18.758  TOTAL_COMMITTED 2^25.439
  proof size                  : 238.5 KiB
  proving time                : 0.682 s ± 3.3%      peak memory 3.974 GiB
  per signature               : 1,906.352 signatures/s
  verifying                   : 7.696 ms
```

### leanSPHINCS aggregation

Specification: [lean-sphincs](https://github.com/ethereum/lean-sphincs), at commit [`8cc0d76`](https://github.com/ethereum/lean-sphincs/tree/8cc0d76056d9a102bb08fd245d96bb08e77b3e0a).

```bash
cargo leanvm-bench aggregate --sphincs 500 --log-inv-rate 1 --repeat 3
```

```
aggregation, 500 leanSPHINCS signatures
  cycles (VM steps)           : 1,903,562 = 2^20.86
    details                   : SET 2^19.323 (34.4%)  KECCAK 2^18.815 (24.2%)  DEREF 2^18.007 (13.8%)  XOR 2^17.877 (12.6%)  MUL 2^17.402 (9.1%)  JUMP 2^16.737 (5.7%)  MEMORY 2^21.638  BYTECODE 2^18.758  TOTAL_COMMITTED 2^26.422
  proof size                  : 335.9 KiB
  proving time                : 1.189 s ± 0.9%      peak memory 6.379 GiB
  per signature               : 420.612 signatures/s
  verifying                   : 8.596 ms
```

### data availability

```bash
cargo leanvm-bench aggregate --blobs 32 --log-inv-rate 1 --repeat 3
```

```
aggregation, 32 blobs
  cycles (VM steps)           : 2,742,407 = 2^21.387
    details                   : XOR 2^20.131 (41.9%)  MUL 2^19.477 (26.6%)  DEREF 2^19.296 (23.5%)  SET 2^16.931 (4.6%)  KECCAK 2^16.088 (2.5%)  JUMP 2^14.651 (0.9%)  MEMORY 2^21.979  BYTECODE 2^18.758  TOTAL_COMMITTED 2^26.448
  proof size                  : 334.8 KiB
  proving time                : 0.665 s ± 3.4%      peak memory 5.617 GiB
  blob throughput             : 48.14 blobs/s, 6.018 MiB/s
  verifying                   : 8.473 ms
```

### leanPCS

Specification: [leanPCS](https://github.com/leanEthereum/leanPCS).

```bash
cargo leanvm-bench aggregate --leanpcs 4 --leanpcs-variables 27 --log-inv-rate 1 --repeat 3
```

```
aggregation, 4 leanPCS opening proofs
  cycles (VM steps)           : 1,425,402 = 2^20.443
    details                   : MUL 2^18.77 (31.4%)  XOR 2^18.466 (25.4%)  DEREF 2^18.343 (23.3%)  SET 2^17.343 (11.7%)  JUMP 2^16.269 (5.5%)  KECCAK 2^15.229 (2.7%)  MEMORY 2^21.056  BYTECODE 2^18.758  TOTAL_COMMITTED 2^25.568
  proof size                  : 329.0 KiB
  proving time                : 0.389 s ± 4.8%      peak memory 4.252 GiB
  verifying                   : 8.32 ms
```

### recursion

```bash
cargo leanvm-bench recursion --n 2 --xmss-per-leaf 1300 --leaf-log-inv-rate 2 --log-inv-rate 1 --repeat 3
```

```
recursion 2→1, over leaves of 1,300 leanXMSS signatures, leaf rate = 1/4, recursion rate = 1/2
  cycles (VM steps)           : 402,336 = 2^18.618
    details                   : MUL 2^16.978 (32.1%)  XOR 2^16.834 (29.0%)  DEREF 2^16.678 (26.1%)  SET 2^14.52 (5.8%)  KECCAK 2^13.789 (3.5%)  JUMP 2^13.764 (3.5%)  MEMORY 2^19.062  BYTECODE 2^18.758  TOTAL_COMMITTED 2^23.557
  proof size                  : 304.8 KiB
  proving time                : 0.148 s ± 2.6%      peak memory 0.925 GiB
  verifying                   : 12.064 ms
```

### Proving KECCAK

```bash
KECCAK_N_LOG=20 BENCH_REPEAT=3 cargo bench -p keccak_gkr --bench hash_batch
```

```
Keccak GKR batch proving, 1,048,576 permutations, a state committed every 12 rounds
  witness                         :     64.5 ms ± 34.2%    4.4%
  commit                          :     95.8 ms ± 6.9%    6.6%
  output claim                    :     14.3 ms ± 4.9%    1.0%
  layers and opening              :   1171.8 ms ± 0.8%   80.8%
  pcs opening                     :    104.1 ms ± 1.9%    7.2%
  ------------------------------------------
  prove TOTAL (witness included)  :   1450.6 ms ± 1.1%
  verify                          :      3.4 ms
  throughput                      :        722,855 permutations/s ± 1.1%
  proof size                      :       309.0 KiB
```

### Fibonacci

```bash
cargo leanvm-bench fibonacci --n 2000000 --log-inv-rate 1 --repeat 3
```

```
Fibonacci (in the exponent, i.e. modulo 2^64 - 1), N = 2,000,000
  cycles (VM steps)           : 2,040,028
    details                   : MUL 2^20.946 (99.0%)  DEREF 2^12.968 (0.4%)  SET 2^12.967 (0.4%)  JUMP 2^10.968 (0.1%)  XOR 2^10.967 (0.1%)  MEMORY 2^20.959  BYTECODE 2^10.033  TOTAL_COMMITTED 2^25.258
  proof size                  : 307.9 KiB
  proving                     : 0.286 s ± 1.8%   7,130,200 cycles/s      peak memory 2.292 GiB
  verifying                   : 4.23 ms
```

## SNARK machinery

- 192-bit binary field (degree-3 tower over the 64-bit field)
- [WHIR](https://eprint.iacr.org/2024/1586) PCS, aka [Ligerito](https://eprint.iacr.org/2025/1187)
- [Hashcaster 2](https://github.com/levs57/hashcaster2) proving Keccak via GKR and RMFE
- [Binius](https://github.com/IrreducibleOSS/binius)/[Binius64](https://github.com/binius-zk/binius64) ring switching, M3 arithmetisation, and more (see [DP23](https://eprint.iacr.org/2023/1784) and [DP24](https://eprint.iacr.org/2024/504))

## FV Credits:

- [leanerVM](https://github.com/Verified-zkEVM/leanerVM) by [Nicolas Schleicher](https://github.com/scaraven) and others
- [VCVio](https://github.com/Verified-zkEVM/VCVio), [ArkLib](https://github.com/Verified-zkEVM/ArkLib), [CompPoly](https://github.com/Verified-zkEVM/CompPoly), (Verified zk(E)VM) [Clean](https://github.com/Verified-zkEVM/clean) (zksecurity)