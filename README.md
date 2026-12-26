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
    <td align="right"><b>1800/s</b></td>
  </tr>
  <tr>
    <td><a href="#leansphincs-aggregation">leanSPHINCS aggregation</a></td>
    <td align="right"><b>410/s</b></td>
  </tr>
  <tr>
    <td><a href="#data-availability">leanDA commitment</a></td>
    <td align="right"><b>6 MiB/s</b></td>
  </tr>
</table>
<table align="center">
  <tr>
    <td><a href="#recursion">2-to-1 recursion</a></td>
    <td align="right"><b>150 ms</b></td>
  </tr>
  <tr>
    <td><a href="#proving-keccak">proving KECCAK</a></td>
    <td align="right"><b>730K/s</b></td>
  </tr>
  <tr>
    <td><a href="#fibonacci">cheap cycles</a></td>
    <td align="right"><b>7,3M/s</b></td>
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

### formal verification (WIP)

| folder                           |         lines¹ | what                                                                                |
| -------------------------------- | -------------: | ----------------------------------------------------------------------------------- |
| [`Spec/`](/formal/Spec/)         |          4,785 | the full specification (leanVM prover/verifier, leanSPHINCS, leanXMSS, leanDA, leanPCS's verifier) |
| [`Security/`](/formal/Security/) |            536 | proves the security of the aggregation²                                             |
| [`Bridge/`](/formal/Bridge/)     |         10,794 | proves (some of) the compiled Rust complies with the spec                           |
| [`Proofs/`](/formal/Proofs/)     | doesn't matter | the proofs, checked by Lean's kernel                                                |

¹ without counting comments and blank lines. `Spec/` and `Security/` are dependency-free. `Bridge/` relies on [Kraken](https://github.com/AeneasVerif/kraken).

² assuming [Fiat-Shamir](https://en.wikipedia.org/wiki/Fiat%E2%80%93Shamir_transformation) and recursion heuristics.

## bindings

Python, Node.js, Java, .NET, Go, Zig and Nim bindings for leanXMSS, leanSPHINCS and their aggregation, released together as `bindings-vX.Y.Z` ([releases](https://github.com/leanEthereum/leanVM/releases?q=bindings&expanded=true)):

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
  cycles (VM steps)           : 1,078,983 = 2^20.041
    details                   : XOR 2^18.516 (34.7%)  SET 2^17.977 (23.9%)  KECCAK 2^17.373 (15.7%)  MUL 2^16.854 (11.0%)  DEREF 2^16.761 (10.3%)  JUMP 2^15.514 (4.3%)  MEMORY 2^21.128  BYTECODE 2^18.682  TOTAL_COMMITTED 2^25.791
  proof size                  : 249.3 KiB
  proving time                : 0.709 s ± 1.6%      peak memory 4.374 GiB
  per signature               : 1,834.593 signatures/s
  verifying                   : 7.575 ms
```

### leanSPHINCS aggregation

Specification: [lean-sphincs](https://github.com/ethereum/lean-sphincs), at commit [`8cc0d76`](https://github.com/ethereum/lean-sphincs/tree/8cc0d76056d9a102bb08fd245d96bb08e77b3e0a).

```bash
cargo leanvm-bench aggregate --sphincs 500 --log-inv-rate 1 --repeat 3
```

```
aggregation, 500 leanSPHINCS signatures
  cycles (VM steps)           : 2,149,489 = 2^21.036
    details                   : XOR 2^19.411 (32.4%)  KECCAK 2^18.818 (21.5%)  SET 2^18.609 (18.6%)  DEREF 2^18.148 (13.5%)  MUL 2^17.544 (8.9%)  JUMP 2^16.73 (5.1%)  MEMORY 2^22.145  BYTECODE 2^18.682  TOTAL_COMMITTED 2^26.833
  proof size                  : 362.1 KiB
  proving time                : 1.219 s ± 1.6%      peak memory 7.231 GiB
  per signature               : 410.133 signatures/s
  verifying                   : 8.271 ms
```

### data availability

```bash
cargo leanvm-bench aggregate --blobs 32 --log-inv-rate 1 --repeat 3
```

```
aggregation, 32 blobs
  cycles (VM steps)           : 2,565,576 = 2^21.291
    details                   : XOR 2^20.063 (42.7%)  MUL 2^19.342 (25.9%)  DEREF 2^19.239 (24.1%)  SET 2^16.608 (3.9%)  KECCAK 2^16.088 (2.7%)  JUMP 2^14.097 (0.7%)  MEMORY 2^21.871  BYTECODE 2^18.682  TOTAL_COMMITTED 2^26.497
  proof size                  : 340.1 KiB
  proving time                : 0.655 s ± 2.5%      peak memory 5.704 GiB
  blob throughput             : 48.849 blobs/s, 6.106 MiB/s
  verifying                   : 8.307 ms
```

### leanPCS aggregation

leanPCS is a polynomial commitment on leanVM's WHIR ([`crates/lean_pcs`](crates/lean_pcs)). The first block is the work before the aggregation, committing to each polynomial and opening it. The second wraps the 16 openings into one proof.

```bash
cargo leanvm-bench aggregate --pcs 16 --pcs-variables 20 --log-inv-rate 1 --repeat 3
```

```
leanPCS, 16 polynomials of 2^20 words
  commit                      : 1.821 ms ± 25.1%
  opening                     : 6.793 ms ± 9.0%
  opening size                : 338.0 KiB

aggregation, 16 leanPCS openings
  cycles (VM steps)           : 4,023,102 = 2^21.94
    details                   : MUL 2^20.284 (31.7%)  XOR 2^19.971 (25.6%)  DEREF 2^19.882 (24.0%)  SET 2^18.895 (12.1%)  JUMP 2^17.515 (4.7%)  KECCAK 2^16.242 (1.9%)  MEMORY 2^22.456  BYTECODE 2^18.774  TOTAL_COMMITTED 2^26.812
  proof size                  : 361.1 KiB
  proving time                : 0.85 s ± 3.7%      peak memory 6.644 GiB
  verifying                   : 8.109 ms
```

### recursion

```bash
cargo leanvm-bench recursion --n 2 --xmss-per-leaf 1300 --leaf-log-inv-rate 2 --log-inv-rate 1 --repeat 3
```

```
recursion 2→1, over leaves of 1,300 leanXMSS signatures, leaf rate = 1/4, recursion rate = 1/2
  cycles (VM steps)           : 408,180 = 2^18.639
    details                   : MUL 2^16.992 (31.9%)  XOR 2^16.863 (29.2%)  DEREF 2^16.681 (25.7%)  SET 2^14.617 (6.2%)  KECCAK 2^13.814 (3.5%)  JUMP 2^13.774 (3.4%)  MEMORY 2^19.081  BYTECODE 2^18.682  TOTAL_COMMITTED 2^23.602
  proof size                  : 305.2 KiB
  proving time                : 0.147 s ± 3.2%      peak memory 0.928 GiB
  verifying                   : 11.928 ms
```

### Proving KECCAK

```bash
KECCAK_N_LOG=20 BENCH_REPEAT=3 cargo bench -p keccak_gkr --bench hash_batch
```

```
Keccak GKR batch proving, 1,048,576 permutations, a state committed every 12 rounds
  witness                         :     61.0 ms ± 30.8%    4.3%
  commit                          :    105.3 ms ± 6.8%    7.3%
  output claim                    :     13.5 ms ± 0.4%    0.9%
  layers and opening              :   1154.6 ms ± 0.6%   80.6%
  pcs opening                     :     98.6 ms ± 2.6%    6.9%
  ------------------------------------------
  prove TOTAL (witness included)  :   1433.2 ms ± 0.5%
  verify                          :      3.4 ms
  throughput                      :        731,628 permutations/s ± 0.5%
  proof size                      :       312.5 KiB
```

### Fibonacci

```bash
cargo leanvm-bench fibonacci --n 2000000 --log-inv-rate 1 --repeat 3
```

```
Fibonacci (in the exponent, i.e. modulo 2^64 - 1), N = 2,000,000
  cycles (VM steps)           : 2,040,027
    details                   : MUL 2^20.946 (99.0%)  DEREF 2^12.968 (0.4%)  SET 2^12.967 (0.4%)  JUMP 2^10.968 (0.1%)  XOR 2^10.967 (0.1%)  MEMORY 2^20.959  BYTECODE 2^10.032  TOTAL_COMMITTED 2^25.259
  proof size                  : 309.0 KiB
  proving                     : 0.278 s ± 8.2%   7,327,764 cycles/s      peak memory 2.29 GiB
  verifying                   : 4.315 ms
```

## SNARK machinery

- 192-bit binary field (degree-3 tower over the 64-bit field)
- [WHIR](https://eprint.iacr.org/2024/1586) PCS, aka [Ligerito](https://eprint.iacr.org/2025/1187)
- [Hashcaster 2](https://github.com/levs57/hashcaster2) proving Keccak via GKR and RMFE
- [Binius](https://github.com/IrreducibleOSS/binius)/[Binius64](https://github.com/binius-zk/binius64) ring switching, M3 arithmetisation, and more (see [DP23](https://eprint.iacr.org/2023/1784) and [DP24](https://eprint.iacr.org/2024/504))

## FV Credits:

- [leanerVM](https://github.com/Verified-zkEVM/leanerVM) by [Nicolas Schleicher](https://github.com/scaraven) and others
- [VCVio](https://github.com/Verified-zkEVM/VCVio), [ArkLib](https://github.com/Verified-zkEVM/ArkLib), [CompPoly](https://github.com/Verified-zkEVM/CompPoly), (Verified zk(E)VM) [Clean](https://github.com/Verified-zkEVM/clean) (zksecurity)