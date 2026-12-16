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
    <td align="right"><b>1750/s</b></td>
  </tr>
  <tr>
    <td><a href="#leansphincs-aggregation">leanSPHINCS aggregation</a></td>
    <td align="right"><b>390/s</b></td>
  </tr>
  <tr>
    <td><a href="#data-availability">leanDA commitment</a></td>
    <td align="right"><b>5,5 MiB/s</b></td>
  </tr>
</table>
<table align="center">
  <tr>
    <td><a href="#recursion">2-to-1 recursion</a></td>
    <td align="right"><b>155 ms</b></td>
  </tr>
  <tr>
    <td><a href="#proving-keccak">proving KECCAK</a></td>
    <td align="right"><b>700K/s</b></td>
  </tr>
  <tr>
    <td><a href="#fibonacci">cheap cycles</a></td>
    <td align="right"><b>7M/s</b></td>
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
| [`Spec/`](/formal/Spec/)         |          4,965 | the full specification (leanVM prover/verifier, leanSPHINCS, leanXMSS, leanDA, leanPCS) |
| [`Security/`](/formal/Security/) |            526 | proves the security of the aggregation²                                             |
| [`Bridge/`](/formal/Bridge/)     |          7,264 | proves (some of) the compiled Rust complies with the spec                           |
| [`Proofs/`](/formal/Proofs/)     | doesn't matter | the proofs, checked by Lean's kernel                                                |

¹ without counting comments and blank lines. `Spec/` and `Security/` are dependency-free. `Bridge/` relies on [Kraken](https://github.com/AeneasVerif/kraken).

² assuming [Fiat-Shamir](https://en.wikipedia.org/wiki/Fiat%E2%80%93Shamir_transformation) and recursion heuristics.

## two provers

In the short term, we provide two Rust implementations of the prover, `stable` (for readability and safety) and `experimental` (includes the latest optimizations). There will eventually be a single prover in this repo.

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

Specification: [lean-xmss](https://github.com/ethereum/lean-xmss), at commit [`58a2b86`](https://github.com/ethereum/lean-xmss/tree/58a2b86475946f5d0bce7545176193f5cce332e5).

```bash
cargo leanvm-bench --prover experimental aggregate --xmss 1300 --log-inv-rate 2 --repeat 3
```

```
aggregation, 1,300 leanXMSS signatures
  cycles (VM steps)           : 1,105,286 = 2^20.076
    details                   : XOR 2^18.526 (34.1%)  SET 2^18.069 (24.9%)  KECCAK 2^17.373 (15.4%)  DEREF 2^16.896 (11.0%)  MUL 2^16.804 (10.4%)  JUMP 2^15.511 (4.2%)  MEMORY 2^21.14  BYTECODE 2^18.768  TOTAL_COMMITTED 2^25.842
  proof size                  : 251.2 KiB
  proving time                : 0.741 s ± 2.2%      peak memory 4.765 GiB
  per signature               : 1,754.378 signatures/s
  verifying                   : 7.966 ms
```

### leanSPHINCS aggregation

Specification: [lean-sphincs](https://github.com/ethereum/lean-sphincs), at commit [`27c690a`](https://github.com/ethereum/lean-sphincs/tree/27c690a43fef4df2077002ab50bbbd0fd5c79f49).

```bash
cargo leanvm-bench --prover experimental aggregate --sphincs 500 --log-inv-rate 1 --repeat 3
```

```
aggregation, 500 leanSPHINCS signatures
  cycles (VM steps)           : 2,173,190 = 2^21.051
    details                   : XOR 2^19.411 (32.1%)  KECCAK 2^18.818 (21.3%)  SET 2^18.654 (19.0%)  DEREF 2^18.183 (13.7%)  MUL 2^17.574 (9.0%)  JUMP 2^16.73 (5.0%)  MEMORY 2^22.149  BYTECODE 2^18.768  TOTAL_COMMITTED 2^26.833
  proof size                  : 362.6 KiB
  proving time                : 1.285 s ± 6.4%      peak memory 7.324 GiB
  per signature               : 389.239 signatures/s
  verifying                   : 9.245 ms
```

### data availability

```bash
cargo leanvm-bench --prover experimental aggregate --blobs 32 --log-inv-rate 1 --repeat 3
```

```
aggregation, 32 blobs
  cycles (VM steps)           : 2,568,753 = 2^21.293
    details                   : XOR 2^20.063 (42.6%)  DEREF 2^19.322 (25.5%)  MUL 2^19.248 (24.2%)  SET 2^16.725 (4.2%)  KECCAK 2^16.088 (2.7%)  JUMP 2^14.097 (0.7%)  MEMORY 2^21.867  BYTECODE 2^18.768  TOTAL_COMMITTED 2^26.497
  proof size                  : 338.8 KiB
  proving time                : 0.716 s ± 5.0%      peak memory 5.707 GiB
  blob throughput             : 44.705 blobs/s, 5.588 MiB/s
  verifying                   : 8.623 ms
```

### recursion

```bash
cargo leanvm-bench --prover experimental recursion --n 2 --xmss-per-leaf 1300 --leaf-log-inv-rate 2 --log-inv-rate 1 --repeat 3
```

```
recursion 2→1, over leaves of 1,300 leanXMSS signatures, leaf rate = 1/4, recursion rate = 1/2
  cycles (VM steps)           : 459,247 = 2^18.809
    details                   : MUL 2^17.113 (30.9%)  XOR 2^16.939 (27.4%)  DEREF 2^16.882 (26.3%)  SET 2^15.159 (8.0%)  JUMP 2^14.29 (4.4%)  KECCAK 2^13.818 (3.1%)  MEMORY 2^19.226  BYTECODE 2^18.768  TOTAL_COMMITTED 2^23.856
  proof size                  : 321.1 KiB
  proving time                : 0.154 s ± 12.7%      peak memory 1.073 GiB
  verifying                   : 12.108 ms
```

### Proving KECCAK

```bash
KECCAK_N_LOG=20 BENCH_REPEAT=3 cargo bench -p experimental_keccak_gkr --bench hash_batch
```

```
Keccak GKR batch proving, 1,048,576 permutations, a state committed every 12 rounds
  witness                         :     54.4 ms ± 31.0%    3.6%
  commit                          :    110.5 ms ± 6.2%    7.4%
  output claim                    :     13.8 ms ± 5.4%    0.9%
  layers and opening              :   1216.2 ms ± 7.2%   81.3%
  pcs opening                     :    101.8 ms ± 8.8%    6.8%
  ------------------------------------------
  prove TOTAL (witness included)  :   1496.8 ms ± 5.0%
  verify                          :      3.4 ms
  throughput                      :        700,527 permutations/s ± 5.0%
  proof size                      :       312.5 KiB
```

### Fibonacci

```bash
cargo leanvm-bench --prover experimental fibonacci --n 2000000 --log-inv-rate 1 --repeat 3
```

```
Fibonacci (in the exponent, i.e. modulo 2^64 - 1), N = 2,000,000
  cycles (VM steps)           : 2,036,016
    details                   : MUL 2^20.937 (98.6%)  DEREF 2^13.774 (0.7%)  SET 2^13.288 (0.5%)  JUMP 2^10.968 (0.1%)  XOR 2^10.966 (0.1%)  MEMORY 2^20.956  BYTECODE 2^10.014  TOTAL_COMMITTED 2^25.266
  proof size                  : 310.2 KiB
  proving                     : 0.288 s ± 3.7%   7,079,845 cycles/s      peak memory 2.293 GiB
  verifying                   : 4.345 ms
```

## SNARK machinery

- 192-bit binary field (degree-3 tower over the 64-bit field)
- [WHIR](https://eprint.iacr.org/2024/1586) PCS, aka [Ligerito](https://eprint.iacr.org/2025/1187)
- [Hashcaster 2](https://github.com/levs57/hashcaster2) proving Keccak via GKR and RMFE
- [Binius](https://github.com/IrreducibleOSS/binius)/[Binius64](https://github.com/binius-zk/binius64) ring switching, M3 arithmetisation, and more (see [DP23](https://eprint.iacr.org/2023/1784) and [DP24](https://eprint.iacr.org/2024/504))

## FV Credits:

- [leanerVM](https://github.com/Verified-zkEVM/leanerVM) by [Nicolas Schleicher](https://github.com/scaraven) and others
- [VCVio](https://github.com/Verified-zkEVM/VCVio), [ArkLib](https://github.com/Verified-zkEVM/ArkLib), [CompPoly](https://github.com/Verified-zkEVM/CompPoly), (Verified zk(E)VM) [Clean](https://github.com/Verified-zkEVM/clean) (zksecurity)