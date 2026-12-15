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
    <td align="right"><b>1950/s</b></td>
  </tr>
  <tr>
    <td><a href="#leansphincs-aggregation">leanSPHINCS aggregation</a></td>
    <td align="right"><b>450/s</b></td>
  </tr>
  <tr>
    <td><a href="#data-availability">leanDA commitment</a></td>
    <td align="right"><b>5,6 MiB/s</b></td>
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
    <td align="right"><b>6,8M/s</b></td>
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
- The unforgeability of leanXMSS and leanSPHINCS is proved in their own repositories ([lean-xmss](https://github.com/ethereum/lean-xmss), [lean-sphincs](https://github.com/ethereum/lean-sphincs)), not in `formal/`. Nothing here proves that `formal/Statement/LeanXmss.lean` and `formal/Statement/LeanSphincs.lean` are the schemes those theorems are about: only known answers and reference vectors tie them.
- A pruned leanXMSS key (`LeanXmssExpandedSecretKey::pruned`, which the benchmarks and the tests sign with) is not the specification's key: its public key differs.
- The leanSPHINCS signer does not count a key's signing requests: keeping them within `SIGNATURE_LIMIT` is the caller's task.

**leanVM is not (yet) production ready.**

## two provers

In the short term, we provide two Rust implementations of the prover, `stable` (for readability and safety) and `experimental` (includes the latest optimizations). There will eventually be a single prover in this repo.

## bindings

Python, Node.js, Java, .NET, Go, Zig and Nim bindings for leanXMSS, leanSPHINCS and their aggregation, released together as `bindings-vX.Y.Z` ([releases](https://github.com/leanEthereum/leanVM/releases?q=bindings&expanded=true)):

| language | package |
| --- | --- |
| Python | [`py-lean-pq`](https://pypi.org/project/py-lean-pq/) on PyPI |
| Node.js | [`@kevaundray/lean-pq`](https://www.npmjs.com/package/@kevaundray/lean-pq) on npm |
| Java | [`io.github.crate-crypto:lean-pq`](https://central.sonatype.com/artifact/io.github.crate-crypto/lean-pq) on Maven Central |
| .NET | [`Ethereum.LeanPq`](bindings/dotnet/README.md) on NuGet |
| Go | [`leanvm.org/go`](https://pkg.go.dev/leanvm.org/go) |
| Zig | `lean-pq-zig-X.Y.Z.tar.gz` attached to each [`bindings-vX.Y.Z` release](https://github.com/leanEthereum/leanVM/releases?q=bindings&expanded=true) |
| Nim | [`bindings/nim`](bindings/nim/README.md) at tag `bindings-vX.Y.Z` |

Install commands and supported platforms are in [`bindings/README.md`](bindings/README.md). Rust code uses `lean_vm` directly.

## benchmarks

**machine**: M4 Max MacBook Pro (12 performance cores, 4 efficiency cores, 48GB RAM, CPU only, i.e. no metal GPU)

### leanXMSS aggregation

leanXMSS is specified, with its unforgeability proof, in [ethereum/lean-xmss](https://github.com/ethereum/lean-xmss), and in Lean 4 in [`formal/Statement/LeanXmss.lean`](formal/Statement/LeanXmss.lean). **This is not the definitive parameter set.**

```bash
cargo leanvm-bench --prover experimental aggregate --xmss 1300 --log-inv-rate 2 --repeat 3
```

```
aggregation, 1,300 leanXMSS signatures
  cycles (VM steps)           : 935,998 = 2^19.836
    details                   : SET 2^18.037 (28.7%)  XOR 2^17.798 (24.3%)  KECCAK 2^17.21 (16.2%)  MUL 2^16.935 (13.4%)  DEREF 2^16.912 (13.2%)  JUMP 2^15.247 (4.2%)  MEMORY 2^20.921  BYTECODE 2^18.647  TOTAL_COMMITTED 2^25.496
  proof size                  : 239.1 KiB
  proving time                : 0.662 s ± 2.8%      peak memory 3.89 GiB
  per signature               : 1,963.42 signatures/s
  verifying                   : 7.907 ms
```

### leanSPHINCS aggregation

leanSPHINCS is specified, with its unforgeability proof, in [ethereum/lean-sphincs](https://github.com/ethereum/lean-sphincs), and in Lean 4 in [`formal/Statement/LeanSphincs.lean`](formal/Statement/LeanSphincs.lean). **This is not the definitive parameter set.**

```bash
cargo leanvm-bench --prover experimental aggregate --sphincs 500 --log-inv-rate 1 --repeat 3
```

```
aggregation, 500 leanSPHINCS signatures
  cycles (VM steps)           : 1,885,622 = 2^20.847
    details                   : SET 2^19.314 (34.6%)  KECCAK 2^18.667 (22.1%)  DEREF 2^18.045 (14.3%)  MUL 2^17.797 (12.1%)  XOR 2^17.749 (11.7%)  JUMP 2^16.596 (5.3%)  MEMORY 2^21.943  BYTECODE 2^18.647  TOTAL_COMMITTED 2^26.488
  proof size                  : 338.6 KiB
  proving time                : 1.1 s ± 4.4%      peak memory 6.43 GiB
  per signature               : 454.69 signatures/s
  verifying                   : 8.552 ms
```

### data availability

```bash
cargo leanvm-bench --prover experimental aggregate --blobs 32 --log-inv-rate 1 --repeat 3
```

```
aggregation, 32 blobs
  cycles (VM steps)           : 2,568,538 = 2^21.293
    details                   : XOR 2^20.063 (42.6%)  DEREF 2^19.322 (25.5%)  MUL 2^19.248 (24.2%)  SET 2^16.722 (4.2%)  KECCAK 2^16.088 (2.7%)  JUMP 2^14.097 (0.7%)  MEMORY 2^21.867  BYTECODE 2^18.647  TOTAL_COMMITTED 2^26.493
  proof size                  : 340.0 KiB
  proving time                : 0.707 s ± 2.4%      peak memory 5.721 GiB
  blob throughput             : 45.234 blobs/s, 5.654 MiB/s
  verifying                   : 8.743 ms
```

### recursion

```bash
cargo leanvm-bench --prover experimental recursion --n 2 --xmss-per-leaf 1300 --leaf-log-inv-rate 2 --log-inv-rate 1 --repeat 3
```

```
recursion 2→1, over leaves of 1,300 leanXMSS signatures, leaf rate = 1/4, recursion rate = 1/2
  cycles (VM steps)           : 448,152 = 2^18.774
    details                   : MUL 2^17.06 (30.5%)  XOR 2^16.885 (27.0%)  DEREF 2^16.856 (26.5%)  SET 2^15.2 (8.4%)  JUMP 2^14.276 (4.4%)  KECCAK 2^13.814 (3.2%)  MEMORY 2^19.192  BYTECODE 2^18.647  TOTAL_COMMITTED 2^23.853
  proof size                  : 321.6 KiB
  proving time                : 0.155 s ± 7.1%      peak memory 1.069 GiB
  verifying                   : 13.113 ms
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
    details                   : MUL 2^20.937 (98.6%)  DEREF 2^13.774 (0.7%)  SET 2^13.288 (0.5%)  JUMP 2^10.968 (0.1%)  XOR 2^10.966 (0.1%)  MEMORY 2^20.956  BYTECODE 2^10.014  TOTAL_COMMITTED 2^25.265
  proof size                  : 308.8 KiB
  proving                     : 0.298 s ± 3.1%   6,839,961 cycles/s      peak memory 2.292 GiB
  verifying                   : 4.529 ms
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