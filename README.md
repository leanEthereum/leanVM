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
    <td align="right"><b>3400/s</b></td>
  </tr>
  <tr>
    <td><a href="#leansphincs-aggregation">leanSPHINCS aggregation</a></td>
    <td align="right"><b>690/s</b></td>
  </tr>
  <tr>
    <td><a href="#data-availability">leanDA commitment</a></td>
    <td align="right"><b>7,1 MiB/s</b></td>
  </tr>
</table>
<table align="center">
  <tr>
    <td><a href="#recursion">2-to-1 recursion</a></td>
    <td align="right"><b>118 ms</b></td>
  </tr>
  <tr>
    <td><a href="#proving-keccak">proving KECCAK</a></td>
    <td align="right"><b>870K/s</b></td>
  </tr>
  <tr>
    <td><a href="#fibonacci">cheap cycles</a></td>
    <td align="right"><b>8,2M/s</b></td>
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

The leanXMSS parameters are specified in [leanXMSS.pdf](https://github.com/leanEthereum/leanVM/releases/download/doc-latest/leanXMSS.pdf), with a [security proof in Lean 4](formal/Statement/LeanXmss.lean). **This is not the definitive parameter set.**

```bash
cargo leanvm-bench --prover experimental aggregate --xmss 1300 --log-inv-rate 2 --repeat 3
```

```
aggregation, 1,300 leanXMSS signatures
  cycles (VM steps)           : 693,523 = 2^19.404
    details                   : SET 2^17.427 (25.4%)  XOR 2^17.192 (21.6%)  KECCAK 2^16.995 (18.8%)  DEREF 2^16.667 (15.0%)  MUL 2^16.597 (14.3%)  JUMP 2^15.041 (4.9%)  MEMORY 2^20.121  BYTECODE 2^18.435  TOTAL_COMMITTED 2^24.768
  proof size                  : 204.4 KiB
  proving time                : 0.382 s ± 0.9%      peak memory 2.715 GiB
  per signature               : 3,399.74 signatures/s
  verifying                   : 5.163 ms
```

### leanSPHINCS aggregation

The leanSPHINCS parameters are specified in [leanSPHINCS.pdf](https://github.com/leanEthereum/leanVM/releases/download/doc-latest/leanSPHINCS.pdf), with a [security proof in Lean 4](formal/Statement/LeanSphincs.lean). **This is not the definitive parameter set.**

```bash
cargo leanvm-bench --prover experimental aggregate --sphincs 500 --log-inv-rate 1 --repeat 3
```

```
aggregation, 500 leanSPHINCS signatures
  cycles (VM steps)           : 2,749,129 = 2^21.391
    details                   : XOR 2^19.752 (32.1%)  MUL 2^19.42 (25.5%)  SET 2^19.383 (24.9%)  KECCAK 2^17.976 (9.4%)  DEREF 2^17.24 (5.6%)  JUMP 2^16.058 (2.5%)  MEMORY 2^21.801  BYTECODE 2^18.435  TOTAL_COMMITTED 2^26.205
  proof size                  : 282.9 KiB
  proving time                : 0.723 s ± 2.1%      peak memory 5.437 GiB
  per signature               : 691.462 signatures/s
  verifying                   : 6.173 ms
```

### data availability

```bash
cargo leanvm-bench --prover experimental aggregate --blobs 32 --log-inv-rate 1 --repeat 3
```

```
aggregation, 32 blobs
  cycles (VM steps)           : 2,567,358 = 2^21.292
    details                   : XOR 2^20.063 (42.7%)  DEREF 2^19.323 (25.5%)  MUL 2^19.248 (24.2%)  SET 2^16.705 (4.2%)  KECCAK 2^16.088 (2.7%)  JUMP 2^14.096 (0.7%)  MEMORY 2^21.867  BYTECODE 2^18.435  TOTAL_COMMITTED 2^26.291
  proof size                  : 288.6 KiB
  proving time                : 0.56 s ± 4.4%      peak memory 4.229 GiB
  blob throughput             : 57.137 blobs/s, 7.142 MiB/s
  verifying                   : 6.03 ms
```

### recursion

```bash
cargo leanvm-bench --prover experimental recursion --n 2 --xmss-per-leaf 1300 --leaf-log-inv-rate 2 --log-inv-rate 1 --repeat 3
```

```
recursion 2→1, over leaves of 1,300 leanXMSS signatures, leaf rate = 1/4, recursion rate = 1/2
  cycles (VM steps)           : 392,178 = 2^18.581
    details                   : MUL 2^16.861 (30.3%)  DEREF 2^16.732 (27.7%)  XOR 2^16.627 (25.8%)  SET 2^15.194 (9.6%)  KECCAK 2^13.684 (3.4%)  JUMP 2^13.608 (3.2%)  MEMORY 2^18.997  BYTECODE 2^18.435  TOTAL_COMMITTED 2^23.185
  proof size                  : 247.0 KiB
  proving time                : 0.118 s ± 0.6%      peak memory 0.685 GiB
  verifying                   : 7.913 ms
```

### Proving KECCAK

```bash
KECCAK_N_LOG=20 BENCH_REPEAT=3 cargo bench -p experimental_keccak_gkr --bench hash_batch
```

```
Keccak GKR batch proving, 1,048,576 permutations, a state committed every 12 rounds
  witness                         :     61.2 ms ± 41.5%    5.2%
  commit                          :    125.8 ms ± 17.8%   10.7%
  output claim                    :     12.7 ms ± 4.3%    1.1%
  layers and openings             :    870.6 ms ± 2.6%   74.0%
  pcs opening                     :    106.9 ms ± 2.2%    9.1%
  ------------------------------------------
  prove TOTAL (witness included)  :   1177.2 ms ± 3.2%
  verify                          :      2.7 ms
  throughput                      :        890,745 permutations/s ± 3.2%
  proof size                      :       279.9 KiB
```

### Fibonacci

```bash
cargo leanvm-bench --prover experimental fibonacci --n 2000000 --log-inv-rate 1 --repeat 3
```

```
Fibonacci (in the exponent, i.e. modulo 2^64 - 1), N = 2,000,000
  cycles (VM steps)           : 2,036,016
    details                   : MUL 2^20.937 (98.6%)  DEREF 2^13.774 (0.7%)  SET 2^13.288 (0.5%)  JUMP 2^10.968 (0.1%)  XOR 2^10.966 (0.1%)  MEMORY 2^20.956  BYTECODE 2^10.014  TOTAL_COMMITTED 2^25.019
  proof size                  : 261.1 KiB
  proving                     : 0.247 s ± 1.4%   8,228,677 cycles/s      peak memory 1.749 GiB
  verifying                   : 3.287 ms
```

## leanCircuit (research)

`crates/lean_circuit` proves the same statements without the VM: each program is a fixed circuit, a few fixed-function tables whose wires are tuples on the bus, proved by the same proof system and checked by `verifier::circuit`. The prover then commits the computation alone, without the VM's memory, bytecode and instruction rows. A recursion circuit, the node, verifies child proofs in-circuit: the protocol circuits' and its own, of any size and at any rate, under one key.

The node pays for what it verifies. A key describes a kind of circuit and leaves each table's row count to the proof, which states its parameters first, so a protocol circuit has one key and not one for each size (`crates/verifier/src/circuit/kind.rs`). Each loop of the verifier is a table of the node whose row is one step, so the number of rows follows the children and their shapes (`crates/lean_circuit/src/node`). The circuits a node verifies, its own among them, are the entries of a table of constants in its key (`crates/lean_circuit/src/node/kinds.rs`).

With `crates/lean_vm`'s feature `circuit_backend`, off by default, leanVM's `aggregate` proves on the circuits: an aggregate is then a proof of a protocol circuit, or of the node over such proofs and its own.

```bash
cargo leanvm-bench --prover stable --log-inv-rate 2 circuit --xmss 1400
cargo leanvm-bench --prover stable circuit-recursion --n 2 --xmss-per-leaf 1400 --leaf-log-inv-rate 2
cargo leanvm-bench --prover stable circuit-aggregate --n 2 --xmss-per-child 1400 --child-log-inv-rate 2    # `aggregate` on the circuits, over two aggregates
cargo test --release -p lean_vm --features circuit_backend    # leanVM's interface test, on the circuits
bench/compare.py    # against leanVM's main, on the same inputs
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