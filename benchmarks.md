# Hotwire benchmarks

Main ([`c2ca69cbae`](https://github.com/leanEthereum/leanVM/commit/c2ca69cbae)) → hotwire ([`16c29c7607`](https://github.com/leanEthereum/leanVM/commit/16c29c7607)), experimental prover, `bench/bench.sh experimental`: `--repeat 3`, 4 threads pinned to 4 cores and 8 threads to 8. Proving time in seconds, peak RAM in GiB.

- aggregate: `aggregate --xmss 1300 --log-inv-rate 2`
- recursion: `recursion --n 16 --xmss-per-leaf 1300 --leaf-log-inv-rate 2 --log-inv-rate 1`

| machine | benchmark | 4 threads | 8 threads | RAM (4 threads) |
|---|---|---|---|---|
| AMD EPYC 9355P (AVX-512) | aggregate | 0.826 → 0.747 (−9.6%) | 0.444 → 0.434 (−2.3%) | 4.11 → 3.02 (−27%) |
| AMD EPYC 9355P (AVX-512) | recursion | 1.191 → 1.286 (+8.0%) | 0.691 → 0.751 (+8.7%) | 7.00 → 3.87 (−45%) |
| Intel Core Ultra 7 265 (AVX2) | aggregate | 1.382 → 1.061 (−23.2%) | 0.818 → 0.640 (−21.8%) | 4.11 → 3.02 (−27%) |
| Intel Core Ultra 7 265 (AVX2) | recursion | 1.858 → 1.807 (−2.7%) | 1.178 → 1.106 (−6.1%) | 7.02 → 3.89 (−45%) |
